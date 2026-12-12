import Mathlib

inductive VegaColor where
  | red | blue | green
  deriving DecidableEq

inductive VegaVertex (i : ℕ) where
  | red : Fin i → VegaVertex i
  | blue : Fin i → VegaVertex i
  | green : Fin (i - 1) → VegaVertex i
  | cycleX : VegaColor → VegaVertex i
  | cycleY : VegaColor → VegaVertex i
  | apexX | apexY
  deriving DecidableEq

def VegaForward {i : ℕ} : VegaVertex i → VegaVertex i → Prop
  | .red j, .blue k => j.val ≤ k.val
  | .blue k, .green l => k.val ≤ l.val
  | .green l, .red j => l.val < j.val
  | .red _, .cycleX c | .red _, .cycleY c => c = .red
  | .blue _, .cycleX c | .blue _, .cycleY c => c = .blue
  | .green _, .cycleX c | .green _, .cycleY c => c = .green
  | .cycleX c, .cycleY d => c ≠ d
  | .apexX, .cycleX _ | .apexY, .cycleY _ | .apexX, .apexY => True
  | _, _ => False

def VegaAllowed {i : ℕ} (deleteY deleteRedZero : Bool) : VegaVertex i → Prop
  | .apexY => deleteY = false
  | .red j => deleteRedZero = false ∨ j.val ≠ 0
  | _ => True

def VegaAdj {i : ℕ} (deleteY deleteRedZero : Bool) (u v : VegaVertex i) : Prop :=
  VegaAllowed deleteY deleteRedZero u ∧ VegaAllowed deleteY deleteRedZero v ∧
    (VegaForward u v ∨ VegaForward v u)

inductive MycielskiPentagonVertex where
  | apex
  | cycle : Fin 5 → MycielskiPentagonVertex
  | shadow : Fin 5 → MycielskiPentagonVertex
  deriving DecidableEq

def PentagonAdj (u v : Fin 5) : Prop :=
  (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val

def MycielskiPentagonAdj : MycielskiPentagonVertex → MycielskiPentagonVertex → Prop
  | .cycle u, .cycle v | .cycle u, .shadow v | .shadow u, .cycle v => PentagonAdj u v
  | .apex, .shadow _ | .shadow _, .apex => True
  | _, _ => False

def MycielskiToVega : MycielskiPentagonVertex → VegaVertex 2
  | .apex => .cycleX .blue
  | .cycle j => match j.val with
    | 0 => .cycleX .red
    | 1 => .cycleY .blue
    | 2 => .cycleX .green
    | 3 => .green 0
    | _ => .red 1
  | .shadow j => match j.val with
    | 0 => .blue 1
    | 1 => .apexX
    | 2 => .blue 0
    | 3 => .cycleY .red
    | _ => .cycleY .green

def wishpool_target_prop : Prop :=
  Function.Injective MycielskiToVega ∧
  (∀ u, VegaAllowed true true (MycielskiToVega u)) ∧
  (∀ v, VegaAllowed true true v → ∃ u, MycielskiToVega u = v) ∧
  ∀ u v, MycielskiPentagonAdj u v ↔ VegaAdj true true (MycielskiToVega u) (MycielskiToVega v)
