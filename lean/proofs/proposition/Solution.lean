import Target

private theorem mycielski_cases {P : MycielskiPentagonVertex → Prop}
    (ha : P .apex)
    (hc0 : P (.cycle 0)) (hc1 : P (.cycle 1)) (hc2 : P (.cycle 2))
    (hc3 : P (.cycle 3)) (hc4 : P (.cycle 4))
    (hs0 : P (.shadow 0)) (hs1 : P (.shadow 1)) (hs2 : P (.shadow 2))
    (hs3 : P (.shadow 3)) (hs4 : P (.shadow 4))
    (v : MycielskiPentagonVertex) : P v := by
  cases v with
  | apex => exact ha
  | cycle j => fin_cases j <;> assumption
  | shadow j => fin_cases j <;> assumption

private theorem mycielski_injective : Function.Injective MycielskiToVega := by
  intro u v h
  induction u using mycielski_cases <;> induction v using mycielski_cases <;>
    simp [MycielskiToVega] at h ⊢

private theorem mycielski_retained (u : MycielskiPentagonVertex) :
    VegaAllowed true true (MycielskiToVega u) := by
  induction u using mycielski_cases <;> simp [MycielskiToVega, VegaAllowed]

private theorem mycielski_covers (v : VegaVertex 2) (h : VegaAllowed true true v) :
    ∃ u, MycielskiToVega u = v := by
  cases v with
  | red j =>
    fin_cases j
    · simp [VegaAllowed] at h
    · exact ⟨.cycle 4, rfl⟩
  | blue j =>
    fin_cases j
    · exact ⟨.shadow 2, rfl⟩
    · exact ⟨.shadow 0, rfl⟩
  | green j =>
    fin_cases j
    exact ⟨.cycle 3, rfl⟩
  | cycleX c =>
    cases c
    · exact ⟨.cycle 0, rfl⟩
    · exact ⟨.apex, rfl⟩
    · exact ⟨.cycle 2, rfl⟩
  | cycleY c =>
    cases c
    · exact ⟨.shadow 3, rfl⟩
    · exact ⟨.cycle 1, rfl⟩
    · exact ⟨.shadow 4, rfl⟩
  | apexX => exact ⟨.shadow 1, rfl⟩
  | apexY => simp [VegaAllowed] at h

private theorem mycielski_edge_iff (u v : MycielskiPentagonVertex) :
    MycielskiPentagonAdj u v ↔ VegaAdj true true (MycielskiToVega u) (MycielskiToVega v) := by
  induction u using mycielski_cases <;> induction v using mycielski_cases <;>
    norm_num [MycielskiPentagonAdj, PentagonAdj, MycielskiToVega, VegaAdj, VegaAllowed, VegaForward]

theorem wishpool_solution : wishpool_target_prop :=
  ⟨mycielski_injective, mycielski_retained, mycielski_covers, mycielski_edge_iff⟩
