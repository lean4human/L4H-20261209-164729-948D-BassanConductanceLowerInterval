-- trureturing-ref: 0e26258c3a432e09ae72ac9b567fe9544519bbb0
import Target
import D5.S3.Combinatorics.Graph.Conductance.LowerInterval

theorem wishpool_solution : wishpool_target_prop := by
  intro n G adjDec hn hdeg
  have hcard : 2 ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hn
  rintro ⟨S, hS, hSc, hmin, hlo, hhi⟩
  apply ConductanceLower.no_attained_rational_min_in_open_gap G hdeg hcard
  refine ⟨S, ⟨hS, hSc⟩, ?_, hlo, hhi⟩
  intro T hT
  exact hmin T hT.1 hT.2
