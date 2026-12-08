-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteMUB

open scoped BigOperators

open D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteMUB (MUBFamily Qm result)
open D5.S3.Quantum.Entanglement.TavakoliMorelliIncompleteEAM (SchmidtNumberLE proj proj_eq_outer)

private theorem incompleteMUBSchmidtNumberLE_upstream {d r : ℕ} {ρ : IncompleteMUBState d}
    (hρ : incompleteMUBSchmidtNumberLE ρ r) : SchmidtNumberLE ρ r := by
  obtain ⟨N, p, u, hNonneg, hSum, hUnit, hRank, hMixture⟩ := hρ
  let ψ : Fin N → Ket (Fin d × Fin d) := fun k => ⟨u k, hUnit k⟩
  refine ⟨N, p, ψ, hNonneg, hSum, fun k => hRank k, ?_⟩
  simpa only [proj_eq_outer, incompleteMUBProjector, ψ] using hMixture

private theorem incompleteMUBEffect_eq {d m : ℕ} (A : IncompleteMUBFamily d m)
    (l : Fin m) (a : Fin d) :
    MUBFamily.effect A (l, a) = incompleteMUBEffect A l a := by
  change proj (MUBFamily.ket A l a) = incompleteMUBEffect A l a
  exact proj_eq_outer _

private theorem incompleteMUBCorrelation_eq {d m : ℕ} (ρ : IncompleteMUBState d)
    (A B : IncompleteMUBFamily d m) : Qm ρ A B = incompleteMUBCorrelation ρ A B := by
  apply Matrix.ext
  rintro ⟨l, a⟩ ⟨k, b⟩
  change ((ρ * Matrix.kronecker (MUBFamily.effect A (l, a))
    (MUBFamily.effect B (k, b))).trace.re : ℂ) = _
  rw [incompleteMUBEffect_eq A, incompleteMUBEffect_eq B]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro d m r hd hm hmd hr hrd A B ρ hρ
  have bound := result d m r hd hm hmd hr hrd A B ρ (incompleteMUBSchmidtNumberLE_upstream hρ)
  rw [incompleteMUBCorrelation_eq] at bound
  exact bound
