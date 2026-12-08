import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators ComplexOrder MatrixOrder

/-- A family of orthonormal bases given by unitary columns, with squared overlaps
    equal to 1/d between distinct bases. -/
abbrev IncompleteMUBFamily (d m : ℕ) :=
  {U : Fin m → Matrix.unitaryGroup (Fin d) ℂ //
    ∀ l k, l ≠ k → ∀ a b,
      ‖((U l).val.conjTranspose * (U k).val) a b‖ ^ 2 = 1 / (d : ℝ)}

abbrev IncompleteMUBState (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

noncomputable def incompleteMUBProjector {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

/-- The state is a finite convex combination of unit-vector projectors whose
    vectors have coefficient matrices of rank at most r. -/
noncomputable def incompleteMUBSchmidtNumberLE {d : ℕ}
    (ρ : IncompleteMUBState d) (r : ℕ) : Prop :=
  ∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → (Fin d × Fin d → ℂ)),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1 ∧
    (∀ k, (∑ i, ‖u k i‖ ^ 2) = 1) ∧
    (∀ k, (Matrix.of (fun i j : Fin d => u k (i, j))).rank ≤ r) ∧
    ρ = ∑ k, (p k : ℂ) • incompleteMUBProjector (u k)

noncomputable def incompleteMUBEffect {d m : ℕ} (A : IncompleteMUBFamily d m) (l : Fin m) (a : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  incompleteMUBProjector (fun i => (A.val l).val i a)

/-- Rows and columns are indexed by a basis and an outcome on the respective sides. -/
noncomputable def incompleteMUBCorrelation {d m : ℕ} (ρ : IncompleteMUBState d)
    (A B : IncompleteMUBFamily d m) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ :=
  Matrix.of fun (l, a) (k, b) =>
    ((ρ * Matrix.kronecker (incompleteMUBEffect A l a) (incompleteMUBEffect B k b)).trace.re : ℂ)

open Classical in
noncomputable def incompleteMUBTraceNorm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Q.conjTranspose * Q)).trace.re

def wishpool_target_prop : Prop :=
  ∀ (d m r : ℕ), 1 ≤ d → 1 ≤ m → m ≤ d → 1 ≤ r → r ≤ d →
    ∀ (A B : IncompleteMUBFamily d m) (ρ : IncompleteMUBState d),
      incompleteMUBSchmidtNumberLE ρ r →
        incompleteMUBTraceNorm (incompleteMUBCorrelation ρ A B) ≤
          1 + ((m : ℝ) - 1) * (r : ℝ) / (d : ℝ)
