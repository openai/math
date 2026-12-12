module

public import OAI.NumberTheory.Transcendence.PolyAction.Coords
import OAI.NumberTheory.Transcendence.PolyAction.Span
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Blocks with nonvanishing evaluation determinant

A set of points avoiding containment in any hypersurface of degree at
most `d` yields a finite block of points at which the monomial
evaluation matrix (through degree `d`) has nonvanishing determinant.

We record simple consequences of `PolyAction`'s evaluation-spanning
lemmas for selecting these blocks and passing them through reduction.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Evaluation

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} [Finite σ] {d : ℕ}

open scoped Classical in
/-- Determinant of the monomial evaluation matrix. -/
def evalDet {R : Type*} [CommRing R] (x : Mon σ d → σ → R) : R :=
  (Matrix.of fun i ↦ evalVec d (x i)).det

lemma map_evalDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Mon σ d → σ → R) : f (evalDet x) = evalDet (fun i ↦ f ∘ x i) := by
  classical
  rw [evalDet, evalDet, RingHom.map_det]
  congr 1
  ext i j
  exact map_evalVec f (x i) j

variable {K : Type*} [Field K]

lemma exists_evalDet (S : Set (σ → K))
    (hS : ∀ q : MvPolynomial σ K, q.totalDegree ≤ d → q ≠ 0 → ∃ x ∈ S, eval x q ≠ 0) :
    ∃ x : Mon σ d → σ → K, evalDet x ≠ 0 ∧ ∀ i, x i ∈ S := by
  classical
  have hspan := span_evalVec_of_test S d fun q hdeg h ↦ by
    by_contra hq
    obtain ⟨x, hx, hne⟩ := hS q hdeg hq
    exact hne (h x hx)
  obtain ⟨x, hx, b, hb⟩ := exists_basis_evalVec hspan
  refine ⟨x, ?_, hx⟩
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (funext hb) ▸ b.linearIndependent

lemma avoids_of_evalDet (x : Mon σ d → σ → K) (hx : evalDet x ≠ 0)
    (q : MvPolynomial σ K) (hq : q ≠ 0) (hdeg : q.totalDegree ≤ d) :
    ∃ i, eval (x i) q ≠ 0 := by
  classical
  by_contra! h
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at hx
  suffices coeffVec d q = 0 from hq (by rw [← fromCoeffs_coeffVec hdeg, this, map_zero])
  apply Matrix.mulVec_injective_of_isUnit hx
  rw [Matrix.mulVec_zero]
  funext i
  exact (dotProduct_comm (evalVec d (x i)) _).trans
    ((coeffVec_dotProduct _ hdeg).trans (h i))

end OAI.NumberTheory.ABC.Rational.Evaluation
