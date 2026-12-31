module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DenseBasic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Construction of the coordinate ring

Localize a polynomial ring at the product of determinants.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open MvPolynomial

variable {n : ℕ} {E : Type} [Fintype E]

private abbrev Poly (n : ℕ) (E : Type) := MvPolynomial (E × Fin n × Fin n) ℂ

private def detProduct (n : ℕ) (E : Type) [Fintype E] : Poly n E :=
  ∏ σ : E, (Matrix.of fun i j : Fin n => X (σ, i, j)).det

private lemma unit_criterion {R : Type} [CommRing R] (f : Poly n E →+* R) :
    IsUnit (f (detProduct n E)) ↔
      ∀ σ : E, IsUnit (Matrix.of fun i j : Fin n => f (X (σ, i, j))) := by
  simp only [detProduct, map_prod, IsUnit.prod_univ_iff,
    RingHom.map_det, Matrix.isUnit_iff_isUnit_det]
  rfl

private def polyEval {R : Type} [CommRing R] [Algebra ℂ R] (y : D n E R) :
    Poly n E →ₐ[ℂ] R :=
  aeval fun a => (y a.1).val a.2.1 a.2.2

private lemma unit_eval {R : Type} [CommRing R] [Algebra ℂ R] (y : D n E R) :
    IsUnit (polyEval y (detProduct n E)) := by
  refine (unit_criterion (polyEval y).toRingHom).mpr fun σ => ?_
  simp [polyEval]
  exact (y σ).isUnit

private lemma nonzero : detProduct n E ≠ 0 := by
  intro e
  have h := unit_eval (1 : D n E ℂ)
  rw [e, map_zero] at h
  exact h.ne_zero rfl

variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra (Poly n E) R]
  [IsScalarTower ℂ (Poly n E) R] [IsLocalization.Away (detProduct n E) R]

private def evalD {S : Type} [CommRing S] [Algebra ℂ S] (y : D n E S) : R →ₐ[ℂ] S :=
  IsLocalization.Away.liftAlgHom _ (unit_eval y)

private lemma eval_entry {S : Type} [CommRing S] [Algebra ℂ S] (y : D n E S)
    (σ : E) (i j : Fin n) :
    evalD R y (algebraMap (Poly n E) R (X (σ, i, j))) = (y σ).val i j := by
  rw [evalD, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  simp [polyEval]

include R in
private lemma exists_coordinate : Nonempty (Coordinate n E) := by
  let ι := algebraMap (Poly n E) R
  have h := (unit_criterion ι).mp (IsLocalization.Away.algebraMap_isUnit (detProduct n E))
  let x : D n E R := fun σ => (h σ).unit
  have huniq {S : Type} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) :
      evalD R (mapD f.toRingHom x) = f := by
    refine IsLocalization.algHom_ext (Submonoid.powers (detProduct n E)) ?_
    apply MvPolynomial.algHom_ext
    rintro ⟨σ, i, j⟩
    exact eval_entry R (mapD f.toRingHom x) σ i j

  let := IsLocalization.Away.isDomain R (nonzero (n := n) (E := E))
  exact ⟨{
    ring := R
    x := x
    eval := evalD R
    eval_x := by
      intro S _ _ y
      funext σ
      apply Units.ext
      ext i j
      exact eval_entry R y σ i j
    unique := huniq
    dense := by
      intro a b e
      refine dense_open (nonzero (n := n) (E := E)) fun f => ?_
      rw [← huniq f]
      exact e _
  }⟩

/-- Existence of the coordinate ring used in the cyclic action theorem. -/
public theorem coordinateExists : CoordinateExists := by
  intro n E _
  let := Fintype.ofFinite E
  exact exists_coordinate (Localization.Away (detProduct n E))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
