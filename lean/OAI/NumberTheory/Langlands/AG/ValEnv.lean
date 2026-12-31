module

public import OAI.NumberTheory.Langlands.AG.ValuativeDefs
public import Mathlib.Basic.Real.Basic

/-!
# Real valued field environments
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

structure ValEnv (k : Type) [CommRing k] where
  R : CommAlgCat.{0} k
  K : CommAlgCat.{0} k
  ι : R ⟶ K
  field : IsField K
  inj : Function.Injective (ι : R → K)
  val : K → ℝ
  val_mul {x y} : x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y
  mem {x} : x ≠ 0 → (0 ≤ val x ↔ ∃ a, ι a = x)

namespace ValEnv
variable {k : Type} [CommRing k] (A : ValEnv k)

instance : Field A.K := A.field.toField

instance : Algebra A.R A.K := (A.ι.hom.toRingHom).toAlgebra

instance : IsScalarTower k A.R A.K := .of_algebraMap_eq fun x => (A.ι.hom.commutes x).symm

@[simp] lemma ι_eq_zero {a : A.R} : A.ι a = 0 ↔ a = 0 := by
  rw [← show A.ι 0 = 0 from A.ι.hom.map_zero,A.inj.eq_iff]

@[simp] lemma val_one : A.val 1 = 0 := by
  simpa using A.val_mul one_ne_zero one_ne_zero

lemma val_inv {x} (hx : x ≠ 0) : A.val x⁻¹ = -A.val x :=
  eq_neg_of_add_eq_zero_left (by rw [← A.val_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, val_one])


lemma integer_or (x : A.K) :
    IsLocalization.IsInteger A.R x ∨ IsLocalization.IsInteger A.R x⁻¹ := by
  obtain rfl|hx := eq_or_ne x 0
  · exact .inl ⟨0,map_zero _⟩
  rcases le_total 0 (A.val x) with h|h
  · exact .inl ((A.mem hx).mp h)
  · exact .inr ((A.mem (inv_ne_zero hx)).mp (by rw [A.val_inv hx]; exact neg_nonneg.mpr h))

instance : IsDomain A.R :=
  (show Function.Injective (algebraMap A.R A.K) from A.inj).isDomain

instance : IsFractionRing A.R A.K :=
  isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective (fun x => by
    rcases A.integer_or x with ⟨a,h⟩ | ⟨a,h⟩
    · exact ⟨a,.inl h.symm⟩
    · exact ⟨a,.inr h.symm⟩) A.inj

instance : ValuationRing A.R :=
  (ValuationRing.iff_isInteger_or_isInteger ..).mpr A.integer_or

lemma val_nonneg {x : A.R} (hx : A.ι x ≠ 0) : 0 ≤ A.val (A.ι x) :=
  (A.mem hx).mpr ⟨_,rfl⟩

lemma ι_mul (x y) : A.ι (x*y) = A.ι x * A.ι y := A.ι.hom.map_mul x y

lemma val_isUnit {x : A.R} (hx : IsUnit x) : A.val (A.ι x) = 0 := by
  obtain ⟨u,rfl⟩ := hx
  have ne (v : A.Rˣ) : A.ι ↑v ≠ 0 := by simp
  have e := A.val_mul (ne u) (ne u⁻¹)
  rw [← ι_mul, Units.mul_inv,
    show A.ι 1 = 1 from A.ι.hom.map_one, val_one] at e
  exact ((add_eq_zero_iff_of_nonneg (A.val_nonneg (ne u))
    (A.val_nonneg (ne u⁻¹))).mp e.symm).1

lemma val_eq_zero_iff {x : A.R} (hx : A.ι x ≠ 0) :
    A.val (A.ι x) = 0 ↔ IsUnit x := by
  refine ⟨fun h => ?_,A.val_isUnit⟩
  obtain ⟨a,ha⟩ := (A.mem (inv_ne_zero hx)).mp (by simp [A.val_inv hx,h])
  have e : x * a = 1 := by
    apply A.inj
    rw [ι_mul, ha, mul_inv_cancel₀ hx]
    exact A.ι.hom.map_one.symm
  exact IsUnit.of_mul_eq_one _ e

end ValEnv
end OAI.NumberTheory.Langlands.AG
