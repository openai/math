module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Repair
import OAI.NumberTheory.Langlands.LMSStable

/-! # Equality of recovered chart gaps by maximality of the repaired price -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory NumberTheory.Langlands


open ArithmeticIntersections.Sep
open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}

private def fork (A : Row C) : (Row.Same.refl A).sum.Fork :=
  ⟨A, A, .rfl, .trans (.shear .rfl (aid _)) (.sumComm .rfl)⟩

open Fork Charts.Volume

private lemma proj_sup [Kit] (S : LMS C) (x y : S A) :
    (x ⊔ y) = pr S (fork A) (S.sum .rfl x y) := by
  have hm : ((fork A).proj.hom : Mor (bip A.obj A.obj) A.obj) = bip.snd + bip.fst := by
    change ((bip.shear (aid A.obj)).hom ≫ₐ (bip.swap _ _).hom) ≫ₐ bip.fst = _
    simp [bip.swap]
    rfl
  have hz (z : S A) :
      Carries S (fork A).proj.same (S.sum .rfl x y) (fork A).proj.hom z ↔ x ⊔ y ≤ z := by
    change S.Stable _ _ _ z ↔ _
    erw [LMS.stable_from_sum, sup_le_iff, hm]
    change S.Stable .rfl x (bip.inl ≫ₐ (bip.snd + bip.fst)) z ∧
      S.Stable .rfl y (bip.inr ≫ₐ (bip.snd + bip.fst)) z ↔ _
    simp [Mor.seq_add, LMS.stable_aid]
  refine (pushed_iff ..).mp ⟨(hz _).mpr le_rfl, fun z => (hz z).mp⟩


variable [Kit] {H : Charts C} {V : H.Volume}

private lemma toll_sup (R : V.Realization) (x y : H A) :
    toll R.S (R.point (H.sum .rfl x y)) (fork A) =
      A.dim * rk (R.point x ⊔ R.point y) := by
  rw [R.sum, proj_sup]; rfl

lemma gap_same (R T : V.Realization) (x y : H A) :
    Langlands.gap (R.point x) (R.point y) = Langlands.gap (T.point x) (T.point y) := by
  rw [gap_eq, gap_eq, R.value y, T.value y]
  congr 1
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [← toll_sup, ← toll_sup]
  exact le_antisymm
    (Polar.maximal (Repair.repaired T) (Repair.repaired R).toCandidate _ _)
    (Polar.maximal (Repair.repaired R) (Repair.repaired T).toCandidate _ _)

end OAI.ArithmeticGeometry.Langlands.LAND
