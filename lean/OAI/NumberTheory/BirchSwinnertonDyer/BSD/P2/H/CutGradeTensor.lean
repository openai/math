module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-!
# Tensor product grades
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat

variable {A : Arith} {X Y : A.C}

private noncomputable def gradeIso (S T : Subobject X) (f : X ⟶ Y) (Z : A.C)
    (i : Z ⟶ Y) [Mono i] (hk : T ⊓ kernelSubobject f = S)
    (hi : T.push f = imageSubobject i) : S.grade T ≅ Z := by
  let u : S.grade T ⟶ Subobject.grade ⊥ (T.push f) :=
    Subobject.gradeMap f (by rw [le_bot_iff, Subobject.push_eq_bot_iff, ← hk]; exact inf_le_right) le_rfl
  have : IsIso u := by
    dsimp [u]
    rw [isIso_iff_mono_and_epi, Subobject.mono_gradeMap_iff, Subobject.epi_gradeMap_iff,
      Subobject.pull_bot, hk]
    exact ⟨le_rfl, le_sup_right⟩
  refine asIso u ≪≫ (asIso (Subobject.gradeπ _ _)).symm ≪≫ ?_
  rw [hi, imageSubobject_mono]
  exact (Subobject.underlyingIso i)

variable {L U : Cut X} {S T : Cut Y} {W V : Cut (X ⊗ Y)}

/--
General tensor product grade isomorphism. `U × T` can be replaced by
any rational cut between it and its sum with `L × ⊤ + ⊤ × S`,
provided one replaces the lower endpoint by the intersection with that
kernel.
-/
noncomputable def cutGradeTensorIso
    (hL : Rational L) (hU : Rational U) (h : L ≤ U)
    (hS : Rational S) (hT : Rational T) (k : S ≤ T)
    (hV : Rational V)
    (lo : U ⊗ₖ T ≤ V)
    (hi : V ≤ (L ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ S) ⊔ U ⊗ₖ T)
    (eq : V ⊓ (L ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ S) = W) :
    cutGrade W V ≅ cutGrade L U ⊗ cutGrade S T := by
  have := hL.saturated.bundle
  have := hS.saturated.bundle
  let f := (sat L).proj ⊗ₘ (sat S).proj
  apply gradeIso _ _ f _ ((sat L).gradeι (sat U) ⊗ₘ (sat S).gradeι (sat T))
  · dsimp only [f]
    rw [kernel_tensor_proj, ← hL.sat_sup_tensor hS, ← eq,
      hV.sat_inf ((hL.tensor (rational_top Y)).sup ((rational_top X).tensor hS))]
  · let P := (sat U).tensor (sat T)
    have lower : P ≤ sat V := by
      rw [hV.le_sat_iff, liftCut_tensor, hU.liftCut_sat, hT.liftCut_sat]; exact lo
    have satP : Saturated (P.push f) := by
      dsimp only [P,f]
      rw [Subobject.push_tensor]
      apply Saturated.tensor
      · apply hU.saturated.push _ (saturated_image_of_epi _)
        rw [Subobject.kernel_proj]
        exact hL.sat_mono hU h
      · apply hT.saturated.push _ (saturated_image_of_epi _)
        rw [Subobject.kernel_proj]
        exact hS.sat_mono hT k
    have upper : (sat V).push f ≤ P.push f := by
      rw [satP.le_iff, liftCut_push, liftCut_push, hV.liftCut_sat, pushCut_le_iff,
        pullCut_pushCut, pullCut_tensor_bot, pullCut_proj_bot, pullCut_proj_bot,
        hL.liftCut_sat, hS.liftCut_sat, liftCut_tensor, hU.liftCut_sat, hT.liftCut_sat]
      exact hi
    rw [upper.antisymm (Subobject.push_mono _ lower), Subobject.push_tensor, Subobject.tensor_def]
    rfl

lemma tensorCut_inter_sup (h : L ≤ U) (k : S ≤ T) :
    (U ⊗ₖ T) ⊓ (L ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ S) = L ⊗ₖ T ⊔ U ⊗ₖ S := by
  rw [tensorCut_eq_inf U T, inf_assoc, ← inf_sup_assoc_of_le _ (tensorCut_mono le_rfl k),
    inf_comm (_ ⊗ₖ T) (_ ⊗ₖ _), ← tensorCut_eq_inf, sup_comm (_ ⊗ₖ T),
    ← inf_sup_assoc_of_le _ (tensorCut_mono h le_top), ← tensorCut_eq_inf, sup_comm]

noncomputable def cutGradeGridIso
    (hL : Rational L) (hU : Rational U) (h : L ≤ U)
    (hS : Rational S) (hT : Rational T) (k : S ≤ T) :
    cutGrade (L ⊗ₖ T ⊔ U ⊗ₖ S) (U ⊗ₖ T) ≅ cutGrade L U ⊗ cutGrade S T :=
  cutGradeTensorIso hL hU h hS hT k (hU.tensor hT) le_rfl le_sup_right
    (tensorCut_inter_sup h k)

/-- Horizontal interval times subobject. -/
noncomputable def cutGradeLeftIso (hL : Rational L) (hU : Rational U) (h : L ≤ U)
    (hT : Rational T) :
    cutGrade (L ⊗ₖ T) (U ⊗ₖ T) ≅ cutGrade L U ⊗ cutGrade ⊥ T := by
  simpa using cutGradeGridIso hL hU h (rational_bot _) hT bot_le

noncomputable def cutGradeRightIso (hU : Rational U)
    (hS : Rational S) (hT : Rational T) (k : S ≤ T) :
    cutGrade (U ⊗ₖ S) (U ⊗ₖ T) ≅ cutGrade ⊥ U ⊗ cutGrade S T := by
  simpa using cutGradeGridIso (rational_bot _) hU bot_le hS hT k

/-- Horizontal interval times quotient. -/
noncomputable def cutGradeLeftSupIso (hL : Rational L) (hU : Rational U) (h : L ≤ U)
    (hS : Rational S) :
    cutGrade (L ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ S) (U ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ S) ≅ cutGrade L U ⊗ cutGrade S ⊤ :=
  cutGradeTensorIso hL hU h hS (rational_top _) le_top
    ((hU.tensor (rational_top _)).sup ((rational_top _).tensor hS)) le_sup_left
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))
    (inf_eq_right.mpr (sup_le_sup (tensorCut_mono h le_rfl) le_rfl))

noncomputable def cutGradeRightSupIso (hL : Rational L)
    (hS : Rational S) (hT : Rational T) (k : S ≤ T) :
    cutGrade (L ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ S) (L ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ T) ≅ cutGrade L ⊤ ⊗ cutGrade S T :=
  cutGradeTensorIso hL (rational_top _) le_top hS hT k
    ((hL.tensor (rational_top _)).sup ((rational_top _).tensor hT)) le_sup_right
    (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
    (inf_eq_right.mpr (sup_le_sup le_rfl (tensorCut_mono le_rfl k)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
