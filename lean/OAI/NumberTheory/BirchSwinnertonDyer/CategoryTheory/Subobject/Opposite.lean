module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Subobjects in the opposite category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits Opposite
open BSD.SharedCat

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {X Y : C} {X' Y' : Cᵒᵖ}

/-- Dual subobject. -/
def opp (S : Subobject X) : Subobject (op X) := kernelSubobject S.arrow.op

/-- Dual subobject. -/
def unopp (S : Subobject X') : Subobject X'.unop := kernelSubobject S.arrow.unop

lemma le_opp {S : Subobject X} {T : Subobject (op X)} : T ≤ S.opp ↔ S ≤ T.unopp := by
  rw [opp, unopp, le_kernel_iff, le_kernel_iff]
  exact Quiver.Hom.unop_inj.eq_iff.symm

lemma le_unopp {S : Subobject X'} {T : Subobject X'.unop} : T ≤ S.unopp ↔ S ≤ T.opp :=
  le_opp.symm

lemma opp_image (f : X ⟶ Y) : (imageSubobject f).opp = kernelSubobject f.op := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [le_opp, unopp, image_le_kernel_iff, le_kernel_iff]
  exact Quiver.Hom.unop_inj.eq_iff

lemma unopp_image (f : X' ⟶ Y') : (imageSubobject f).unopp = kernelSubobject f.unop := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [le_unopp, opp, image_le_kernel_iff, le_kernel_iff]
  exact Quiver.Hom.op_inj.eq_iff

lemma opp_as_image (S : Subobject X) : S.opp = imageSubobject S.proj.op :=
  ((ShortComplex.exact_iff_image_eq_kernel _).mp S.subSC_shortExact.op.exact).symm

lemma unopp_as_image (S : Subobject X') : S.unopp = imageSubobject S.proj.unop :=
  ((ShortComplex.exact_iff_image_eq_kernel _).mp S.subSC_shortExact.unop.exact).symm

@[simp] lemma unopp_opp (S : Subobject X) : S.opp.unopp = S := by
  rw [opp_as_image, unopp_image, Quiver.Hom.unop_op, kernel_proj]

@[simp] lemma opp_unopp (S : Subobject X') : S.unopp.opp = S := by
  rw [unopp_as_image, opp_image, Quiver.Hom.op_unop, kernel_proj]

lemma opp_injective : Function.Injective (opp (X := X)) :=
  Function.LeftInverse.injective unopp_opp

@[simp] lemma opp_inj {S T : Subobject X} : S.opp = T.opp ↔ S = T :=
  opp_injective.eq_iff

lemma opp_surjective : Function.Surjective (opp (X := X)) :=
  fun S => ⟨_, opp_unopp S⟩

@[simp] lemma opp_le_opp {S T : Subobject X} : S.opp ≤ T.opp ↔ T ≤ S := by
  rw [le_opp, unopp_opp]

lemma opp_le {S : Subobject X} {T : Subobject (op X)} : S.opp ≤ T ↔ T.unopp ≤ S := by
  symm
  rw [← opp_le_opp, opp_unopp]

/-- Anti-isomorphism of subobject lattices. -/
def oppOrderIso (X : C) : Subobject X ≃o (Subobject (op X))ᵒᵈ where
  toFun := opp
  invFun := unopp
  left_inv := unopp_opp
  right_inv := opp_unopp
  map_rel_iff' := opp_le_opp

lemma unopp_injective : Function.Injective (unopp (X' := X')) :=
  Function.LeftInverse.injective opp_unopp

@[simp] lemma unopp_inj {S T : Subobject X'} : S.unopp = T.unopp ↔ S = T :=
  unopp_injective.eq_iff

lemma unopp_surjective : Function.Surjective (unopp (X' := X')) :=
  fun S => ⟨_, unopp_opp S⟩

@[simp] lemma unopp_le_unopp {S T : Subobject X'} : S.unopp ≤ T.unopp ↔ T ≤ S := by
  rw [le_unopp, opp_unopp]

lemma unopp_le {S : Subobject X'} {T : Subobject (unop X')} : S.unopp ≤ T ↔ T.opp ≤ S := by
  symm
  rw [← unopp_le_unopp, unopp_opp]

/-- Anti-isomorphism of subobject lattices. -/
def unoppOrderIso (X' : Cᵒᵖ) : Subobject X' ≃o (Subobject (unop X'))ᵒᵈ where
  toFun := unopp
  invFun := opp
  left_inv := opp_unopp
  right_inv := unopp_opp
  map_rel_iff' := unopp_le_unopp

instance [SubobjectComplete C] : SubobjectComplete Cᵒᵖ where
  exists_isLUB s := by
    obtain ⟨T, hT⟩ := SubobjectComplete.exists_isGLB (unopp '' s)
    refine ⟨T.opp, fun S hS => ?_, fun S hS => ?_⟩
    · exact le_opp.mpr (hT.1 ⟨_, hS, rfl⟩)
    · apply opp_le.mpr
      refine hT.2 ?_
      rintro _ ⟨W, hW, rfl⟩
      exact unopp_le_unopp.mpr (hS hW)

@[simp] lemma opp_bot : (⊥ : Subobject X).opp = ⊤ := (oppOrderIso X).map_bot

@[simp] lemma opp_top : (⊤ : Subobject X).opp = ⊥ := (oppOrderIso X).map_top

lemma opp_inf (S T : Subobject X) : (S ⊓ T).opp = S.opp ⊔ T.opp :=
  (oppOrderIso X).map_inf ..

lemma opp_sup (S T : Subobject X) : (S ⊔ T).opp = S.opp ⊓ T.opp :=
  (oppOrderIso X).map_sup ..

lemma opp_iSup [SubobjectComplete C] {ι : Sort*} (S : ι → Subobject X) :
    (⨆ i, S i).opp = ⨅ i, (S i).opp :=
  (oppOrderIso X).map_iSup S

lemma opp_iInf [SubobjectComplete C] {ι : Sort*} (S : ι → Subobject X) :
    (⨅ i, S i).opp = ⨆ i, (S i).opp :=
  (oppOrderIso X).map_iInf S

@[simp] lemma unopp_bot : (⊥ : Subobject X').unopp = ⊤ := (unoppOrderIso X').map_bot

@[simp] lemma unopp_top : (⊤ : Subobject X').unopp = ⊥ := (unoppOrderIso X').map_top

lemma unopp_inf (S T : Subobject X') : (S ⊓ T).unopp = S.unopp ⊔ T.unopp :=
  (unoppOrderIso X').map_inf ..

lemma unopp_sup (S T : Subobject X') : (S ⊔ T).unopp = S.unopp ⊓ T.unopp :=
  (unoppOrderIso X').map_sup ..

lemma unopp_iSup [SubobjectComplete C] {ι : Sort*} (S : ι → Subobject X') :
    (⨆ i, S i).unopp = ⨅ i, (S i).unopp :=
  (unoppOrderIso X').map_iSup S

lemma unopp_iInf [SubobjectComplete C] {ι : Sort*} (S : ι → Subobject X') :
    (⨅ i, S i).unopp = ⨆ i, (S i).unopp :=
  (unoppOrderIso X').map_iInf S

lemma opp_kernel (f : X ⟶ Y) : (kernelSubobject f).opp = imageSubobject f.op :=
  unopp_injective (by rw [unopp_opp, unopp_image, Quiver.Hom.unop_op])

lemma opp_push (f : X ⟶ Y) (S : Subobject X) :
    (S.push f).opp = S.opp.pull f.op := by
  rw [push, opp_image, op_comp, kernel_comp]
  rfl

lemma opp_pull (f : X ⟶ Y) (S : Subobject Y) :
    (S.pull f).opp = S.opp.push f.op := by
  rw [opp_as_image S, ← image_comp, ← op_comp, ← opp_kernel, kernel_comp, kernel_proj]

lemma opp_as_mk (S : Subobject X) : S.opp = mk S.proj.op := by
  rw [opp_as_image, imageSubobject_mono]

/-- Dual subobject as dual quotient. -/
def isoOpp (S : Subobject X) : op S.quot ≅ S.opp :=
  isoOfMkEq _ _ S.opp_as_mk.symm

@[reassoc (attr := simp)]
lemma isoOpp_arrow (S : Subobject X) : S.isoOpp.hom ≫ S.opp.arrow = S.proj.op := by
  simp [isoOpp]

lemma unopp_kernel (f : X' ⟶ Y') : (kernelSubobject f).unopp = imageSubobject f.unop :=
  opp_injective (by rw [opp_unopp, opp_image, Quiver.Hom.op_unop])

lemma unopp_push (f : X' ⟶ Y') (S : Subobject X') :
    (S.push f).unopp = S.unopp.pull f.unop := by
  rw [push, unopp_image, unop_comp, kernel_comp]
  rfl

lemma unopp_pull (f : X' ⟶ Y') (S : Subobject Y') :
    (S.pull f).unopp = S.unopp.push f.unop := by
  rw [unopp_as_image S, ← image_comp, ← unop_comp, ← unopp_kernel, kernel_comp, kernel_proj]

lemma unopp_as_mk (S : Subobject X') : S.unopp = mk S.proj.unop := by
  rw [unopp_as_image, imageSubobject_mono]

/-- Dual subobject as dual quotient. -/
def isoUnopp (S : Subobject X') : unop S.quot ≅ S.unopp :=
  isoOfMkEq _ _ S.unopp_as_mk.symm

@[reassoc (attr := simp)]
lemma isoUnopp_arrow (S : Subobject X') : S.isoUnopp.hom ≫ S.unopp.arrow = S.proj.unop := by
  simp [isoUnopp]

lemma opp_fmap (F : C ⥤ D) [PreservesFiniteLimits F] (S : Subobject X) :
    (S.fmap F).opp = S.opp.fmap F.op := by
  have e : S.fmap F = kernelSubobject (F.map S.proj) := by rw [← fmap_kernel, kernel_proj]
  rw [e, opp_kernel, opp_as_mk, fmap_mk]
  rfl

lemma opp_fmap_of_rightExact (F : C ⥤ D) [PreservesFiniteColimits F]
    (S : Subobject X) :
    (S.fmap F).opp = S.opp.fmap F.op := by
  have := preservesFiniteLimits_op F
  rw [fmap_def F, opp_image, opp, fmap_kernel]
  rfl

lemma unopp_fmap (F : Cᵒᵖ ⥤ Dᵒᵖ) [PreservesFiniteLimits F] (S : Subobject X') :
    (S.fmap F).unopp = S.unopp.fmap F.unop := by
  have e : S.fmap F = kernelSubobject (F.map S.proj) := by rw [← fmap_kernel, kernel_proj]
  rw [e, unopp_kernel, unopp_as_mk, fmap_mk]
  rfl

lemma unopp_fmap_of_rightExact (F : Cᵒᵖ ⥤ Dᵒᵖ) [PreservesFiniteColimits F]
    (S : Subobject X') :
    (S.fmap F).unopp = S.unopp.fmap F.unop := by
  have := preservesFiniteLimits_unop F
  rw [fmap_def F, unopp_image, unopp, fmap_kernel]
  rfl

lemma unopp_fmap_leftOp (F : C ⥤ Dᵒᵖ) [PreservesFiniteLimits F] (S : Subobject X) :
    (S.fmap F).unopp = S.opp.fmap F.leftOp := by
  have e : S.fmap F = kernelSubobject (F.map S.proj) := by rw [← fmap_kernel, kernel_proj]
  rw [e, unopp_kernel, opp_as_mk, fmap_mk]
  rfl

lemma unopp_fmap_leftOp_of_rightExact (F : C ⥤ Dᵒᵖ) [PreservesFiniteColimits F]
    (S : Subobject X) :
    (S.fmap F).unopp = S.opp.fmap F.leftOp := by
  have := preservesFiniteLimits_leftOp F
  rw [fmap_def F, unopp_image, opp, fmap_kernel]
  rfl

lemma opp_fmap_rightOp (F : Cᵒᵖ ⥤ D) [PreservesFiniteLimits F] (S : Subobject X') :
    (S.fmap F).opp = S.unopp.fmap F.rightOp := by
  have e : S.fmap F = kernelSubobject (F.map S.proj) := by rw [← fmap_kernel, kernel_proj]
  rw [e, opp_kernel, unopp_as_mk, fmap_mk]
  rfl

lemma opp_fmap_rightOp_of_rightExact (F : Cᵒᵖ ⥤ D) [PreservesFiniteColimits F]
    (S : Subobject X') :
    (S.fmap F).opp = S.unopp.fmap F.rightOp := by
  have := preservesFiniteLimits_rightOp F
  rw [fmap_def F, opp_image, unopp, fmap_kernel]
  rfl

lemma fmap_opOp (S : Subobject X) : S.fmap (opOp C) = S.opp.opp := by
  rw [← S.image_arrow, opp_image, opp_kernel, image_arrow, fmap]
  rfl

lemma fmap_unopUnop {X'' : Cᵒᵖᵒᵖ} (S : Subobject X'') :
    S.fmap (unopUnop C) = S.unopp.unopp := by
  rw [← S.image_arrow, unopp_image, unopp_kernel, image_arrow, fmap]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
