module
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Reflecting fibers

A length-preserving total equivalence reflects rank and completeness; the cut map gives a bijective isometry on fibers. Rectangle-preserving tensor maps reflect the length product laws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open OAI.NumberTheory.HeckeWeil.AR Arr
variable {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]

variable [D.Length] [C.Length] [F.LengthPreserving]

include F

section
variable [F.Reflects]

theorem reflect_ranked [D.Ranked] : C.Ranked := by
  apply Ranked.ofFiber
  intro X U V h v
  have u := h.le.trans v
  rw [← F.len_cut (by wt) u, ← F.len_cut (by wt) v]
  exact Ranked.strict (lt_of_le_of_ne (F.cut_mono h.le)
    (fun e => h.ne ((F.cut_inj (by wt) u v).mp e)))

variable [F.CutSurj]

def fiberIsometry (X : C.Ob) : Set.Iic X.full ≃ᵢ Set.Iic (F.ob X).full where
  toFun U := ⟨F.cut U, F.cut_le_full (by wt) U.2⟩
  invFun V := ⟨F.liftCut X V, by rw [Set.mem_Iic]; wt⟩
  left_inv U := Subtype.ext (F.liftCut_cut (by wt) U.2)
  right_inv V := Subtype.ext (F.cut_liftCut (by wt) V.2)
  isometry_toFun := Isometry.of_dist_eq fun U V => F.dist_cut (by wt) U.2 V.2

theorem reflect_complete [D.Complete] : C.Complete := by
  have := F.reflect_ranked
  apply Complete.ofFiber
  exact fun X => completeSpace_coe_iff_isComplete.mp
    ((F.fiberIsometry X).completeSpace_iff.mpr (Complete.complete _))
end

theorem reflect_productLength [C.Tensor] [D.Tensor] [C.Rectangle] [D.Rectangle]
    [F.Sym] [F.Rect] [D.ProductLength] : C.ProductLength where
  len_one := by
    rwₒ [← Link.len_cut (1 : F.Link), Link.cut_one, ProductLength.len_one]
  len_mul {X Y U V} u v := by
    rwₒ [← Link.len_cut (F.link X * F.link Y), Link.cut_mul, ProductLength.len_mul
      (X := (F.link X).tgt) (Y := (F.link Y).tgt), Link.len_cut, Link.len_cut]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
