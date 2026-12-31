module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor

/-!
# Sector restriction preserves tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X X' Y Y' : R.B}

theorem SectorOf.tailOut_tensor [Grouping R] {u v : R.Place}
    (h : v.SectorOf u) (d) (A B : R.C) :
    u.tailOut v d A ⊗ₐ u.tailOut v d B ≫ₐ (v.tailMul d A B).hom =
      (u.tailMul d A B).hom ≫ₐ u.tailOut v d (A ⊗ₒ B) := by
  apply ((u.isTail_cut d A).tensor (u.isTail_cut d B)).epic.cancel.mp
  rw [← Mor.seq_assoc, tMap_seq_tMap, h.cut_tailOut, h.cut_tailOut, cut_tailMul,
    ← Mor.seq_assoc, cut_tailMul, h.cut_tailOut]

variable [SlopeTensor R]

section
variable (u : R.Place) [u.Central]
  (f : Mor (u.formalF X) (u.formalF X')) (g : Mor (u.formalF Y) (u.formalF Y'))

theorem onTail_tm (d) :
    (u.tailMul d (R.obj X) (R.obj Y)).hom ≫ₐ u.onTail d (u.formalT.tm f g) =
      u.onTail d f ⊗ₐ u.onTail d g ≫ₐ (u.tailMul d (R.obj X') (R.obj Y')).hom :=
  congrArg ((win d).map) (u.formalT.mul_tm f g)

omit [SlopeTensor R] in
private theorem helper {A B : u.L} {p q : Mor A B}
    (e : u.bounded.map p = u.bounded.map q) : p = q := e

theorem toL_tm :
    u.toL (u.formalT.tm f g) = u.toL f ⊗ₐ u.toL g := by
  apply helper
  rw [bounded_tensor]
  change (bd _).map ((u.formalT.mul X Y).inv ≫ₐ f ⊗ₐ g ≫ₐ (u.formalT.mul X' Y').hom) = _
  rw [AF.map_seq, AF.map_seq, BF.bd_tensor]
  rfl

end

namespace SectorOf

open CategoryTheory.Langlands

variable [Grouping R] {u v : R.Place} [u.Central] [v.Central] (h : v.SectorOf u)
include h

theorem resF_tm (f : Mor (u.formalF X) (u.formalF X')) (g : Mor (u.formalF Y) (u.formalF Y')) :
    u.resF v (u.formalT.tm f g) = v.formalT.tm (u.resF v f) (u.resF v g) := by
  symm
  apply (h.eq_resF_iff ..).mpr
  intro d
  apply (u.tailMul d (R.obj X) (R.obj Y)).hom_isIso.cancel_left.mp
  erw [raₐ% onTail_tm, ← h.tailOut_tensor, ← Mor.seq_assoc,
    ← h.tailOut_tensor, Mor.seq_assoc, onTail_tm,
    raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap, h.tailOut_resF, h.tailOut_resF]

private theorem resL_tensor_toL (f : Mor (u.formalF X) (u.formalF X'))
    (g : Mor (u.formalF Y) (u.formalF Y')) :
    u.resL v (u.toL f ⊗ₐ u.toL g) = u.resL v (u.toL f) ⊗ₐ u.resL v (u.toL g) := by
  erw [← toL_tm, h.resL_toL, h.resL_toL, h.resL_toL, h.resF_tm, toL_tm]

set_option backward.isDefEq.respectTransparency.types false in
theorem resL_tensor (f : Mor (u.atL X) (u.atL X')) (g : Mor (u.atL Y) (u.atL Y')) :
    u.resL v (f ⊗ₐ g) = u.resL v f ⊗ₐ u.resL v g := by
  obtain ⟨s,_,a,ha⟩ := u.exists_num f
  obtain ⟨t,_,b,hb⟩ := u.exists_num g
  rw [← toL_tau] at ha hb
  have hi : (u.resL v
      (u.toL (tau s (u.formalF X')) ⊗ₐ u.toL (tau t (u.formalF Y')))).IsIso := by
    rw [toL_tau, toL_tau]
    exact h.resLFun.map_isIso (((tau_isIso s (u.atL X')).iso.tensor
      (tau_isIso t (u.atL Y')).iso).hom_isIso)
  apply hi.cancel_right.mp
  rw [← h.resL_seq, tMap_seq_tMap, ← ha, ← hb, h.resL_tensor_toL,
    h.resL_tensor_toL, tMap_seq_tMap, ← h.resL_seq, ← h.resL_seq, ha, hb]

/-- Restriction bundled as a (strict) tensor functor. -/
@[instance_reducible] def resLT (h : v.SectorOf u) : TFun u.L v.L where
  toAF := h.resLFun
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by
    apply StrictTFun.mul_nat
    exact h.resL_tensor f g
  assoc A B C := by
    apply StrictTFun.assoc
    exact h.resL_map (tAssoc (u.ofL A) (u.ofL B) (u.ofL C)).hom
  braid A B := by
    apply StrictTFun.braid
    exact h.resL_map (tBraid (u.ofL A) (u.ofL B)).hom
  lunit A := by
    apply StrictTFun.lunit
    exact h.resL_map (tLUnit (u.ofL A)).hom
  runit A := by
    apply StrictTFun.runit
    exact h.resL_map (tRUnit (u.ofL A)).hom

end SectorOf
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
