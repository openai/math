module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAlg

/-!
# Cylinders in tensor products of intervals
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl

variable {S : PP Mat} {I J : Ivl S} {X Y X' Y' : Cut S}

open Cut (tensor_mono)

theorem rect_mono (I J : Ivl S) (hx : X ≤ X') (hy : Y ≤ Y') :
    I.rect J X Y ≤ I.rect J X' Y' :=
  sup_le_sup (tensor_mono hx hy) le_rfl

theorem corect_mono (I J : Ivl S) (hx : X ≤ X') (hy : Y ≤ Y') :
    I.corect J X Y ≤ I.corect J X' Y' :=
  sup_le_sup (tensor_mono hx le_rfl) (tensor_mono le_rfl hy)

theorem cyl_mono (I J : Ivl S) : Monotone (I.cyl J) :=
  fun _ _ h => I.rect_mono J h le_rfl

theorem rect_hi_right (I J : Ivl S) (X) :
    I.rect J X J.hi = I.cyl J X := rfl

theorem rect_hi_left (I J : Ivl S) (Y) :
    I.rect J I.hi Y = J.cyl I Y := I.rect_comm ..

@[simp] theorem rect_hi_hi (I J : Ivl S) :
    I.rect J I.hi J.hi = (I ⊗ᵥ J).hi :=
  sup_eq_left.mpr (I ⊗ᵥ J).le

@[simp] theorem corect_lo_lo (I J : Ivl S) :
    I.corect J I.lo J.lo = (I ⊗ᵥ J).lo := rfl

theorem Has.rect (hx : I.Has X) (hy : J.Has Y) :
    (I ⊗ᵥ J).Has (I.rect J X Y) :=
  ⟨le_sup_right, (I.rect_mono J hx.2 hy.2).trans_eq (I.rect_hi_hi J)⟩

theorem Has.corect (hx : I.Has X) (hy : J.Has Y) :
    (I ⊗ᵥ J).Has (I.corect J X Y) :=
  ⟨I.corect_mono J hx.1 hy.1, sup_le (tensor_mono hx.2 le_rfl) (tensor_mono le_rfl hy.2)⟩

theorem Has.cyl (hx : I.Has X) (J : Ivl S) : (I ⊗ᵥ J).Has (I.cyl J X) :=
  hx.rect J.has_hi

theorem rect_lo_right (hx : I.Has X) (J : Ivl S) :
    I.rect J X J.lo = (I ⊗ᵥ J).lo :=
  sup_eq_right.mpr ((tensor_mono hx.2 le_rfl).trans le_sup_right)

theorem rect_lo_left (I : Ivl S) (hy : J.Has Y) :
    I.rect J I.lo Y = (I ⊗ᵥ J).lo :=
  sup_eq_right.mpr ((tensor_mono le_rfl hy.2).trans le_sup_left)

@[simp] theorem rect_lo_lo (I J : Ivl S) :
    I.rect J I.lo J.lo = (I ⊗ᵥ J).lo :=
  rect_lo_right I.has_lo J

@[simp] theorem cyl_lo (I J : Ivl S) : I.cyl J I.lo = (I ⊗ᵥ J).lo :=
  rect_lo_left I J.has_hi

@[simp] theorem cyl_hi (I J : Ivl S) : I.cyl J I.hi = (I ⊗ᵥ J).hi := I.rect_hi_hi J

theorem corect_hi_left (I : Ivl S) (hy : J.Has Y) :
    I.corect J I.hi Y = (I ⊗ᵥ J).hi :=
  sup_eq_left.mpr (tensor_mono le_rfl hy.2)

theorem corect_hi_right (hx : I.Has X) (J : Ivl S) :
    I.corect J X J.hi = (I ⊗ᵥ J).hi :=
  sup_eq_right.mpr (tensor_mono hx.2 le_rfl)

@[simp] theorem corect_hi_hi (I J : Ivl S) :
    I.corect J I.hi J.hi = (I ⊗ᵥ J).hi :=
  corect_hi_right I.has_hi J

theorem cyl_eq (hx : I.Has X) (J : Ivl S) :
    I.cyl J X = X ⊗ᵤ J.hi ⊔ I.hi ⊗ᵤ J.lo := by
  rw [cyl, rect, tensor_lo, ← sup_assoc, sup_eq_left.mpr (tensor_mono hx.1 le_rfl)]

theorem cyl_eq' (hx : I.Has X) (J : Ivl S) :
    I.cyl J X = J.lo ⊗ᵤ I.hi ⊔ J.hi ⊗ᵤ X := by
  rw [cyl_eq hx, sup_comm, Cut.tensor_comm, Cut.tensor_comm X]

theorem corect_lo_right (hx : I.Has X) (J : Ivl S) :
    I.corect J X J.lo = I.cyl J X :=
  (cyl_eq hx J).symm

theorem corect_lo_left (I : Ivl S) (hy : J.Has Y) :
    I.corect J I.lo Y = J.cyl I Y :=
  (cyl_eq' hy I).symm

theorem corect_eq (hx : I.Has X) (hy : J.Has Y) :
    I.corect J X Y = I.cyl J X ⊔ J.cyl I Y := by
  rw [corect, cyl, rect, cyl, rect, tensor_comm J, Cut.tensor_comm Y, sup_sup_sup_comm,
    sup_idem]
  exact (sup_eq_left.mpr (hx.corect hy).1).symm

theorem strip_inf (hx : I.Has X) (hy : J.Has Y)
    (d : DirectKeys I.hi.keys J.hi.keys) :
    (X ⊗ᵤ J.hi) ⊓ (I.hi ⊗ᵤ Y) = X ⊗ᵤ Y := by
  let hs := I.hi.in_keys
  let ht := J.hi.in_keys
  rw [← Cut.inf_tensor_inf_of (fun _ h => hs (hx.2 h)) ht hs (fun _ h => ht (hy.2 h)) d,
    inf_of_le_left hx.2, inf_of_le_right hy.2]

theorem rect_eq_of (hx : I.Has X) (hy : J.Has Y)
    (d : DirectKeys I.hi.keys J.hi.keys) :
    I.rect J X Y = I.cyl J X ⊓ J.cyl I Y := by
  symm
  rw [cyl_eq hx, cyl_eq' hy, sup_comm,
    sup_inf_assoc_of_le _ ((tensor_mono le_rfl hy.1).trans le_sup_right),
    inf_comm, sup_inf_assoc_of_le _ (tensor_mono hx.1 le_rfl), inf_comm, strip_inf hx hy d,
    rect, tensor_lo]
  ac_rfl

theorem tensor_lo_inf_tensor (hx : I.Has X) (hy : J.Has Y)
    (d : DirectKeys I.hi.keys J.hi.keys) :
    (I ⊗ᵥ J).lo ⊓ (X ⊗ᵤ Y) = I.lo ⊗ᵤ Y ⊔ X ⊗ᵤ J.lo := by
  rw [tensor_lo, ← strip_inf hx hy d, ← inf_assoc,
    sup_inf_assoc_of_le _ (tensor_mono hx.1 le_rfl),
    inf_comm (I.hi ⊗ᵤ _), strip_inf hx J.has_lo d, sup_comm,
    sup_inf_assoc_of_le _ (tensor_mono hx.2 hy.1),
    strip_inf I.has_lo hy d, sup_comm]

theorem tensor_quot_quot (hx : I.Has X) (hy : J.Has Y) :
    I.quot X ⊗ᵥ J.quot Y = (I ⊗ᵥ J).quot (I.corect J X Y) := by
  refine Ivl.ext ?_ rfl
  rw [tensor_lo, quot_lo, quot_lo, quot_lo, hx.clamp_eq, hy.clamp_eq,
    (hx.corect hy).clamp_eq]
  rfl

theorem quot_tensor (hx : I.Has X) (J : Ivl S) :
    I.quot X ⊗ᵥ J = (I ⊗ᵥ J).quot (I.cyl J X) := by
  refine Ivl.ext ?_ rfl
  rw [tensor_lo, quot_lo, quot_lo, hx.clamp_eq, (hx.cyl J).clamp_eq, cyl_eq hx]
  rfl

@[simp] theorem cyl_unit (hx : I.Has X) : I.cyl Cut.unit.ivl X = X := by
  rw [cyl_eq hx, ivl_lo, ivl_hi, Cut.tensor_unit, Cut.tensor_bot, sup_bot_eq]

theorem rect_ivl (A B X Y : Cut S) :
    A.ivl.rect B.ivl X Y = X ⊗ᵤ Y := by
  rw [rect, ivl_tensor, ivl_lo, sup_bot_eq]

theorem cyl_ivl (hx : I.Has X) (Y) :
    I.cyl (Cut.ivl Y) X = X ⊗ᵤ Y := by
  rw [cyl_eq hx, ivl_lo, ivl_hi, Cut.tensor_bot, sup_bot_eq]

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
