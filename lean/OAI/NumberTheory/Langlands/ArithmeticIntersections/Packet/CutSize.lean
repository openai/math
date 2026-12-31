module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWrap
import Mathlib.Tactic.Abel

/-!
# Relative rank in an interval
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}
variable {R R' T T' X Y : Cut S} {I J : Ivl S}

namespace Ivl

theorem rk_def (I : Ivl S) : I.rk = I.hi.rk - I.lo.rk := rfl
theorem size_def (I : Ivl S) (X : Cut S) : I.size X = X.rk - I.lo.rk := rfl

@[simp] theorem size_lo (I : Ivl S) : I.size I.lo = 0 := sub_self _
@[simp] theorem size_hi (I : Ivl S) : I.size I.hi = I.rk := rfl

theorem gap_eq_size_sub_size (I : Ivl S) (X Y : Cut S) :
    X.gap Y = I.size X - I.size (X ⊓ Y) := by
  rw [Cut.gap, size_def, size_def, sub_sub_sub_cancel_right]

theorem size_sup (I : Ivl S) (X Y : Cut S) :
    I.size (X ⊔ Y) = X.gap Y + I.size Y := by
  rw [size_def, size_def, Cut.rk_sup_eq]; abel

theorem size_sup_add_size_inf (I : Ivl S) (X Y : Cut S) :
    I.size (X ⊔ Y) + I.size (X ⊓ Y) = I.size X + I.size Y := by
  rw [size_sup, I.gap_eq_size_sub_size]; abel

theorem gap_hi_eq (h : I.Has X) : I.hi.gap X = I.rk - I.size X := by
  rw [I.gap_eq_size_sub_size, size_hi, inf_of_le_right h.2]

theorem Has.size_eq_gap (h : I.Has X) : I.size X = X.gap I.lo :=
  (Cut.gap_of_ge h.1).symm

theorem rk_eq_gap (I : Ivl S) : I.rk = I.hi.gap I.lo :=
  I.has_hi.size_eq_gap

theorem Has.rk_sub (h : I.Has X) : (I.sub X).rk = I.size X := by
  rw [rk_def, h.sub_hi, sub_lo, size_def]

theorem Has.rk_quot (h : I.Has X) : (I.quot X).rk = I.rk - I.size X := by
  rw [rk_def, h.quot_lo, quot_hi, rk_def, size_def, sub_sub_sub_cancel_right]

@[simp] theorem size_sub (I : Ivl S) (X Y : Cut S) : (I.sub X).size Y = I.size Y := rfl

theorem Has.size_quot (h : I.Has X) (Y : Cut S) : (I.quot X).size Y = I.size Y - I.size X := by
  rw [size_def, h.quot_lo, size_def, size_def, sub_sub_sub_cancel_right]

theorem size_change (I J : Ivl S) (X : Cut S) : I.size X = J.size X - J.size I.lo := by
  rw [size_def, size_def, size_def, sub_sub_sub_cancel_right]

@[simp] theorem size_ivl (X Y : Cut S) : X.ivl.size Y = Y.rk := by
  rw [size_def, ivl_lo, Cut.rk_bot, sub_zero]

@[simp] theorem rk_ivl (X : Cut S) : X.ivl.rk = X.rk := size_ivl X X

@[simp] theorem size_prod (I J : Ivl S) (X Y : Cut S) :
    (I.prod J).size (X.prod Y) = I.size X + J.size Y := by
  rw [size_def, prod_lo, Cut.rk_prod, Cut.rk_prod, size_def, size_def, sub_add_sub_comm]

@[simp] theorem rk_prod (I J : Ivl S) : (I.prod J).rk = I.rk + J.rk := size_prod ..

section
variable [IsOrderedAddMonoid G]

@[gcongr] theorem size_mono (I : Ivl S) (h : X ≤ Y) : I.size X ≤ I.size Y :=
  sub_le_sub (Cut.rk_mono h) le_rfl

theorem eq_of_le_of_size_ge (h : X ≤ Y) (k : I.size Y ≤ I.size X) : X = Y :=
  Cut.eq_of_le_of_rk_ge h ((sub_le_sub_iff_right _).mp k)

theorem Has.size_nonneg (h : I.Has X) : 0 ≤ I.size X := sub_nonneg.mpr (Cut.rk_mono h.1)

theorem Has.size_le (h : I.Has X) : I.size X ≤ I.rk := I.size_mono h.2

protected theorem rk_nonneg (I : Ivl S) : 0 ≤ I.rk := I.has_hi.size_nonneg

theorem Has.size_eq_zero (h : I.Has X) : I.size X = 0 ↔ X = I.lo := by
  rw [h.size_eq_gap, Cut.gap_eq_zero]
  exact ⟨fun k => le_antisymm k h.1, Eq.le⟩

theorem Has.size_eq_rk (h : I.Has X) : I.size X = I.rk ↔ X = I.hi :=
  ⟨fun e => eq_of_le_of_size_ge h.2 e.ge, fun e => by rw [e, size_hi]⟩

theorem rk_eq_zero : I.rk = 0 ↔ I.hi = I.lo := I.has_hi.size_eq_zero

theorem Within.rk_le (i : I.Within J) : I.rk ≤ J.rk :=
  sub_le_sub (Cut.rk_mono i.hi_le) (Cut.rk_mono i.lo_le)

theorem Within.size_le (i : I.Within J) (X : Cut S) : I.size X ≤ J.size X :=
  sub_le_sub le_rfl (Cut.rk_mono i.lo_le)

end

end Ivl

namespace Ivl

theorem size_ker_add_size_ran (I J : Ivl S) (R : Cut S) :
    I.size R.ker + J.size R.ran = (I.prod J).size R := by
  rw [size_def, size_def, size_def, prod_lo, Cut.rk_prod, sub_add_sub_comm,
    Cut.rk_ker_add_rk_ran]

theorem size_mulVal_add_size_dom (I J : Ivl S) (R : Cut S) :
    J.size R.mulVal + I.size R.dom = (I.prod J).size R := by
  rw [size_def, size_def, size_def, prod_lo, Cut.rk_prod, sub_add_sub_comm,
    Cut.rk_mulVal_add_rk_dom, add_comm J.lo.rk]

theorem size_image (I J : Ivl S) (R X : Cut S) :
    J.size (R.image X) = J.size R.mulVal + I.size (R.dom ⊓ X) - I.size (R.ker ⊓ X) := by
  simp only [size_def]; rw [Cut.rk_image]; abel

end Ivl

namespace Cut

namespace Hom

variable (h : R.Hom I J)
include h

theorem size : (I.prod J).size R = I.rk := by
  rw [← Ivl.size_mulVal_add_size_dom, h.mulVal, h.dom, J.size_lo, zero_add, I.size_hi]

theorem rk_eq : R.rk = J.lo.rk + I.hi.rk := by
  rw [← rk_mulVal_add_rk_dom, h.mulVal, h.dom]

theorem rank_nullity : I.size R.ker + J.size R.ran = I.rk := by
  rw [Ivl.size_ker_add_size_ran, h.size]

theorem size_image (hx : I.Has X) :
    J.size (R.image X) = I.size X - I.size (X ⊓ R.ker) := by
  rw [I.size_image, h.mulVal, h.dom, J.size_lo, zero_add, inf_of_le_right hx.2, inf_comm]

theorem size_image_eq_gap (hx : I.Has X) : J.size (R.image X) = X.gap R.ker := by
  rw [h.size_image hx, I.gap_eq_size_sub_size]

theorem size_image_of_mono (k : R.ker = I.lo) (hx : I.Has X) :
    J.size (R.image X) = I.size X := by
  rw [h.size_image_eq_gap hx, k, ← hx.size_eq_gap]

theorem size_rev_image (hy : J.Has Y) :
    I.size (R.rev.image Y) = I.size R.ker + J.size (Y ⊓ R.ran) := by
  rw [J.size_image, mulVal_rev, dom_rev, ker_rev, h.mulVal,
    inf_of_le_left hy.1, J.size_lo, sub_zero, inf_comm]

variable [IsOrderedAddMonoid G]

theorem gap_image (hx : I.Has X) (hy : I.Has Y) :
    (R.image X).gap (R.image Y) = X.gap (Y ⊔ R.ker) := by
  rw [gap_image_eq, h.dom, inf_of_le_left hx.2, inf_of_le_left hy.2]

theorem gap_image_of_mono (k : R.ker = I.lo) (hx : I.Has X) (hy : I.Has Y) :
    (R.image X).gap (R.image Y) = X.gap Y := by
  rw [h.gap_image hx hy, k, sup_of_le_left hy.1]

theorem size_image_le (hx : I.Has X) : J.size (R.image X) ≤ I.size X := by
  rw [h.size_image hx, sub_le_self_iff]
  exact (hx.inf h.rel.has_ker).size_nonneg

theorem iso_of_mono (k : R.ker = I.lo) (hr : J.rk ≤ I.rk) : R.Iso I J := by
  refine h.iso k (Ivl.eq_of_le_of_size_ge (I := J) h.rel.ran_le ?_)
  simpa only [h.rel.image_hi, J.size_hi] using hr.trans (h.size_image_of_mono k I.has_hi).ge

theorem iso_of_epi (r : R.ran = J.hi) (hr : I.rk ≤ J.rk) : R.Iso I J := by
  refine h.iso (h.rel.has_ker.size_eq_zero.mp ?_) r
  refine le_antisymm ?_ h.rel.has_ker.size_nonneg
  rw [← h.rank_nullity, r, J.size_hi] at hr
  exact add_le_iff_nonpos_left.mp hr

end Hom

namespace Iso

variable (h : R.Iso I J)
include h

theorem rk_eq : I.rk = J.rk := by
  rw [← h.hom.rank_nullity, h.ker, h.ran, I.size_lo, J.size_hi, zero_add]

theorem size_image (hx : I.Has X) : J.size (R.image X) = I.size X :=
  h.hom.size_image_of_mono h.ker hx

theorem gap_image [IsOrderedAddMonoid G] (hx : I.Has X) (hy : I.Has Y) :
    (R.image X).gap (R.image Y) = X.gap Y :=
  h.hom.gap_image_of_mono h.ker hx hy

end Iso

end Cut

namespace Ivl

@[simp] theorem size_ident (I : Ivl S) : (I.prod I).size I.ident = I.rk := I.hom_ident.size

@[simp] theorem rk_ident (I : Ivl S) : I.ident.rk = I.lo.rk + I.hi.rk := I.hom_ident.rk_eq


@[simp] theorem gap_ident (I J : Ivl S) :
    I.ident.gap J.ident = I.lo.gap J.lo + I.hi.gap J.hi := by
  let K : Ivl S := ⟨_, _, inf_le_inf I.le J.le⟩
  have e : I.ident ⊓ J.ident = K.ident := Cut.ext fun _ => and_and_and_comm
  rw [Cut.gap, Cut.gap, Cut.gap, e, rk_ident, rk_ident, sub_add_sub_comm]

end Ivl

namespace Cut

theorem ident_ivl (X : Cut S) : X.ivl.ident = X.diag := by
  rw [Ivl.ident_eq, Ivl.ivl_lo, Ivl.ivl_hi, prod_bot_bot, sup_bot_eq]

@[simp] theorem rk_diag (X : Cut S) : X.diag.rk = X.rk := by
  rw [← ident_ivl, Ivl.rk_ident, Ivl.ivl_lo, Ivl.ivl_hi, Cut.rk_bot, zero_add]

@[simp] theorem gap_diag (X Y : Cut S) : X.diag.gap Y.diag = X.gap Y := by
  rw [← ident_ivl, ← ident_ivl, Ivl.gap_ident]
  simp

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
