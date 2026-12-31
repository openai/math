module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAdd
import Mathlib.Tactic.Abel

/-!
# Addition and rank for linear relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

section
open Pt
variable {S : PP Mat} {I J K : Ivl S} {R T X Y : Cut S}

namespace Cut

theorem neg_inf (R T : Cut S) : -(R ⊓ T) = -R ⊓ -T := ext fun _ => Iff.rfl

theorem wrap_neg (R : Cut S) (I J : Ivl S) : (-R).wrap I J = -R.wrap I J := by
  rw [wrap_eq, wrap_eq, neg_seq, seq_neg]

theorem Fits.neg (h : R.Fits I J) : (-R).Fits I J where
  hi_le_dom := by rw [dom_neg]; exact h.hi_le_dom
  image_hi_le := by rw [image_neg]; exact h.image_hi_le
  image_lo_le := by rw [image_neg]; exact h.image_lo_le

theorem Fits.add (h : R.Fits I J) (g : T.Fits I J) : (R + T).Fits I J where
  hi_le_dom := by rw [dom_add]; exact le_inf h.hi_le_dom g.hi_le_dom
  image_hi_le := (image_add_le ..).trans (sup_le h.image_hi_le g.image_hi_le)
  image_lo_le := (image_add_le ..).trans (sup_le h.image_lo_le g.image_lo_le)

theorem Fits.wrap_add (h : R.Fits I J) (g : T.Fits I J) :
    (R + T).wrap I J = R.wrap I J + T.wrap I J := by
  refine (h.add g).wrap_eq_of_mem (h.hom_wrap.add g.hom_wrap) ?_
  intro x y hx
  rw [pair_mem_add, pair_mem_add]
  rintro ⟨u, v, hu, hv, e⟩
  exact ⟨u, v, h.mem_wrap hx hu, g.mem_wrap hx hv, e⟩

end Cut
end


variable {G : Type} [AddCommGroup G] [PartialOrder G] {S : RankPP Mat G}
variable {R R' T T' X Y : Cut S} {I J : Ivl S}

namespace Cut

@[simp] theorem rk_neg (R : Cut S) : (-R).rk = R.rk := by
  rw [← rk_ker_add_rk_ran, ker_neg, ran_neg, rk_ker_add_rk_ran]

@[simp] theorem gap_neg (R T : Cut S) : (-R).gap (-T) = R.gap T := by
  rw [Cut.gap, ← neg_inf, rk_neg, rk_neg, Cut.gap]

theorem rk_add (R T : Cut S) :
    (R + T).rk = (R.rk + T.rk) - ((R.dom ⊔ T.dom).rk + (R.mulVal ⊓ T.mulVal).rk) := by
  rw [← rk_mulVal_add_rk_dom, dom_add, mulVal_add, rk_inf, rk_sup,
    ← rk_mulVal_add_rk_dom R, ← rk_mulVal_add_rk_dom T]
  abel

theorem gap_add [IsOrderedAddMonoid G] (R R' T T' : Cut S) :
    (R + T).gap (R' + T') ≤ R.gap R' + T.gap T' := by
  calc
    _ ≤ (R + T).rk - ((R ⊓ R') + (T ⊓ T')).rk :=
      sub_le_sub le_rfl (Cut.rk_mono
        (le_inf (add_mono inf_le_left inf_le_left) (add_mono inf_le_right inf_le_right)))
    _ ≤ _ := by
      rw [rk_add, rk_add, Cut.gap, Cut.gap, sub_add_sub_comm,
        sub_sub_sub_comm, sub_le_self_iff, sub_nonneg]
      gcongr <;> exact inf_le_left

theorem gap_sub [IsOrderedAddMonoid G] (R R' T T' : Cut S) :
    (R - T).gap (R' - T') ≤ R.gap R' + T.gap T' := by
  rw [sub_def, sub_def, ← gap_neg T T']
  exact gap_add ..

theorem Hom.gap_eq_size (h : R.Hom I J) (g : T.Hom I J) :
    R.gap T = J.size (R - T).ran := by
  have m : (R ⊓ T).mulVal = J.lo := by rw [mulVal_inf, h.mulVal, g.mulVal, inf_idem]
  rw [Cut.gap, h.rk_eq, ← rk_mulVal_add_rk_dom (R ⊓ T), ← ker_sub, m, add_sub_add_left_eq_sub]
  rw [← add_right_inj (a := I.size (R - T).ker), (h.sub g).rank_nullity,
    Ivl.size_def, Ivl.rk_def]
  abel

theorem Hom.gap_comm (h : R.Hom I J) (g : T.Hom I J) : R.gap T = T.gap R := by
  rw [Cut.gap, Cut.gap, inf_comm, h.rk_eq, g.rk_eq]

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
