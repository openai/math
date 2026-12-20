module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Layer
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# The lift price: submodularity

The raw bill is distance (rent) plus fee. Sorting two pairs of
cuts (local target and generic lift) cannot increase the sum of two
bills: the defect in specializing the meet and join is covered
by the saving in fees. This gives submodularity by taking infima.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

/-- Normalized local distance, used on local cuts. -/
def rent (W : Coh) (T : ℝ) (A : W.C.Ob) (U V : W.C.Back.Cut) : ℝ :=
  W.bmass.d1 U V / (T * W.r A)

variable {W : Coh} {v : W.Place} {T : ℝ} {A B : W.C.Ob}
variable {X Y : W.G.Back.Cut} {U V U' V' : W.C.Back.Cut}

theorem rent_comm (W : Coh) (T A U V) : W.rent T A U V = W.rent T A V U := by
  simp only [rent, Charge.d1, add_comm]

@[simp] theorem rent_self (W : Coh) (T A U) : W.rent T A U U = 0 := by
  simp [rent, Charge.d1, Charge.gap]

theorem rent_of_le (h : U ≤ V) (T A) :
    W.rent T A U V = W.bmass.gap V U / (T * W.r A) := by
  simp only [rent, Charge.d1, Charge.gap, inf_of_le_left h, sub_self, zero_add]

namespace Place

theorem liftBill_eq (v : W.Place) (T A U X) :
    v.liftBill T A U X = W.rent T A (v.bar T A X) U + W.fee T A X := rfl

/-- Normalization hypotheses for lift prices. -/
structure Rate (v : W.Place) (T : ℝ) (A : W.C.Ob) : Prop where
  normal : v.Normal
  tpos : 0 < T
  register : W.Register A

namespace Rate
variable (r : v.Rate T A)
include r

@[wt_fwd] theorem tnonneg : 0 ≤ T := r.tpos.le

attribute [wt_fwd] register

theorem bundle : W.Bundle A := r.register.bundle
theorem pos : 0 < W.r A := r.register.pos
theorem den_pos : 0 < T * W.r A := mul_pos r.tpos r.pos
theorem extd : v.Extended := r.normal.toExtended

theorem extend (b : W.Register B) : v.Rate T B := ⟨r.normal, r.tpos, b⟩

variable [BackLocal] [W.Strict]

private theorem local_cut (u : U ≤ (v.bred T A).full) : W.bmass.loc.Local U :=
  (v.strict_bred r.tnonneg A).of_le u

theorem rent_nonneg (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full) :
    0 ≤ W.rent T A U V :=
  div_nonneg (W.bmass.loc.d1_nonneg (r.local_cut u) (r.local_cut w)) r.den_pos.le

theorem rent_triangle (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full)
    (u' : U' ≤ (v.bred T A).full) :
    W.rent T A U U' ≤ W.rent T A U V + W.rent T A V U' := by
  unfold rent
  rw [← add_div]
  exact div_le_div_of_nonneg_right (W.bmass.loc.d1_triangle (r.local_cut u)
    (r.local_cut w) (r.local_cut u')) r.den_pos.le

theorem rent_sort (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full)
    (u' : U' ≤ (v.bred T A).full) (w' : V' ≤ (v.bred T A).full) :
    W.rent T A (U ⊓ V) (U' ⊓ V') + W.rent T A (U ⊔ V) (U' ⊔ V') ≤
      W.rent T A U U' + W.rent T A V V' := by
  unfold rent Charge.d1
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ r.den_pos.le
  rw [add_add_add_comm, add_add_add_comm (W.bmass.gap U U')]
  exact add_le_add
    (W.bmass.loc.gap_sort (r.local_cut u) (r.local_cut w) _ _)
    (W.bmass.loc.gap_sort (r.local_cut u') (r.local_cut w') _ _)

open OAI.NumberTheory.HeckeWeil.AR

theorem rent_bar (x : W.BHost A X) (y : W.BHost A Y) :
    W.rent T A (v.bar T A X) (v.bar T A Y) ≤ dist X Y / W.r A := by
  rw [rent, ← mul_div_mul_left (dist X Y) _ r.tpos.ne', Cut.dist_eq, d1, mul_add]
  exact div_le_div_of_nonneg_right
    (add_le_add (r.normal.gap_bar_le r.tnonneg x y) (r.normal.gap_bar_le r.tnonneg y x))
    r.den_pos.le

theorem rent_defect (x : W.Regular A X) (y : W.Regular A Y) :
    W.rent T A (v.bar T A (X ⊓ Y)) (v.bar T A X ⊓ v.bar T A Y) +
    W.rent T A (v.bar T A (X ⊔ Y)) (v.bar T A X ⊔ v.bar T A Y) +
    (W.fee T A (X ⊓ Y) + W.fee T A (X ⊔ Y)) ≤ W.fee T A X + W.fee T A Y := by
  rw [rent_of_le (r.extd.bar_inf_le r.tnonneg x.toBHost y.toBHost), rent_comm,
    rent_of_le (r.extd.le_bar_sup r.tnonneg x.toBHost y.toBHost)]
  unfold fee
  rw [← add_div, ← add_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ r.den_pos.le
  linarith only [x.charge_inf y v r.tnonneg, x.charge_sup y v r.tnonneg]

variable [BackAPI]

theorem liftBill_nonneg (u : U ≤ (v.bred T A).full) (x : W.Regular A X) :
    0 ≤ v.liftBill T A U X :=
  add_nonneg (r.rent_nonneg (v.bar_le ..) u) (x.fee_nonneg r.register r.tpos)

theorem liftBill_submod (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full)
    (x : W.Regular A X) (y : W.Regular A Y) :
    v.liftBill T A (U ⊓ V) (X ⊓ Y) + v.liftBill T A (U ⊔ V) (X ⊔ Y) ≤
      v.liftBill T A U X + v.liftBill T A V Y := by
  simp_rw [liftBill_eq]
  have bx := v.bar_le T A X
  have by' := v.bar_le T A Y
  have ib : v.bar T A X ⊓ v.bar T A Y ≤ _ := inf_le_left.trans bx
  have il : U ⊓ V ≤ _ := inf_le_left.trans u
  linarith only [r.rent_defect x y, r.rent_sort bx by' u w,
    r.rent_triangle (v.bar_le T A (X ⊓ Y)) ib il,
    r.rent_triangle (v.bar_le T A (X ⊔ Y)) (sup_le bx by') (sup_le u w)]

omit [BackLocal] [W.Strict] in
theorem le_liftPrice {s : ℝ} (h : ∀ ⦃X⦄, W.Regular A X → s ≤ v.liftBill T A U X) :
    s ≤ v.liftPrice T A U := by
  apply le_csInf
  · exact ⟨_, _, r.bundle.regular_bot, rfl⟩
  · rintro _ ⟨_, hx, rfl⟩
    exact h hx

theorem liftPrice_le_bill (u : U ≤ (v.bred T A).full) (x : W.Regular A X) :
    v.liftPrice T A U ≤ v.liftBill T A U X := by
  refine csInf_le ⟨0, ?_⟩ ⟨_, x, rfl⟩
  rintro _ ⟨_, hx, rfl⟩
  exact r.liftBill_nonneg u hx

theorem liftPrice_le (u : U ≤ (v.bred T A).full) (x : W.Regular A X) :
    v.liftPrice T A U ≤ W.rent T A (v.bar T A X) U + W.fee T A X :=
  r.liftPrice_le_bill u x

theorem liftPrice_nonneg (u : U ≤ (v.bred T A).full) : 0 ≤ v.liftPrice T A U :=
  r.le_liftPrice fun _ => r.liftBill_nonneg u

omit [BackLocal] [W.Strict] in
theorem exists_bill (U) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, W.Regular A X ∧ v.liftBill T A U X ≤ v.liftPrice T A U + ε := by
  by_contra! h
  exact (r.le_liftPrice (fun X hx => (h X hx).le)).not_gt (lt_add_of_pos_right _ hε)

theorem liftPrice_compare (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full) :
    v.liftPrice T A U ≤ v.liftPrice T A V + W.rent T A U V := by
  rw [← sub_le_iff_le_add, rent_comm]
  refine r.le_liftPrice fun X x => ?_
  rw [liftBill_eq]
  linarith only [r.liftPrice_le u x, r.rent_triangle (v.bar_le T A X) w u]

theorem liftPrice_submod (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full) :
    v.liftPrice T A (U ⊓ V) + v.liftPrice T A (U ⊔ V) ≤
      v.liftPrice T A U + v.liftPrice T A V := by
  rw [← sub_le_iff_le_add]
  refine r.le_liftPrice fun X x => ?_
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine r.le_liftPrice fun Y y => ?_
  rw [sub_le_iff_le_add']
  exact (add_le_add
    (r.liftPrice_le_bill (inf_le_left.trans u) (x.inf y))
    (r.liftPrice_le_bill (sup_le u w) (x.sup y))).trans (r.liftBill_submod u w x y)

theorem liftPrice_le_fee (x : W.Regular A X) :
    v.liftPrice T A (v.bar T A X) ≤ W.fee T A X := by
  simpa using r.liftPrice_le (v.bar_le T A X) x

theorem liftPrice_free (x : W.Free A X) :
    v.liftPrice T A (v.bar T A X) = 0 :=
  le_antisymm ((r.liftPrice_le_fee x.toRegular).trans_eq (x.fee T))
    (r.liftPrice_nonneg (v.bar_le ..))

theorem liftPrice_bot : v.liftPrice T A ⊥ = 0 := by
  rw [← v.bar_bot r.tnonneg r.bundle]
  exact r.liftPrice_free r.register.neutral.free_bot

theorem liftPrice_full : v.liftPrice T A (v.bred T A).full = 0 := by
  rw [← v.bar_full r.tnonneg r.bundle]
  exact r.liftPrice_free r.register.neutral.free_full

variable {f : W.C.Back.Arr}

omit [BackLocal] [W.Strict] r in
theorem rent_map (u : U ≤ (v.bred T A).full) (w : V ≤ (v.bred T A).full)
    (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    W.rent T B ((v.bredArr T f).map U) ((v.bredArr T f).map V) = W.rent T A U V := by
  have h : (v.bredArr T f).src = v.bred T A := by wt
  rw [← h] at u w
  unfold rent Charge.d1
  rw [W.bmass.gap_map _ u, W.bmass.gap_map _ w, Arr.comap_map_of_le _ u,
    Arr.comap_map_of_le _ w, W.r_iso hf.front_eq i.front]
  all_goals rw [(v.iso_bredArr T i).mono.ker]; exact bot_le

private theorem liftPrice_map_le (u : U ≤ (v.bred T A).full)
    (b : W.Register B) (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    v.liftPrice T B ((v.bredArr T f).map U) ≤ v.liftPrice T A U := by
  refine r.le_liftPrice fun X x => ?_
  refine ((r.extend b).liftPrice_le (by wt) (x.map b.bundle hf)).trans_eq ?_
  rw [← r.extd.map_bar_of_iso r.tnonneg x.toBHost b.bundle hf i, x.fee_map hf i,
    rent_map (v.bar_le ..) u hf i, liftBill_eq]

theorem liftPrice_map (u : U ≤ (v.bred T A).full)
    (b : W.Register B) (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    v.liftPrice T B ((v.bredArr T f).map U) = v.liftPrice T A U := by
  refine le_antisymm (r.liftPrice_map_le u b hf i) ?_
  have h : (v.bredArr T f).map U ≤ (v.bred T B).full := by wt
  refine le_trans ?_ ((r.extend b).liftPrice_map_le h r.register (by wt) i.inv)
  rwₒ [← Arr.map_comp, ← v.bredArr_comp, i.inv_comp, hf.src, v.bredArr_id,
    Ob.map_id, inf_of_le_left u]

open MeasureTheory
variable [W.Metric] {x : W.G.Back.NFlag}

theorem integrable_liftPrice (hx : x.host = W.H A) (xs : x.Simple) :
    Integrable (fun t => v.liftPrice T A (v.bar T A (x.cut t))) :=
  xs.integrable hx (fun U => v.liftPrice T A (v.bar T A U))
    (r.liftPrice_free r.register.neutral.free_bot)
    (r.liftPrice_free r.register.neutral.free_full)

theorem liftPriceF_le_feeF (hx : W.StepF A x) :
    v.liftPriceF T A x ≤ W.feeF T A x :=
  integral_mono (r.integrable_liftPrice hx.host hx.simple)
    (hx.fee_integrable r.register.neutral _) (fun t => r.liftPrice_le_fee (hx.regular t))

end Rate
end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
