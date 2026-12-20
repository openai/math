module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Direct.Restr
public import OAI.NumberTheory.HeckeWeil.AR.Angle
import OAI.NumberTheory.RankCircuits.Cash

/-!
# An API for restricted charges

We use numerical charges, not specialization targets, in the ultralimit.
Record here the axioms and constructions we need; ultralimits in another file.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

variable {L : Type*} [RankLat L]

def bid (x : L) (z : F L) : ℝ := pair (indic x) z

lemma bid_restr {C : L} (x : Set.Iic C) (z : F L) : bid x (restr C z) = bid x.val z := by
  unfold bid indic
  rw [pair_comm, pair_comm (ind (x.val)) z, ← integral_layer_pair, ← integral_layer_pair]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [layer, pair_ind, top_inf_eq]
  rw [len_Iic, len_Iic, Set.Iic.coe_inf, coe_cut_restr, inf_comm C, inf_assoc, inf_eq_right.mpr (show x.val ≤ C from x.prop)]

lemma bid_top (z : F L) : bid ⊤ z = len z := by
  rw [bid, indic, ind_top, pair_anchor_left, one_mul]


section Pad

variable {C : L}

def padLevels (z : F (Set.Iic C)) (t : ℝ) : L :=
  if t ≤ 0 then ⊤ else (cut z t).val

private lemma pad_tail (z : F (Set.Iic C)) :
    tailLen (padLevels z) = tailLen (cut (z ⊔ 0)) := by
  funext t
  simp only [tailLen, padLevels, cut_sup, cut_zero]
  split
  · rw [sup_top_eq, len_top, len_top, sub_self, sub_self]
  · rw [sup_bot_eq, len_Iic]

/-- Extend (the positive part of) z by zero off C. -/
def padPos (z : F (Set.Iic C)) : F L := assemble _ (padLevels z)

private lemma cut_pad (z : F (Set.Iic C)) : cut (padPos z) = padLevels z := by
  refine cut_assemble (X := F L) ⟨?_, ?_, ?_⟩
  · intro t s h
    unfold padLevels
    by_cases ht : t ≤ 0
    · rw [ite_eq_left ht]; exact le_top
    rw [ite_eq_right ht, ite_eq_right (mt (h.trans ·) ht)]
    exact antitone_cut z h
  · intro t
    unfold ContinuousWithinAt padLevels
    split
    · rename_i ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact (ite_eq_left (hs.trans ht)).symm
    · rename_i ht
      refine (continuous_subtype_val.continuousAt.tendsto.comp (cut_left z t)).congr' ?_

      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (not_le.mp ht))] with s (hs : 0 < s)
      exact (ite_eq_right hs.not_ge).symm
  · change Integrable (fun t => _ * tailLen (padLevels z) t)
    rw [pad_tail]
    exact (isFil_cut _).tail

lemma cut_padPos (z : F (Set.Iic C)) (t : ℝ) :
    cut (padPos z) t = if t ≤ 0 then ⊤ else (cut z t).val := congrFun (cut_pad z) _

lemma len_padPos (z : F (Set.Iic C)) : len (padPos z) = len (z ⊔ 0) := by
  rw [len_eq_cut, cut_pad, len_eq_cut (z ⊔ 0), pad_tail]

lemma padPos_nonneg (z : F (Set.Iic C)) : 0 ≤ padPos z := by
  rw [← anchor_zero, anchor_le_iff, cut_padPos, ite_eq_left le_rfl]

lemma padPos_mono : Monotone (padPos (C := C)) := by
  intro y z h
  refine le_iff_cut.mpr fun t => ?_
  rw [cut_padPos, cut_padPos]
  split
  · exact le_rfl
  · exact cut_mono h t

lemma restr_padPos (z : F (Set.Iic C)) : restr C (padPos z) = z ⊔ 0 := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_padPos, cut_sup, cut_zero]
  split
  · rw [inf_top_eq, sup_top_eq]; rfl
  · rw [sup_bot_eq]
    exact inf_eq_right.mpr (cut z t).prop


lemma padPos_le_anchor {t : ℝ} (ht : 0 ≤ t) {z : F (Set.Iic C)} (hz : z ≤ anchor t) :
    padPos z ≤ anchor t := by
  refine le_anchor_iff.mpr fun s hs => ?_
  rw [cut_padPos, ite_eq_right (ht.trans_lt hs).not_ge, le_anchor_iff.mp hz s hs]
  rfl

lemma padPos_inf_anchor {t : ℝ} (ht : 0 ≤ t) (z : F (Set.Iic C)) :
    padPos (z ⊓ anchor t) = padPos z ⊓ anchor t := by
  refine cut_ext fun s => ?_
  rw [cut_padPos, cut_inf, cut_inf, cut_padPos, cut_anchor, cut_anchor]
  by_cases h : s ≤ t
  · rw [ite_eq_left h, ite_eq_left h, inf_top_eq, inf_top_eq]
  · rw [ite_eq_right (mt (·.trans ht) h), ite_eq_right h, ite_eq_right h, inf_bot_eq, inf_bot_eq]
    rfl

lemma padPos_dil_indic (t : ℝ) (x : Set.Iic C) :
    padPos (dil t (indic x)) = dil t (indic x.val) := by
  refine cut_ext fun s => ?_
  rw [cut_padPos, indic, indic, cut_dil_ind, cut_dil_ind]
  split_ifs <;> rfl

lemma restr_inf (u v : F L) : restr C (u ⊓ v) = restr C u ⊓ restr C v := by
  refine cut_ext fun t => Subtype.ext ?_
  rw [coe_cut_restr, cut_inf, cut_inf, Set.Iic.coe_inf, coe_cut_restr, coe_cut_restr]
  exact inf_inf_distrib_left ..

end Pad


/-- Axioms for a charge on cuts against reference flags. Only require
normalization on nonnegative references: allows either the usual signed
charge or one that first replaces the reference by its positive part.
The last inequality lets us build up saturation (charge equal to full
trace) in layers. -/
structure IsCh (q : L → F L → ℝ) : Prop where
  bot (z) : q ⊥ z = 0
  top {z} : 0 ≤ z → q ⊤ z = len z
  anchor_eq {t : ℝ} : 0 ≤ t → ∀ x, q x (anchor t) = t * len x
  inc {x y z w} : x ≤ y → z ≤ w → q y z - q x z ≤ q y w - q x w
  bid_le (x z) : bid x z ≤ q x z
  stack {t : ℝ} (ht : 0 ≤ t) {z w} : 0 ≤ z → z ≤ anchor t → 0 ≤ w →
    ∀ x, q x z + q x w ≤ q x (z ⊔ w) + len (w ⊓ anchor t)

namespace IsCh

section

variable {q : L → F L → ℝ} (h : IsCh q) {x y : L} {z w : F L}
include h

lemma zero (x) : q x 0 = 0 := by rw [← anchor_zero, h.anchor_eq le_rfl, zero_mul]

lemma mono (x) : Monotone (q x) := fun _ _ le => by
  simpa only [h.bot, sub_zero] using h.inc (bot_le (a := x)) le

lemma nonneg (x) (hz : 0 ≤ z) : 0 ≤ q x z := (h.zero x).ge.trans (h.mono x hz)


lemma mono_x (le : x ≤ y) (hz : 0 ≤ z) : q x z ≤ q y z := by
  simpa [h.zero] using h.inc le hz

lemma le_len (x) (hz : 0 ≤ z) : q x z ≤ len z :=
  (h.mono_x le_top hz).trans_eq (h.top hz)

lemma diff_gap (hz : 0 ≤ z) (hw : 0 ≤ w) (x) : q x z - q x w ≤ gap z w := by
  have hi := h.inc (le_top (a := x)) (inf_le_left (a := z) (b := w))
  rw [h.top (le_inf hz hw), h.top hz] at hi
  rw [gap_eq]
  cash [h.mono x (inf_le_right (a := z) (b := w))]

lemma diff_x {t : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hz' : z ≤ anchor t) (x y) :
    q x z - q y z ≤ t * gap x y := by
  have hi := h.inc (inf_le_left (a := x) (b := y)) hz'
  rw [h.anchor_eq ht, h.anchor_eq ht, ← mul_sub, ← gap_eq] at hi
  exact (sub_le_sub_left (h.mono_x inf_le_right hz) _).trans hi

lemma diff {t : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hw : 0 ≤ w) (x y) :
    q x z - q y w ≤ gap z (w ⊓ anchor t) + t * gap x y := by
  have hl := le_inf hw (anchor_nonneg ht)
  exact (sub_le_sub_left (h.mono y inf_le_left) _).trans
    (by simpa using add_le_add (h.diff_gap hz hl x) (h.diff_x ht hl inf_le_right x y))

end


lemma solar {Y : Type*} [WBT Y] {R : F L → Y} (h : OrderedSolar R) :
    IsCh (fun x z => charge R (indic x) (R z)) where
  bot z := by rw [indic, ind_bot, h.charge_zero_left]
  top _ := by rw [indic, ind_top, h.charge_anchor_left, h.len, one_mul]
  anchor_eq _ x := by rw [h.anchor, h.charge_anchor_right, indic, len_ind]
  inc hx hz := h.charge_mono_diff (ind_mono hx) (h.mono hz)
  bid_le _ _ := h.pair_le_charge ..
  stack {t} ht {z w} _ hzt hw x := by
    apply (h.charge_supermod ..).trans
    rw [add_comm]
    have hm := h.charge_mono_right (show 0 ≤ indic x from ind_nonneg _)
    refine add_le_add (hm (sup_le (h.mono le_sup_left) (h.mono le_sup_right))) ?_
    have he : R z ⊓ R w ≤ R (w ⊓ anchor t) := by
      rw [h.inf_anchor]
      exact le_inf inf_le_right (inf_le_left.trans ((h.mono hzt).trans_eq (h.anchor t)))
    have hp := h.mono (le_inf hw (anchor_nonneg ht))
    rw [h.zero] at hp
    refine (hm he).trans ((h.charge_mono_left hp (ind_le_one _)).trans_eq ?_)
    dsimp only
    rw [h.charge_anchor_left, h.len, one_mul]

end IsCh

lemma isCh_bid : IsCh (bid (L := L)) := by
  unfold bid
  have h : OrderedSolar (id : F L → F L) := ⟨⟨isSolar_id, fun _ _ => rfl⟩, monotone_id⟩
  simpa only [charge_id, id_eq] using IsCh.solar h

lemma bid_anchor (x : L) (t : ℝ) : bid x (anchor t) = t * len x := by
  rw [bid, pair_anchor, indic, len_ind]


namespace IsCh

lemma average {V : Type*} (μ : (V → ℝ) →ₗ[ℝ] ℝ) (hm : Monotone μ)
    (hc : ∀ t, μ (fun _ => t) = t)
    {q : V → L → F L → ℝ} (h : ∀ v, IsCh (q v)) :
    IsCh (fun x z => μ (fun v => q v x z)) where
  bot z := by simp_rw [fun v => (h v).bot z]; exact hc _
  top hz := by simp_rw [fun v => (h v).top hz]; exact hc _
  anchor_eq ht x := by simp_rw [fun v => (h v).anchor_eq ht x]; exact hc _
  inc hx hz := by rw [← map_sub, ← map_sub]; exact hm fun v => (h v).inc hx hz
  bid_le x z := by rw [← hc (bid ..)]; exact hm fun v => (h v).bid_le ..
  stack {t} ht {z w} hz hzt hw x := by
    rw [← hc (len _), ← map_add, ← map_add]
    exact hm fun v => (h v).stack ht hz hzt hw x


variable {q : L → F L → ℝ} (h : IsCh q)
include h

lemma scale {s : ℝ} (hs : 0 < s) : IsCh (fun x z => s * q x (dil s⁻¹ z)) := by
  have hi := (inv_pos.mpr hs).le
  have nn {z : F L} (hz : 0 ≤ z) : 0 ≤ dil s⁻¹ z := by simpa using dil_mono s⁻¹ hz
  refine ⟨fun z => by rw [h.bot, mul_zero], ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [h.top (nn hz), len_dil hi, mul_inv_cancel_left₀ hs.ne']
  · intro t ht x
    rw [dil_anchor hi, h.anchor_eq (mul_nonneg hi ht), ← mul_assoc,
      mul_inv_cancel_left₀ hs.ne']
  · intro x y z w hx hz
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.inc hx (dil_mono _ hz)) hs.le
  · intro x z
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.bid_le _ _) hs.le)
    rw [bid, bid, pair_dil_right hi, mul_inv_cancel_left₀ hs.ne']
  · intro t ht z w hz hzt hw x
    have a := dil_mono s⁻¹ hzt
    rw [dil_anchor hi] at a
    have b := h.stack (mul_nonneg hi ht) (nn hz) a (nn hw) x
    rw [← dil_sup, ← dil_anchor hi, ← dil_inf, len_dil hi] at b
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left b hs.le).trans_eq ?_
    rw [mul_add, mul_inv_cancel_left₀ hs.ne']


lemma restrict (C : L) : IsCh (fun (x : Set.Iic C) z => q x.val (padPos z)) := by
  have ge (x : Set.Iic C) z : bid x z ≤ q x.val (padPos z) := by
    apply le_trans _ (h.bid_le ..)
    rw [← bid_restr, restr_padPos]
    exact isCh_bid.mono x le_sup_left
  refine ⟨fun z => h.bot _, ?_, ?_, fun hx hz => h.inc hx (padPos_mono hz), ge, ?_⟩
  · intro z hz
    refine le_antisymm ((h.le_len _ (padPos_nonneg z)).trans_eq ?_) ((bid_top z).ge.trans (ge ⊤ z))
    rw [len_padPos, sup_eq_left.mpr hz]
  · intro t ht x
    refine le_antisymm ?_ ((bid_anchor x t).ge.trans (ge x _))
    refine (h.mono _ (padPos_le_anchor ht le_rfl)).trans_eq ?_
    rw [h.anchor_eq ht, len_Iic]
  · intro t ht z w _ hzt hw x
    apply (h.stack ht (padPos_nonneg z) (padPos_le_anchor ht hzt) (padPos_nonneg w) _).trans
    rw [← padPos_inf_anchor ht, len_padPos, sup_eq_left.mpr (le_inf hw (anchor_nonneg ht))]
    exact add_le_add_left (h.mono _ (sup_le (padPos_mono le_sup_left)
      (padPos_mono le_sup_right))) _


/-- Compare reference increments via their meet. -/
lemma inc_le {x y C : L} (hx : x ≤ y) (hy : y ≤ C) (z z') :
    q y z' - q x z' ≤ q y z - q x z + (q C z' - q C (z' ⊓ z)) := by
  have hz : z' ⊓ z ≤ z' := inf_le_left
  cash [h.inc hx (show z' ⊓ z ≤ z from inf_le_right), h.inc hy hz, h.mono x hz]

/-- One-sided control on increments on replacing a possibly wild signed
reference z by a padded nonnegative reference z' (e.g., positive clip of
the restriction). Use the previous lemma, then the generic pairing as a
lower bound for the charge at C against the meet. The loss depends only
on restrictions; it allows both tails to run away outside C, and even
the upper tail to run away on C. -/
lemma inc_pad {C : L} {x y : Set.Iic C} (hx : x ≤ y)
    (z) {z'} (hz : 0 ≤ z') :
    q y (padPos z') - q x (padPos z') ≤
      q y z - q x z + gap z' (restr C z) := by
  apply (h.inc_le hx y.prop z (padPos z')).trans
  refine add_le_add_right ?_ _
  have ht := (h.restrict C).top hz
  change q C _ = _ at ht
  rw [ht, gap_eq]
  apply sub_le_sub_left
  apply le_trans _ (h.bid_le (⊤ : Set.Iic C) _)
  rw [← bid_restr, restr_inf, restr_padPos, sup_eq_left.mpr hz, bid_top]

end IsCh


lemma bid_inc_restr {C : L} {x y : Set.Iic C} (hx : x ≤ y) (z : F L) (z') :
    bid y z' - bid x z' ≤ bid y.val z - bid x.val z + gap z' (restr C z) := by
  simpa only [bid_top, bid_restr, gap_eq] using
    isCh_bid.inc_le hx le_top (restr C z) z'

end OAI.NumberTheory.BSD.C04
