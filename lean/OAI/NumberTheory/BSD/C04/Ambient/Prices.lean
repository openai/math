module

public import OAI.NumberTheory.BSD.C04.Ambient.Envelope
public import OAI.NumberTheory.BSD.C04.Ambient.Transfer
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

section Penalty

variable {L : Type*} [RankLat L]

lemma bid_dil (x : L) (z : F L) {t} (ht : 0 ≤ t) :
    bid x (dil t z) = t * bid x z := pair_dil_right ht ..

lemma bid_shift (x : L) (z : F L) (t) :
    bid x (shift z t) = bid x z + t * len x := by
  rw [bid, bid, pair_shift_right, indic, len_ind]

lemma bid_eq (x : L) (z) : bid x z = len (restr x z) :=
  (bid_restr (⊤ : Set.Iic x) z).symm.trans (bid_top _)

lemma bid_all {z : F L} (nz : 0 ≤ z) {x : L} (hx : scut z 0 ≤ x) :
    bid x z = len z := by
  have e : padPos (restr x z) = z := by
    apply cut_ext
    intro t
    rw [cut_padPos, coe_cut_restr]
    split
    · rename_i ht
      exact (anchor_le_iff.mp ((anchor_mono ht).trans (by simpa using nz))).symm
    · rename_i ht
      exact inf_eq_right.mpr ((cut_le_scut z (not_le.mp ht)).trans hx)
  have hr := monotone_restr x nz
  rw [restr_zero] at hr
  have a := len_padPos (restr x z)
  rw [e, sup_eq_left.mpr hr] at a
  exact (bid_eq x z).trans a.symm

lemma gap_zero_right (z : F L) : gap z 0 = len (z ⊔ 0) := by
  rw [gap_eq_sup, len_zero, sub_zero]

lemma bid_le (x : L) (z : F L) : bid x z ≤ gap z 0 := by
  rw [gap_zero_right]
  exact (isCh_bid.mono _ le_sup_left).trans (isCh_bid.le_len _ le_sup_right)

lemma bid_le_meet {p w : F L} {t} (np : 0 ≤ p) (hp : p ≤ anchor t)
    (nw : 0 ≤ w) {x : L} (hx : x ≤ cut w t) :
    bid x p ≤ len (p ⊓ w) := by
  have hr : restr x p ≤ restr x w := by
    apply (monotone_restr x hp).trans
    rw [restr_anchor, anchor_le_iff]
    refine Subtype.ext ?_
    rw [coe_cut_restr, inf_eq_left.mpr hx]
    rfl
  have a := isCh_bid.le_len x (le_inf np nw)
  rwa [bid_eq, restr_inf, inf_eq_left.mpr hr, ← bid_eq] at a

/-- A negative-slice estimate. Probe by flags large positive on the open
support of g and negative off it. For p bounded by ±b and probe w = Mg−b,
shift both up by b; use valuation and compare meet lengths. -/
lemma negative_slice {p g : F L} (hp : Capped p) (ng : 0 ≤ g) {r : ℝ}
    (h : ∀ m b, let w := shift (dil m g) (-b); r + gap w 0 ≤ len (p ⊔ w)) :
    r ≤ len p - bid (scut g 0) p := by
  obtain ⟨a,d,hpa,hpd⟩ := hp
  let b := max 1 (max (-a) d)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have hl : anchor (-b) ≤ p :=
    (anchor_mono (neg_le.mp ((le_max_left ..).trans (le_max_right ..)))).trans hpa
  have hu : p ≤ anchor b :=
    hpd.trans (anchor_mono ((le_max_right ..).trans (le_max_right ..)))
  have hc := (show InCap (-b) b p from ⟨hl,hu⟩).shift b
  rw [InCap, neg_add_cancel, anchor_zero] at hc
  suffices r ≤ len p - bid (scut g 0) (shift p b) + b * len (scut g 0) by
    rwa [bid_shift, ← sub_sub, sub_add_cancel] at this
  have ht : Tendsto (scut g) (𝓝[>] 0) (𝓝 (scut g 0)) :=
    (scut_right g 0).mono Set.Ioi_subset_Ici_self
  apply ge_of_tendsto ((tendsto_const_nhds.sub
    (((continuous_ind.tendsto _).comp ht).pair tendsto_const_nhds)).add_const _)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change r ≤ len p - bid (scut g t) (shift p b) + b * len (scut g 0)
  let m := (b + b) / t
  have hm : 0 < m := div_pos (add_pos hb hb) ht
  let f := dil m g
  let w := shift f (-b)
  have he : shift w b = f := by simp [w]
  have nf : 0 ≤ f := by simpa using dil_mono m ng
  have hcut : scut g t ≤ cut f (b + b) := by
    unfold f; rw [cut_dil hm, show (b+b)/m = t from div_div_cancel₀ (add_pos hb hb).ne']
    exact scut_le_cut ..
  have low := bid_le_meet hc.1 hc.2 nf hcut
  have hf : scut f 0 = scut g 0 := by simp [f, scut_dil hm]
  have up : len (f ⊓ anchor b) ≤ b * len (scut g 0) := by
    rw [← bid_all (le_inf nf (anchor_nonneg hb.le))
      ((scut_mono inf_le_left 0).trans_eq hf), ← bid_anchor]
    exact isCh_bid.mono _ inf_le_right
  rw [← he, ← shift_inf, len_shift] at low
  rw [← he, anchor, ← shift_inf, len_shift] at up
  have hx : r + gap w 0 ≤ len (p ⊔ w) := h m b
  rw [gap_eq] at hx
  cash -zeta only [hx, low, up, len_val p w]

lemma bid_deficit {g : F L} (ng : 0 ≤ g) {t : ℝ} (ht : 0 < t) (x) :
    t * gap (scut g t) x ≤ len g - bid x g := by
  have h := isCh_bid.inc (show x ≤ ⊤ from le_top)
    ((dil_ind_le ht ng).mpr (scut_le_cut ..))
  rw [bid_dil _ _ ht.le, bid_top, bid_dil _ _ ht.le, bid_top, bid, len_ind, indic,
    pair_ind, inf_comm, ← mul_sub, ← gap_eq] at h
  exact h

lemma exists_penalty {g : F L} (ng : 0 ≤ g) {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ m : ℝ, let f := shift (dil m g) (-K); ∀ x,
      K * dist x (scut g 0) - ε ≤ bid (scut g 0) f - bid x f := by
  have hg : Tendsto (scut g) (𝓝[>] 0) (𝓝 (scut g 0)) :=
    (scut_right g 0).mono Set.Ioi_subset_Ici_self
  have ht := ((tendsto_const_nhds (x := scut g 0)).gap hg).const_mul (2 * K)
  rw [gap_self, mul_zero] at ht
  obtain ⟨t,err,(ht : 0 < t)⟩ := ((ht.eventually (ge_mem_nhds he)).and self_mem_nhdsWithin).exists
  let m := 2 * K / t
  have hm : 0 < m := div_pos (mul_pos zero_lt_two hK) ht
  refine ⟨m, fun x => ?_⟩
  have bound := mul_le_mul_of_nonneg_left (bid_deficit ng ht x) hm.le
  rw [← mul_assoc, show m * t = 2 * K from div_mul_cancel₀ _ ht.ne'] at bound
  rw [bid_shift, bid_shift, bid_dil _ _ hm.le, bid_dil _ _ hm.le,
    bid_all ng le_rfl, dist_eq_d1, d1]
  change 2 * K * gap (scut g 0) (scut g t) ≤ ε at err
  cash -zeta only [bound, err, hK, gap_triangle (scut g 0) (scut g t) x,
    gap_sub_rev x (scut g 0)]

lemma lock {φ : L → WithTop ℝ} (hc : LowerSemicontinuous φ) {b : ℝ} (hb : ∀ x, ↑b ≤ φ x)
    {g : F L} (ng : 0 ≤ g) {r : ℝ} (hr : ↑r < φ (scut g 0)) :
    ∃ m t : ℝ, let f := shift (dil m g) t; ∀ x,
      ↑r ≤ φ x + ↑(bid (scut g 0) f - bid x f : ℝ) := by
  obtain ⟨a,ha,ha'⟩ := WT.between hr
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hc (scut g 0) _ ha')
  let K := max 1 ((a - b) / δ)
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  have hK' : a - b ≤ K * δ := (div_le_iff₀ hd).mp (le_max_right ..)
  obtain ⟨m,h⟩ := exists_penalty ng hK (sub_pos.mpr (WithTop.coe_lt_coe.mp ha))
  refine ⟨m, -K, fun x => ?_⟩
  rw [WT.le_slide, ← WithTop.coe_add]
  rcases lt_or_ge (dist x (scut g 0)) δ with hx | hx
  · apply le_trans _ (show ↑a ≤ φ x from (hδ hx).le)
    rw [WithTop.coe_le_coe]
    cash -zeta only [h x, hK, dist_nonneg (x := x) (y := scut g 0)]
  · apply le_trans _ (hb x)
    rw [WithTop.coe_le_coe]
    cash -zeta only [h x, hx, hK, hK']

end Penalty

variable {V : Type*}

def residual (A : Ambient V) (a : ℝ) (q : A.L → F A.L → ℝ) (z : F A.L) (x : A.L) :
    WithTop ℝ := A.ht x + ↑(-(a * q x z) : ℝ)

variable {A B : Ambient V} {a : ℝ} {q : A.L → F A.L → ℝ}

lemma price_add_bid (f z : F A.L) (x) :
    priced A a q f z x + ↑(bid x f) = residual A a q z x := by
  rw [priced, residual, pay, add_assoc, ← WithTop.coe_add, neg_add_rev, neg_add_cancel_right]

lemma bid_lock (hq : IsCh q) (ha : 0 ≤ a) {z g : F A.L} (nz : 0 ≤ z)
    (hz : Capped z) (ng : 0 ≤ g)
    {r : ℝ} (hr : ↑r < residual A a q z (scut g 0)) :
    ∃ m t, let f := shift (dil m g) t; ∀ x,
      ↑r ≤ priced A a q f z x + ↑(bid (scut g 0) f) := by
  have hc : Continuous (fun x => q x z) := by
    obtain ⟨_,b,-,hb⟩ := hz
    let d := max b 0
    have hd : 0 ≤ d := le_max_right ..
    have hz' := hb.trans (anchor_mono (show b ≤ d from le_max_left ..))
    have e (x y) : q x z - q y z ≤ d * dist x y :=
      (hq.diff_x hd nz hz' x y).trans (mul_le_mul_of_nonneg_left
        ((gap_le_d1 ..).trans_eq (dist_eq_d1 ..).symm) hd)
    refine (LipschitzWith.of_dist_le_mul (K := ⟨d,hd⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨e x y, by rw [dist_comm]; exact e y x⟩
  have hl : LowerSemicontinuous (residual A a q z) :=
    A.ht_lsc.add ((WithTop.continuous_coe.comp (hc.const_mul a).neg).lowerSemicontinuous)
  have hb (x) : ↑(-(a * len z) : ℝ) ≤ residual A a q z x :=
    (WithTop.coe_le_coe.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (hq.le_len x nz) ha))).trans
        (le_add_of_nonneg_left (A.ht_nonneg _))
  obtain ⟨m,t,h⟩ := lock hl hb ng hr
  refine ⟨m,t,fun x => (h x).trans_eq ?_⟩
  rw [← price_add_bid (shift (dil m g) t), add_assoc, ← WithTop.coe_add,
    add_sub_cancel]

variable {q' : B.L → F B.L → ℝ}
variable {S : SpecSet A.L}

/-- The hypotheses needed to recover prices. -/
structure PriceComparison (A B : Ambient V)
    {S : SpecSet A.L} (m : FlagMatch A.L B.L S) (a : ℝ)
    (q : A.L → F A.L → ℝ) (q' : B.L → F B.L → ℝ) : Prop where
  pos : 0 < a
  left : IsCh q
  right : IsCh q'
  envelopes {f f' z z'} : m.Rel f f' → m.Rel z z' → 0 ≤ z →
    ∃ p p',
      Envelope A a q f z p ∧ Envelope B a q' f' z' p' ∧
      len p = len f + a * len z ∧
      gap p' 0 ≤ len (0 ⊔ p) ∧
      ∀ {w}, S.flag w → len (p' ⊓ 0) + gap w 0 ≤ len (p ⊔ w)

namespace PriceComparison

variable {m : FlagMatch A.L B.L S} (H : PriceComparison A B m a q q')
variable {f z : F A.L} {f' z' : F B.L} {x : A.L} {x' : B.L}
include H

/-- For fixed matched prices, the priced cost at either specified cut
is also achievable (or beatable) on the other side, possibly elsewhere. -/
lemma cross (hf : m.Rel f f') (hz : m.Rel z z') (nz : 0 ≤ z)
    (hx : m.Cut x x') :
    (∃ y, priced A a q f z y ≤ priced B a q' f' z' x') ∧
    (∃ y', priced B a q' f' z' y' ≤ priced A a q f z x) := by
  obtain ⟨p,p',ea,eb,e,hgap,two⟩ := H.envelopes hf hz nz
  constructor
  · obtain ⟨y,lo⟩ := ea.upper H.left nz
    refine ⟨y, lo.trans (le_trans (WithTop.coe_le_coe.mpr ?_)
      (eb.lower H.right H.pos.le hf.capped hz.capped x'))⟩
    rw [sup_comm] at hgap
    cash only [len_val p 0, len_zero (X := F A.L), hgap, bid_le x' p', e]
  · obtain ⟨y,lo⟩ := eb.upper H.right (hz.nonneg_iff.mpr nz)
    refine ⟨y, lo.trans (le_trans (WithTop.coe_le_coe.mpr ?_)
      (ea.lower H.left H.pos.le (S.capped hf.spec) (S.capped hz.spec) x))⟩
    rw [hf.len_eq, hz.len_eq, ← e]
    obtain ⟨g,hg,ng,rfl⟩ := S.cut_support hx.spec
    have h := negative_slice ea.capped ng
      (fun k b => two (S.flag_shift (S.flag_dil hg k) (-b)))
    cash only [h]

lemma residual_eq (hx : m.Cut x x') (hz : m.Rel z z') (nz : 0 ≤ z) :
    residual B a q' z' x' = residual A a q z x := by
  obtain ⟨g,g',hg,ng,hx₁,hx₂⟩ := hx.support
  have eq {f f'} (hf : m.Rel f f') : bid x' f' = bid x f :=
    hx.indic.pair_eq hf.scutRel
  apply le_antisymm <;> refine WT.lower fun r hr => ?_
  · subst x'
    obtain ⟨k,t,lo⟩ := bid_lock H.right H.pos.le (hz.nonneg_iff.mpr nz) hz.capped
      (hg.nonneg_iff.mpr ng) hr
    have he := (hg.dil k).shift t
    obtain ⟨y,hy⟩ := (H.cross he hz nz hx).2
    exact (lo y).trans ((add_le_add hy (WithTop.coe_le_coe.mpr (eq he).le)).trans_eq
      (price_add_bid ..))
  · subst x
    obtain ⟨k,t,lo⟩ := bid_lock H.left H.pos.le nz (S.capped hz.spec) ng hr
    have he := (hg.dil k).shift t
    obtain ⟨y,hy⟩ := (H.cross he hz nz hx).1
    exact (lo y).trans ((add_le_add hy (WithTop.coe_le_coe.mpr (eq he).ge)).trans_eq
      (price_add_bid ..))

lemma ht_eq (hx : m.Cut x x') : B.ht x' = A.ht x := by
  simpa [residual, H.left.zero, H.right.zero] using H.residual_eq hx m.rel_zero le_rfl

lemma ch_eq (hx : m.Cut x x') (fin : A.ht x ≠ ⊤) (hz : m.Rel z z') (nz : 0 ≤ z) :
    q' x' z' = q x z := by
  have e := H.residual_eq hx hz nz
  rw [residual, H.ht_eq hx, residual] at e
  exact mul_left_cancel₀ H.pos.ne' (neg_injective (WithTop.coe_eq_coe.mp
    (WithTop.add_left_cancel fin e)))

end PriceComparison

end OAI.NumberTheory.BSD.C04
