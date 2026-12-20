module

public import OAI.NumberTheory.BSD.C04.Ambient.LimCharge
import OAI.NumberTheory.HeckeWeil.AR.Calibrate
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.C02 MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

variable {L : Type*} [RankLat L]

lemma bid_join_diff (p : F L) (t : ℝ) (y : L) :
    bid (y ⊔ cut p t) p - bid (cut p t) p =
      bid y (p ⊓ anchor t) - t * len (y ⊓ cut p t) := by
  rw [← bid_anchor]
  have flip (x z) := (show bid (L := L) x z = pair z (ind x) from pair_comm ..).trans
    (integral_layer_pair _ _).symm
  simp only [flip, ← integral_sub (integrable_layer_pair ..)
    (integrable_layer_pair ..)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [layer, pair_ind, top_inf_eq, cut_inf, cut_anchor]
  have h := len_val y (cut p t)
  by_cases le : s ≤ t
  · have a := antitone_cut p le
    have b := len_val (cut p s ⊓ y) (cut p t)
    rw [inf_sup_assoc_of_le y a, inf_comm (cut p s) y, inf_assoc,
      inf_eq_right.mpr a, inf_comm y (cut p s)] at b
    rw [ite_eq_left le, inf_top_eq, top_inf_eq, inf_eq_right.mpr a]
    split <;> cash
  · have a := antitone_cut p (le_of_not_ge le)
    rw [ite_eq_right le, inf_bot_eq, bot_inf_eq, bot_inf_eq,
      inf_eq_left.mpr (a.trans le_sup_right), inf_eq_left.mpr a]
    split <;> cash

lemma price_join {G : F L → WithTop ℝ} (hG : BTCost G) (t : ℝ) (y : L) :
    G (indic (y ⊓ cut (hn G) t)) ≤ G (indic y) +
      ↑(bid y (hn G ⊓ anchor t) - t * len (y ⊓ cut (hn G) t) : ℝ) := by
  have h := hG.submod (ind y) (ind (cut (hn G) t))
  rw [← ind_inf, ← ind_sup, hG.cut_value] at h
  have e := WT.slide_le.mp ((add_le_add le_rfl (hG.support _)).trans h)
  rw [add_assoc, ← WithTop.coe_add, neg_neg, add_comm (-_), ← sub_eq_add_neg] at e
  rw [← bid_join_diff]
  exact e

/-- The two prices on a cut. -/
def pay (a : ℝ) (q : L → F L → ℝ) (f z : F L) (x : L) : ℝ :=
  bid x f + a * q x z

def net (t : ℝ) (r : F L) (Q : L → ℝ) (y x : L) : ℝ :=
  bid y r - t * len x - (Q y - Q x)

namespace CA

variable {K : NF} (A : CA K) (v : Sector)

/-- Variational certificate in new score units. -/
def Solved (s : ℝ) (f z p : F A.L) : Prop :=
  ∃ G : F A.L → WithTop ℝ, BTCost G ∧ hn G = p ∧
    ∀ x, G (indic x) = ↑s * A.ht x + ↑(-pay v.weight (A.unitCh v s) f z x : ℝ)

/-- Admissible optimizer in either scale. -/
lemma solved_opt {s : ℝ} (hs : 0 < s) (f z) :
    A.Solved v s (dil s f) (dil s z) (dil s (A.opt (v.group K) f z)) := by
  have h : BTCost (A.cost (v.group K) f z) := A.arith.aug_bt ..
  refine ⟨_, h.mul hs.le, h.hn_mul hs.le, fun x => ?_⟩
  rw [cost, aug, WT.mul_add, ← WithTop.coe_mul, mul_neg, pay, bid, pair_dil_right hs.le,
    unitCh, ← dil_mul (inv_pos.mpr hs).le hs.le, inv_mul_cancel₀ hs.ne', dil_one, avCh,
    mul_left_comm v.weight, mul_comm v.weight, v.avg_mul, ← mul_add]
  rfl

lemma len_sector_opt (h : v.F ≤ K) (f z) :
    len (A.opt (v.group K) f z) = len f + v.weight * len z := by
  rw [opt, cost, A.arith.hn_len]
  simp only [fun w => (A.solar w).len z, ← Finset.sum_mul, v.sum_wt_group h]

lemma cap_sector_opt (h : v.F ≤ K) {a b c d : ℝ} {f z}
    (hf : InCap a b f) (hz : InCap c d z) :
    InCap (a + v.weight * c) (b + v.weight * d) (A.opt (v.group K) f z) := by
  have e := A.arith.hn_inCap (v.group K) (l := fun _ => c) (u := fun _ => d)
    (fun w _ => (A.solar w).inCap hz) hf
  rw [← Finset.sum_mul, ← Finset.sum_mul, v.sum_wt_group h] at e
  exact e

variable {A v} {s : ℝ} {f z p : F A.L} {C : A.L}

lemma Solved.restrict (h : A.Solved v s f z p) (hs : 0 < s) (hv : v.F ≤ K)
    (f' : F (Set.Iic C)) {z' : F (Set.Iic C)} (nz : 0 ≤ z')
    (t : ℝ) (r : F (Set.Iic C)) (hr : restr C p ⊓ anchor t ≤ r)
    (y : Set.Iic C) :
    ∃ x : Set.Iic C, ↑s * A.ht x ≤ ↑s * A.ht y +
      ↑(net t r (pay v.weight (A.subCh v s C) f' z') y x +
        (gap f' (restr C f) + v.weight * gap z' (restr C z)) : ℝ) := by
  obtain ⟨G,hG,rfl,e⟩ := h
  let x : Set.Iic C := ⟨y.val ⊓ cut (hn G) t, inf_le_left.trans y.prop⟩
  have hx : x ≤ y := show x.val ≤ y.val from inf_le_left
  have b := price_join hG t y
  rw [show y.val ⊓ cut (hn G) t = x.val from rfl, e, e] at b
  rw [WT.slide_le, neg_neg, add_assoc, ← WithTop.coe_add, add_assoc, ← WithTop.coe_add] at b
  refine ⟨x, b.trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_))⟩
  rw [net, len_Iic]
  unfold pay subCh
  rw [← restr_anchor C t, ← restr_inf] at hr
  have e' := isCh_bid.mono y hr
  rw [bid_restr] at e'
  cash -zeta only [e', bid_inc_restr hx f f', mul_le_mul_of_nonneg_left
    ((A.isCh_unitCh v hv hs).inc_pad hx z nz) v.weight_pos.le]

end CA

section

variable {V : Type*}

structure Envelope (A : Ambient V) (a : ℝ) (q : A.L → F A.L → ℝ)
    (f z p : F A.L) : Prop where
  capped : Capped p
  offer (t : ℝ) (y) : ∃ x, A.ht x ≤ A.ht y + net t (p ⊓ anchor t) (pay a q f z) y x

def priced (A : Ambient V) (a : ℝ) (q : A.L → F A.L → ℝ)
    (f z : F A.L) (x : A.L) : WithTop ℝ :=
  A.ht x + ↑(-pay a q f z x : ℝ)

variable {A : Ambient V} {a : ℝ} {q : A.L → F A.L → ℝ} {f z p : F A.L}

lemma Envelope.lower (h : Envelope A a q f z p) (hq : IsCh q) (ha : 0 ≤ a)
    (hf : Capped f) (hz : Capped z) (y) :
    ↑(-bid y p : ℝ) ≤ priced A a q f z y := by
  obtain ⟨_,b,-,hf⟩ := hf
  obtain ⟨_,d,-,hz⟩ := hz
  let d' := max d 0
  obtain ⟨x,hx⟩ := h.offer (b + a * d') y
  have le : pay a q f z x ≤ (b + a * d') * len x := by
    rw [pay, add_mul, mul_assoc, ← bid_anchor, ← hq.anchor_eq (show 0 ≤ d' from le_max_right ..)]
    exact add_le_add (isCh_bid.mono x hf) (mul_le_mul_of_nonneg_left
      (hq.mono x (hz.trans (anchor_mono (le_max_left ..)))) ha)
  have e := WT.le_slide.mp ((A.ht_nonneg _).trans hx)
  rw [zero_add, net] at e
  rw [priced, WT.le_slide, ← WithTop.coe_add]
  refine le_trans (WithTop.coe_le_coe.mpr ?_) e
  cash only [le, isCh_bid.mono y (show p ⊓ anchor (b + a * d') ≤ p from inf_le_left)]

lemma Envelope.upper (h : Envelope A a q f z p) (hq : IsCh q) (nz : 0 ≤ z) :
    ∃ x, priced A a q f z x ≤ ↑(len (p ⊓ 0) - (len f + a * len z) : ℝ) := by
  obtain ⟨x,hx⟩ := h.offer 0 ⊤
  have e : pay a q f z ⊤ = len f + a * len z := by rw [pay, bid_top, hq.top nz]
  rw [A.ht_top, zero_add, net, bid_top, anchor_zero, zero_mul, sub_zero, e,
    sub_sub_eq_add_sub, add_sub_right_comm] at hx
  refine ⟨x, ?_⟩
  rw [priced, WT.slide_le, neg_neg, ← WithTop.coe_add]
  exact hx

end

namespace AmbientModel

variable {ι : Type} {u : Ultrafilter ι} {K : ι → NF}
variable {A : ∀ i, CA (K i)} {k s : ι → ℝ} {C : ∀ i, (A i).L}
variable (M : AmbientModel u A k s C) (v : Sector)

/-- Restricted flags with capped limit, lower tail controlled. -/
structure Recovers (f : ∀ i, F (A i).L) (g : F M.a.L) : Prop where
  lim : M.r.FLim (fun i => restr (C i) (f i)) g
  capped : Capped g
  tail : ∃ a : ℝ, Tendsto (fun i => k i * gap (anchor a) (restr (C i) (f i))) u (𝓝 0)

variable {M} {f z p : ∀ i, F (A i).L} {g w P : F M.a.L}
variable {f' z' : ∀ i, F (Set.Iic (C i))}

lemma Recovers.repGap (h : M.Recovers f g) (hg : M.r.FLim2 f' g) :
    Tendsto (fun i => k i * gap (f' i) (restr (C i) (f i))) u (𝓝 0) := by
  obtain ⟨a,ha⟩ := h.tail
  obtain ⟨_,b,-,hb⟩ := h.capped
  have ht := (hg.tendsto_gap (h.lim.clip2 a b)).add ha
  have le : g ≤ clip g a b := le_sup_of_le_left (le_inf le_rfl hb)
  rw [gap_of_le le, add_zero] at ht
  refine squeeze_zero (fun i => mul_nonneg (M.k_pos i).le (gap_nonneg ..)) (fun i => ?_) ht
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (M.k_pos i).le
  apply (gap_triangle ..).trans
  refine add_le_add le_rfl ?_
  rw [← gap_sup (anchor a)]
  exact gap_mono_left (sup_le (inf_le_left.trans le_sup_right) le_sup_left) _

lemma Recovers.ceil (h : M.Recovers p P) (t) :
    ∃ r, M.r.FLim2 r (P ⊓ anchor t) ∧ ∀ i, restr (C i) (p i) ⊓ anchor t ≤ r i := by
  obtain ⟨a,_,ha,-⟩ := h.capped
  have e := h.lim.clip2 (min a t) t
  have hl : anchor (min a t) ≤ P ⊓ anchor t :=
    le_inf ((anchor_mono (min_le_left ..)).trans ha) (anchor_mono (min_le_right ..))
  rw [show clip P _ _ = _ from sup_eq_left.mpr hl] at e
  exact ⟨_, e, fun _ => le_sup_left⟩

variable [UFree u]

lemma tendsto_pay (hf : M.r.FLim2 f' g) (hz : M.r.FLim2 z' w)
    (nz : ∀ i, 0 ≤ z' i) (x : ∀ i, Set.Iic (C i)) :
    Tendsto (fun i => k i * pay v.weight ((A i).subCh v (s i) (C i)) (f' i) (z' i) (x i))
      u (𝓝 (pay v.weight (M.ch v) g w (M.r.lim x))) :=
  ((hf.tendsto_bid x).add ((M.tendsto_ch v hz nz x).const_mul v.weight)).congr fun i => by
    rw [pay, mul_add, mul_left_comm v.weight]

theorem envelope (hf : M.Recovers f g) (hz : M.Recovers z w) (nw : 0 ≤ w)
    (hp : M.Recovers p P)
    (sol : ∀ i, (A i).Solved v (s i) (f i) (z i) (p i)) :
    Envelope M.a v.weight (M.ch v) g w P := by
  refine ⟨hp.capped, fun t Y => ?_⟩
  obtain ⟨y,rfl,hy⟩ := M.ht_opt Y
  obtain ⟨r,hr,ceil⟩ := hp.ceil t
  obtain ⟨F,hF⟩ := M.r.surj_FLim2 g
  obtain ⟨Z,hZ,nZ⟩ := M.r.surj_FLim2_nonneg nw
  choose! x hx using fun i (hi : v.F ≤ K i) =>
    (sol i).restrict (M.s_pos i) hi (F i) (nZ i) t (r i) (ceil i) (y i)
  have he := (hf.repGap hF).add ((hz.repGap hZ).const_mul v.weight)
  have hn := ((hr.tendsto_bid y).sub ((M.r.tendsto_len x).const_mul t)).sub
    ((tendsto_pay v hF hZ nZ y).sub (tendsto_pay v hF hZ nZ x))
  have hne := hn.add he
  rw [mul_zero, add_zero, add_zero] at hne
  refine ⟨M.r.lim x, M.ht_le_of (hy.add hne.wt) ?_⟩
  filter_upwards [M.exhausts v.F] with i hi
  have h := WT.mul_le (M.k_pos i).le (hx i hi)
  rw [WT.mul_add, ← mul_assoc, ← mul_assoc, ← WithTop.coe_mul, ← WithTop.coe_mul] at h
  apply h.trans_eq
  rw [net, mul_add (k i), mul_sub, mul_sub, mul_sub, mul_add (k i),
    mul_left_comm _ t, mul_left_comm _ v.weight]

end AmbientModel

end OAI.NumberTheory.BSD.C04
