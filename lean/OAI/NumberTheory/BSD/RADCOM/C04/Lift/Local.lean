module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.PairingAPI
import OAI.NumberTheory.HeckeWeil.AR.Ind

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

universe u

/-- Nonnegative capped flags. -/
structure Day {X : Type*} [Flags X] (f : X) : Prop where
  nn : 0 ≤ f
  capped : Capped f

namespace Day
variable {X : Type*} [Flags X] {f g : X} {t : ℝ}

theorem anchor (ht : 0 ≤ t) : Day (anchor t : X) := ⟨anchor_nonneg ht, capped_anchor t⟩

theorem zero : Day (0 : X) := ⟨le_rfl, capped_zero⟩

theorem sup (hf : Day f) (hg : Day g) : Day (f ⊔ g) :=
  ⟨hf.nn.trans le_sup_left, hf.capped.sup hg.capped⟩

theorem inf (hf : Day f) (hg : Day g) : Day (f ⊓ g) :=
  ⟨le_inf hf.nn hg.nn, hf.capped.inf hg.capped⟩

theorem dil (hf : Day f) (t : ℝ) : Day (dil t f) :=
  ⟨by simpa only [dil_zero] using dil_mono t hf.nn, hf.capped.dil t⟩

end Day

variable {L : Type u} [RankLat L] [FlagTheory.{u}]
variable {f g : F L} {x y : L} {s t : ℝ}

theorem day (h : InCap 0 t f) : Day f := ⟨by simpa only [anchor_zero] using h.1, h.capped⟩

theorem Day.bound (hf : Day f) : ∃ b > (0 : ℝ), f ≤ OAI.NumberTheory.HeckeWeil.AR.anchor b := by
  obtain ⟨a,b,h⟩ := hf.capped.cap
  exact ⟨max b 1, lt_max_of_lt_right zero_lt_one, h.2.trans (anchor_mono (le_max_left ..))⟩

/-- Score t on cut x for t nonnegative. -/
def spike (t : ℝ) (x : L) : F L := dil t (indic x)

theorem day_spike (t : ℝ) (x : L) : Day (spike t x) :=
  (day (inCap_ind x)).dil t

theorem spike_mono (t : ℝ) : Monotone (spike t : L → F L) :=
  fun _ _ h => dil_mono _ (ind_mono h)

theorem spike_top (ht : 0 ≤ t) : spike t (⊤ : L) = anchor t := by
  unfold spike indic
  rw [ind_top, dil_anchor ht, mul_one]

theorem spike_le (ht : 0 ≤ t) (x : L) : spike t x ≤ anchor t :=
  (spike_mono t le_top).trans_eq (spike_top ht)

theorem len_spike (ht : 0 ≤ t) (x : L) : len (spike t x) = t * len x := by
  unfold spike indic
  rw [len_dil ht, len_ind]

theorem spike_inf (hs : 0 ≤ s) (hst : s ≤ t) (x : L) :
    spike t x ⊓ anchor s = spike s x := dil_ind_inf (X := F L) x hs hst

theorem spike_strict_le (ht : 0 < t) (hf : 0 ≤ f) : spike t (strictCut f t : L) ≤ f :=
  (dil_ind_le ht hf).mpr (strictCut_le_cut ..)

theorem le_spike (hf : f ≤ anchor t) (h : strictCut f 0 ≤ x) : f ≤ spike t x := by
  refine le_iff_cut.mpr fun u => ?_
  rw [spike, indic, cut_dil_ind]
  split
  · exact le_top
  next hu =>
    split
    · exact (cut_le_strictCut f (lt_of_not_ge hu)).trans h
    next hut => exact (le_anchor_iff.mp hf u (lt_of_not_ge hut)).le

/-- Minimal axioms for a sector charge. -/
structure IsCharge (J : L → F L → ℝ) : Prop where
  bot {f : F L} : Day f → J ⊥ f = 0
  top {f : F L} : Day f → J ⊤ f = len f
  scalar {t : ℝ} (x : L) : 0 ≤ t → J x (anchor t) = t * len x
  incr {x y : L} {f g : F L} : x ≤ y → Day f → Day g → f ≤ g →
    J y f - J x f ≤ J y g - J x g
  diag {t : ℝ} (x : L) : 0 < t → J x (spike t x) = t * len x
  cap {f g : F L} (x : L) {s : ℝ} : 0 ≤ s → Day f → Day g → f ≤ g →
    J x f - J x (f ⊓ anchor s) ≤ J x g - J x (g ⊓ anchor s)

namespace IsCharge
variable {J : L → F L → ℝ} (c : IsCharge J)
include c

theorem zero (x : L) : J x 0 = 0 := by rw [← anchor_zero, c.scalar x le_rfl, zero_mul]

theorem mono (h : x ≤ y) (hf : Day f) : J x f ≤ J y f := by
  simpa [c.zero] using c.incr h .zero hf hf.nn

theorem mono_flag (x : L) (hf : Day f) (hg : Day g) (h : f ≤ g) : J x f ≤ J x g := by
  simpa only [c.bot hf, c.bot hg, sub_zero] using c.incr (show ⊥ ≤ x from bot_le) hf hg h

theorem nonneg (x : L) (hf : Day f) : 0 ≤ J x f :=
  (c.bot hf).ge.trans (c.mono bot_le hf)

theorem le_len (x : L) (hf : Day f) : J x f ≤ len f :=
  (c.mono le_top hf).trans_eq (c.top hf)

theorem bound (x : L) (hf : Day f) (ht : 0 ≤ t) (h : f ≤ anchor t) :
    J x f ≤ t * len x :=
  (c.mono_flag x hf (.anchor ht) h).trans_eq (c.scalar x ht)

theorem sub_bound (x y : L) (hf : Day f) (ht : 0 ≤ t) (h : f ≤ anchor t) :
    J x f - J y f ≤ t * gap x y := by
  rw [gap_eq_sup, mul_sub, ← c.scalar _ ht, ← c.scalar _ ht]
  exact (sub_le_sub_right (c.mono le_sup_left hf) _).trans
    (c.incr le_sup_right hf (.anchor ht) h)

theorem continuous (hf : Day f) : Continuous (J · f) := by
  obtain ⟨b,hb,h⟩ := hf.bound
  refine LipschitzWith.continuous (K := ⟨b, hb.le⟩) (LipschitzWith.of_dist_le_mul ?_)
  have H (x y : L) : J x f - J y f ≤ b * dist x y :=
    (c.sub_bound x y hf hb.le h).trans (mul_le_mul_of_nonneg_left
      (by rw [dist_eq_d1]; exact gap_le_d1 x y) hb.le)
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨H x y, by rw [dist_comm]; exact H y x⟩

theorem deficit (x : L) (hf : Day f) (hg : Day g) (h : f ≤ g) :
    len f - J x f ≤ len g - J x g := by
  rw [← c.top hf, ← c.top hg]
  exact c.incr le_top hf hg h

theorem flag_bound (x : L) (hf : Day f) (hg : Day g) :
    J x f - J x g ≤ gap f g := by
  rw [gap_eq_sup]
  linarith only [c.mono_flag x hf (hf.sup hg) le_sup_left, c.deficit x hg (hf.sup hg) le_sup_right]

theorem full_of_le (hf : Day f) (hg : Day g) (h : f ≤ g) (k : J x g = len g) :
    J x f = len f := by linarith only [k, c.le_len x hf, c.deficit x hf hg h]

theorem full_support (hf : Day f) (h : strictCut f 0 ≤ x) : J x f = len f := by
  obtain ⟨b,hb,hf'⟩ := hf.bound
  exact c.full_of_le hf (day_spike ..) (le_spike hf' h)
    ((c.diag x hb).trans (len_spike hb.le x).symm)

theorem comparable (h : x ≤ y) (ht : 0 < t) :
    J x (spike t y) = t * len x :=
  le_antisymm (c.bound x (day_spike ..) ht.le (spike_le ht.le y))
    ((c.diag x ht).ge.trans (c.mono_flag x (day_spike ..) (day_spike ..) (spike_mono t h)))

theorem continuous_spike (x : L) (t : ℝ) : Continuous (fun y => J x (spike t y)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have h : Continuous (spike t : L → F L) :=
    continuous_const.dil (continuous_ind (X := F L))
  have h' := h.tendsto y
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [(tendsto_const_nhds (x := spike t y) |>.gap h').eventually
      (gt_mem_nhds (a := J x (spike t y) - b) (by rw [gap_self]; exact sub_pos.mpr hb))] with z hz
    exact (sub_lt_sub_iff_left _).mp ((c.flag_bound x (day_spike ..) (day_spike ..)).trans_lt hz)
  · filter_upwards [(h'.gap (tendsto_const_nhds (x := spike t y))).eventually
      (gt_mem_nhds (a := b - J x (spike t y)) (by rw [gap_self]; exact sub_pos.mpr hb))] with z hz
    exact (sub_lt_sub_iff_right _).mp ((c.flag_bound x (day_spike ..) (day_spike ..)).trans_lt hz)

omit c in
private theorem cap_len (f : F L) (h : s ≤ t) :
    len (f ⊓ anchor t) - len (f ⊓ anchor s) ≤ (t-s) * len (strictCut f s) := by
  have hs : shift ((f ⊓ anchor t) ⊔ anchor s) (-s) ≤ spike (t-s) (strictCut f s : L) := by
    refine le_spike ?_ ?_
    · rw [shift_le_iff, shift_anchor]
      ring_nf
      exact sup_le inf_le_right (anchor_mono h)
    · rw [strictCut_shift, zero_sub, neg_neg, strictCut_sup, strictCut_inf,
        strictCut_anchor s, ite_eq_right (lt_irrefl s), sup_bot_eq]
      exact inf_le_left
  have g := len_mono hs
  rw [len_shift, len_spike (sub_nonneg.mpr h)] at g
  have E : gap (f ⊓ anchor t) (anchor s) = len (f ⊓ anchor t) - len (f ⊓ anchor s) := by
    rw [gap_eq, inf_assoc, inf_eq_right.mpr (anchor_mono h)]
  rw [← E, gap_eq_sup, len_anchor]
  linarith only [g]

private theorem cap_charge (hf : Day f) (hs : 0 ≤ s) (hst : s < t)
    (ht : J x (spike t (strictCut f t)) = len (spike t (strictCut f t : L))) :
    (t-s) * len (strictCut f t) ≤ J x (f ⊓ anchor t) - J x (f ⊓ anchor s) := by
  have h := hs.trans_lt hst
  have H := c.cap x hs (day_spike ..) (hf.inf (.anchor h.le))
    (le_inf (spike_strict_le h hf.nn) (spike_le h.le _))
  rw [inf_assoc, inf_eq_right.mpr (anchor_mono hst.le),
    spike_inf hs hst.le, ht, len_spike h.le] at H
  refine le_trans ?_ H
  rw [sub_mul, ← len_spike hs]
  exact sub_le_sub_left (c.le_len _ (day_spike ..)) _

omit c [FlagTheory.{u}] in
private theorem mesh (D R : ℝ → ℝ) (h0 : D 0 = 0)
    (step : ∀ s t, 0 ≤ s → s < t → D t ≤ D s + (t-s) * (R s - R t))
    (ht : 0 < t) : D t ≤ 0 := by
  have it (r : ℝ) (hr : 0 < r) (n : ℕ) : D (n*r) ≤ r * (R 0 - R (n*r)) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (step (n*r) _ (by positivity) (lt_add_of_pos_right _ hr)).trans
        ((add_le_add_left ih _).trans ?_)
      rw [add_sub_cancel_left, ← mul_add, sub_add_sub_cancel]
  have H := (tendsto_const_div_atTop_nhds_zero_nat t).mul_const (R 0 - R t)
  rw [zero_mul] at H
  refine ge_of_tendsto H ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [mul_div_cancel₀ t (by positivity : (n : ℝ) ≠ 0)]
    using it (t/n) (by positivity) n

/-- Test for saturation via reduced inclusions. -/
theorem full_iff (x : L) (hf : Day f) :
    J x f = len f ↔ ∀ t > 0, J x (spike t (strictCut f t)) = len (spike t (strictCut f t : L)) := by
  refine ⟨fun h t ht => c.full_of_le (day_spike ..) hf (spike_strict_le ht hf.nn) h, fun h => ?_⟩
  obtain ⟨b, hb, hf'⟩ := hf.bound
  refine le_antisymm (c.le_len x hf) (sub_nonpos.mp ?_)
  rw [← inf_eq_left.mpr hf']
  refine mesh (fun t => len (f ⊓ anchor t) - J x (f ⊓ anchor t))
    (fun t => len (strictCut f t)) ?_ ?_ hb
  · rw [anchor_zero, inf_eq_right.mpr hf.nn, c.zero, len_zero, sub_zero]
  · intro s t hs hst
    linarith only [cap_len f hst.le, c.cap_charge hf hs hst (h t (hs.trans_lt hst))]

end IsCharge

/-- Strict levels zoom to support. -/
theorem zoom (f : F L) (ht : 0 < t) :
    Tendsto (fun r : ℝ => (strictCut (dil r f) t : L)) atTop (𝓝 (strictCut f 0)) := by
  have h : Tendsto (fun r : ℝ => t / r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop _).mono fun r hr => div_pos ht hr⟩
  exact ((tendsto_strictCut_right f 0).comp h).congr'
    ((eventually_gt_atTop _).mono fun r hr => (strictCut_dil hr f t).symm)

namespace IsCharge
variable {J : L → F L → ℝ} (c : IsCharge J)
variable {δ : ℝ → L → L → ℝ} (read : ∀ t > 0, ∀ x y, δ t x y = J x (spike t y))
include c read

theorem transverse {b v u : L} (hu : b ≤ u) (hv : b ≤ v)
    (hf : Day f) (hs : strictCut f 0 = u) :
    (∀ t > 0, δ t v u = t * len b) ↔
      (∀ r > 0, J v (dil r f) = J b (dil r f)) := by
  have down {z w : F L} (hz : Day z) (hw : Day w) (h : z ≤ w)
      (k : J v w = J b w) : J v z = J b z := by
    linarith only [k, c.mono hv hz, c.incr hv hz hw h]
  constructor
  · intro h r hr
    obtain ⟨t, ht, he⟩ := (hf.dil r).bound
    refine down (hf.dil r) (day_spike t u) (le_spike he ?_) ?_
    · rw [strictCut_dil hr, zero_div, hs]
    · rw [← read t ht v, h t ht, c.comparable hu ht]
  · intro h t ht
    rw [read t ht, ← c.comparable hu ht, ← hs]
    exact tendsto_nhds_unique_of_eventuallyEq
      (((c.continuous_spike v t).tendsto _).comp (zoom f ht))
      (((c.continuous_spike b t).tendsto _).comp (zoom f ht))
      ((eventually_gt_atTop _).mono fun r hr =>
        down (day_spike ..) (hf.dil r) (spike_strict_le ht (hf.dil r).nn) (h r hr))

theorem include_levels (v : L) {b : L} (hf : Capped f)
    (hg : Day g) (hs : strictCut g 0 = b) :
    (∀ t > 0, δ t v (b ⊔ strictCut f t) = t * len (b ⊔ strictCut f t)) ↔
      (∀ r > 0, J v (dil r g ⊔ f) = len (dil r g ⊔ f)) := by
  have d (r : ℝ) : Day (dil r g ⊔ f) :=
    ⟨(hg.dil r).nn.trans le_sup_left, (hg.dil r).capped.sup hf⟩
  constructor
  · intro h r hr
    refine (c.full_iff v (d r)).mpr fun t ht => ?_
    refine c.full_of_le (day_spike ..) (day_spike t (b ⊔ strictCut f t))
      (spike_mono _ ?_) ?_
    · rw [strictCut_sup, strictCut_dil hr, ← hs]
      exact sup_le_sup (antitone_strictCut g (div_pos ht hr).le) le_rfl
    · rw [← read t ht, h t ht, len_spike ht.le]
  · intro h t ht
    rw [read t ht, ← hs]
    have z := (zoom g ht).sup_nhds (tendsto_const_nhds (x := (strictCut f t : L)))
    refine tendsto_nhds_unique_of_eventuallyEq (((c.continuous_spike v t).tendsto _).comp z)
      (z.len.const_mul _) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have e := (c.full_iff v (d r)).mp (h r hr) t ht
    rw [len_spike ht.le, strictCut_sup] at e
    exact e

end IsCharge

namespace Pairing
variable {M : Type u} [RankLat M] {p : Pairing L M}

theorem Cuts.day {x' : M} (h : p.Cuts x x') :
    ∃ f f', p.Rel f f' ∧ Day f ∧ Day f' ∧ strictCut f 0 = x ∧ strictCut f' 0 = x' := by
  obtain ⟨f, f', hf, a, a', s, s'⟩ := h.exists_nonneg
  exact ⟨_, _, hf, ⟨a, (p.bounded hf).1⟩, ⟨a', (p.bounded hf).2⟩, s, s'⟩

open scoped ENNReal

theorem local_of_charge {J : L → F L → ℝ} {J' : M → F M → ℝ}
    (c : IsCharge J) (c' : IsCharge J')
    {δ : ℝ → L → L → ℝ} (read : ∀ t > 0, ∀ x y, δ t x y = J x (spike t y))
    {δ' : ℝ → M → M → ℝ} (read' : ∀ t > 0, ∀ x y, δ' t x y = J' x (spike t y))
    {h : L → ℝ≥0∞}
    (agree : ∀ ⦃x x'⦄, p.Cuts x x' → h x ≠ ⊤ →
      ∀ ⦃f f'⦄, p.Rel f f' → 0 ≤ f → J x f = J' x' f') :
    p.TransfersLocal h δ δ' where
  transverse hb hu hv bu bv fb fv := by
    obtain ⟨f, f', hf, a, a', s, s'⟩ := hu.day
    rw [c.transverse read bu bv a s, c'.transverse read'
      ((hb.le_iff hu).mp bu) ((hb.le_iff hv).mp bv) a' s']
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    rw [agree hv fv (p.rel_dil hf hr) (a.dil _).nn, agree hb fb (p.rel_dil hf hr) (a.dil _).nn]
  include_levels hb hv hf _ fv := by
    obtain ⟨g, g', hg, a, a', s, s'⟩ := hb.day
    rw [c.include_levels read _ (p.bounded hf).1 a s,
      c'.include_levels read' _ (p.bounded hf).2 a' s']
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    have H := p.rel_sup (p.rel_dil hg hr) hf
    rw [agree hv fv H ((a.dil _).nn.trans le_sup_left), H.len_eq]

end Pairing
end OAI.NumberTheory.BSD.RADCOM.C04.Lift
