module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Clock
import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Compact
import OAI.MathematicalPhysics.NewtonianGravity.RecedesOps
import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Clock
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# From link construction to the palette theorem

Paper I §§ZD, M; Paper IV applications. We use the tests with
each end set to through or immediate stop. Sweep the center link
to obtain trajectories realizing our end plans. Hold on both sides
on long preludes growing with the central scale.

* For uniform compact volume conclusions with normal past, get
  uniform sweep estimates with an anchor for the future clock;
  apply the observations/readout argument.
* For infinite volume with windows, a *fixed* shift and dilation
  will work on a definite fraction of a short sweep. For this we ask
  to start on a positive-flux set with initial χ near our fixed
  target. The prelude gives common lifetime estimates even across
  echo tapes. Use arbitrarily large central scales at the one
  joint (adjusted for the dilation).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Volume

/-!
## Lifetime windows

Paper I §ZD. At each end with finite lifetime we want positive measure
landing in a given window. We follow the same ingredients as in the
manuscript (tune the total lifetime, then use shifts). Here we use
density points. Select both the similarity and a time shift *once*,
to match nominal lifetimes to the targets. Then a whole interval
of sweeps from the center gets to shift timing slightly more in one
direction. As long as the considered interval is short enough, and
the nominal errors within its length, at least half its length works.

For an infinite end the window test is unnecessary. We'll still use
the two-window lemma with a fictitious time.

This file also contains the clock transports and volume lemmas needed here.
-/

section Windows
open Set Filter MeasureTheory Rates
open scoped ENNReal Topology

lemma density_point (W : Set ℝ) (hw : Window W) :
    ∃ x, 0 < x ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume (Wᶜ ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (r / 8) := by
  have h := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hw.2.1.compl
  have := ae_restrict_neBot.mpr hw.2.2.ne'
  obtain ⟨x, hx, ht⟩ := ((ae_restrict_mem hw.2.1).and (ae_restrict_of_ae h)).exists
  rw [indicator_of_notMem (show x ∉ Wᶜ from fun hx' => hx' hx)] at ht
  refine ⟨x, hw.1 hx, ?_⟩
  have hpos : 0 < ENNReal.ofReal (1 / 16) := by positivity
  filter_upwards [self_mem_nhdsWithin, ht.eventually (ge_mem_nhds hpos)] with r hr h
  change 0 < r at hr
  rw [Real.volume_closedBall, ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [show 1 / 16 * (2 * r) = r / 8 by ring] at h
  exact h

lemma vol_pull (s : Side) {b : ℝ} (hb : 0 < b) (c h : ℝ) (S : Set ℝ) :
    volume {t | b * (c - s.time (h + t)) ∈ S} = ENNReal.ofReal b⁻¹ * volume S := by
  let u := -s.time b
  have habs : |u| = b := by
    rw [show u = -s.time b from rfl, abs_neg]
    cases s
    · exact abs_of_pos hb
    · exact (abs_neg b).trans (abs_of_pos hb)
  have hu : u ≠ 0 := abs_pos.mp (habs.symm ▸ hb)
  have e : {t | b * (c - s.time (h + t)) ∈ S} =
      (fun t => u * t) ⁻¹' ((fun t => b * (c - s.time h) + t) ⁻¹' S) := by
    ext t
    change _ ↔ b * (c - s.time h) + u * t ∈ S
    rw [show b * (c - s.time h) + u * t = b * (c - s.time (h + t)) by
      unfold u; cases s <;> simp only [Side.time] <;> ring]
    rfl
  rw [e, Real.volume_preimage_mul_left hu, measure_preimage_add, abs_inv, habs]

lemma window_loss (s : Side) (W : Set ℝ) {b : ℝ} (hb : 0 < b) (h c : ℝ)
    {L : ℝ} (hden : volume (Wᶜ ∩ Metric.closedBall (b * (c - s.time h)) (b * (2 * L))) ≤
      ENNReal.ofReal (b * (2 * L) / 8)) {d : ℝ} (hd : |d - c| ≤ L) :
    volume {t ∈ Icc 0 L | b * (d - s.time (h + t)) ∉ W} ≤ ENNReal.ofReal (L / 4) := by
  rw [show L / 4 = b⁻¹ * (b * (2 * L) / 8) by field_simp; ring,
    ENNReal.ofReal_mul (inv_pos.mpr hb).le]
  refine le_trans ?_ (mul_le_mul_right hden _)
  rw [← vol_pull s hb d h]
  refine measure_mono ?_
  rintro t ⟨ht, hb'⟩
  refine ⟨hb', ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, ← mul_sub, s.time_add, abs_mul, abs_of_pos hb,
    show d - (s.time h + s.time t) - (c - s.time h) = (d - c) - s.time t by abel]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have ht' : |s.time t| ≤ L := by
    cases s
    · exact (abs_of_nonneg ht.1).trans_le ht.2
    · exact ((abs_neg t).trans (abs_of_nonneg ht.1)).trans_le ht.2
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add hd ht')

/-- Choose dilation and time shift to match a pair of positive times. -/
lemma fit_pair (c x : Side → ℝ) (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) :
    ∃ a h, 0 < a ∧ ∀ s, a ^ 3 * (c s - s.time h) = x s := by
  let p := Side.past
  let f := Side.future
  let b := (x p + x f) / (c p + c f)
  have hp := add_pos (hc p) (hc f)
  have hb : 0 < b := div_pos (add_pos (hx _) (hx _)) hp
  have sum : b * (c p + c f) = x p + x f := div_mul_cancel₀ _ hp.ne'
  let h := c f - x f / b
  have hf : b * (c f - h) = x f := by
    rw [show _ - h = _ from sub_sub_cancel .., mul_div_cancel₀ _ hb.ne']
  refine ⟨b ^ ((↑(3 : ℕ) : ℝ)⁻¹), h, Real.rpow_pos_of_pos hb _, ?_⟩
  intro s
  rw [Real.rpow_inv_natCast_pow hb.le (by decide)]
  cases s
  · exact hf
  · change b * (c p - -h) = x p
    linear_combination sum - hf

/-- Match the *nominal* lifetimes; at least half a short sweep succeeds
simultaneously, even given small nominal errors. Total time shift before
dilation is `h+t`, where `t` is sweep time. -/
lemma aim (W : Side → Set ℝ) (hw : ∀ s, Window (W s))
    (c : Side → ℝ) (hc : ∀ s, 0 < c s) {bound : ℝ} (hb : 0 < bound) :
    ∃ a h L, 0 < a ∧ 0 < L ∧ L ≤ bound ∧
      ∀ d : Side → ℝ, (∀ s, |d s - c s| ≤ L) →
        ENNReal.ofReal (L / 2) ≤
          volume {t ∈ Icc 0 L | ∀ s, a ^ 3 * (d s - s.time (h + t)) ∈ W s} := by
  choose x hx den using (fun s => density_point (W s) (hw s))
  obtain ⟨a, h, ha, fit⟩ := fit_pair c x hc hx
  have hp := pow_pos ha 3
  have self : ∀ᶠ L in 𝓝[>] (0 : ℝ), 0 < L := self_mem_nhdsWithin
  have id0 : Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun L => a ^ 3 * (2 * L)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [mul_zero] using
        ((id0.const_mul 2).const_mul (a ^ 3))
    · exact self.mono fun _ h => mul_pos hp (mul_pos zero_lt_two h)
  obtain ⟨L, hL, hb', hl⟩ := (self.and
    (((eventually_le_nhds hb).filter_mono nhdsWithin_le_nhds).and
      (ht.eventually (eventually_all.mpr den)))).exists
  change 0 < L at hL
  refine ⟨a, h, L, ha, hL, hb', ?_⟩
  intro d hd
  let G s t := a ^ 3 * (d s - s.time (h + t)) ∈ W s
  let bad s := {t ∈ Icc 0 L | ¬ G s t}
  have cost s : volume (bad s) ≤ ENNReal.ofReal (L / 4) := by
    apply window_loss _ _ hp h (c s) _ (hd s)
    rw [fit]
    exact hl s
  let B := bad .future ∪ bad .past
  let A := {t ∈ Icc 0 L | ∀ s, G s t}
  have vp : volume B ≤ ENNReal.ofReal (L / 2) := by
    rw [show L / 2 = L / 4 + L / 4 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add (cost _) (cost _))
  have sub : Icc (0 : ℝ) L ⊆ B ∪ A := by
    intro t hm
    by_cases hg : ∀ s, G s t
    · exact Or.inr ⟨hm, hg⟩
    · left
      obtain ⟨s, hs⟩ := not_forall.mp hg
      cases s
      · exact Or.inl ⟨hm, hs⟩
      · exact Or.inr ⟨hm, hs⟩
  apply ENNReal.le_of_add_le_add_left (a := ENNReal.ofReal (L / 2)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    ← show volume (Icc (0 : ℝ) L) = ENNReal.ofReal L by rw [Real.volume_Icc, sub_zero]]
  exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add_left vp _))

/-! ## Clock transport -/

variable {n d r : ℕ} {m : Mass (Fin n)} {s : Side} {x : Phase (Fin n) d}
  {b : ℝ} {S t : ℕ → ℝ}

lemma step_shift (t : ℕ → ℝ) (c : ℝ) : step (fun j => t j - c) = step t :=
  funext fun _ => sub_sub_sub_cancel_right ..

lemma reads_shift {h : ℝ} (hh : h ∈ (m.vf d).times x) (r : Reads m s x b S t) :
    Reads m s ((m.vf d).flow h x) b S (fun j => t j - s.time h) := by
  refine ⟨r.toModel, ?_, (step_shift ..).symm ▸ r.lower, (step_shift ..).symm ▸ r.upper, ?_⟩
  · intro j
    rw [s.time_sub, s.time_time]
    exact ((m.vf d).flow_sub_pair hh (r.times j)).1
  · obtain ⟨C, c, diam⟩ := r.diam
    refine ⟨C, c, ?_⟩
    intro j u hu
    have h' : u + s.time h ∈ Icc (t j) (t (j + 1)) :=
      ⟨sub_le_iff_le_add.mp hu.1, le_sub_iff_add_le.mp hu.2⟩
    have t' := time_of_mem_interval (r.times _) (r.times _) h'
    have d' := diam _ _ h'
    rw [Mass.endDiam, s.time_add, s.time_time] at d'
    rw [s.time_add, s.time_time] at t'
    rw [(m.vf d).flow_add hh t'] at d'
    exact d'

lemma anchor_shift {h : ℝ} (hh : h ∈ (m.vf d).times x) (h' : h ≤ 0)
    {c : ℝ} (p : Anchored m .future x b S c) :
    Anchored m .future ((m.vf d).flow h x) b S c := by
  obtain ⟨_, r, h0, hl⟩ := p
  exact ⟨_, reads_shift hh r, sub_nonneg.mpr (h'.trans h0), (step_shift ..).symm ▸ hl⟩

lemma anchor_rotate {R : V d →L[ℝ] V d} (hr : IsRot R)
    {c : ℝ} (p : Anchored m s x b S c) :
    Anchored m s (rotatePhase R x) b S c := by
  obtain ⟨t, r, h0, hl⟩ := p
  refine ⟨t, ⟨r.toModel, ?_, r.lower, r.upper, ?_⟩, h0, hl⟩
  · rw [m.times_rotatePhase hr.norm_map]; exact r.times
  · have : m.endDiam s (rotatePhase R x) = m.endDiam s x := by
      ext
      rw [Mass.endDiam, Mass.endDiam, m.flow_rotatePhase hr.norm_map, rotatePhase_fst,
        diameter_rotateConfig hr.norm_map]
    rw [this]
    exact r.diam

lemma step_scale (w : ℝ) (t : ℕ → ℝ) (j) :
    step (fun j => w * t j) j = w * step t j :=
  (mul_sub ..).symm

lemma side_div (s : Side) (u w : ℝ) : s.time u / w = s.time (u / w) := by
  cases s
  · rfl
  · exact neg_div ..

lemma reads_similarity {a : ℝ} (ha : 0 < a) (r : Reads m s x b S t) :
    Reads m s (similarity a x) b S (fun j => a ^ 3 * t j) := by
  have hp := pow_pos ha 3
  have hq := pow_pos ha 2
  refine ⟨r.toModel, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [m.times_similarity ha, side_div, mul_div_cancel_left₀ _ hp.ne']
    exact r.times j
  · obtain ⟨c, hc, h⟩ := r.lower
    refine ⟨_, mul_pos hp hc, ?_⟩
    intro j
    rw [step_scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j) hp.le
  · obtain ⟨C, hc, h⟩ := r.upper
    refine ⟨_, mul_pos hp hc, ?_⟩
    intro j
    rw [step_scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j) hp.le
  · obtain ⟨C, hc, diam⟩ := r.diam
    refine ⟨max (C / a ^ 2) (a ^ 2 * C), lt_max_of_lt_right (mul_pos hq hc), ?_⟩
    intro j u hu
    have h' : u / a ^ 3 ∈ Icc (t j) (t (j + 1)) :=
      ⟨(le_div_iff₀' hp).mpr hu.1, (div_le_iff₀' hp).mpr hu.2⟩
    rw [Mass.endDiam, m.flow_similarity ha, side_div]
    change diameter (a ^ 2 • ((m.vf d).flow _ x).1) ∈ _
    rw [diameter_smul, abs_of_pos hq]
    constructor
    · refine le_trans (div_le_div_of_nonneg_left (spanD_pos ..).le
        (div_pos hc hq) (le_max_left ..)) ?_
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (diam _ _ h').1 hq.le
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (spanD_pos ..).le)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (diam _ _ h').2 hq.le

lemma precise_change {ι : Type} {e : ℕ → ι} {w : ℝ} (hw : 0 < w) (c : ℝ)
    (h : Precise b S t e) :
    Precise b S (fun j => w * (t j - c)) e := by
  obtain ⟨u, hu, hs⟩ := h
  refine ⟨fun i => w * u i, fun i => mul_pos hw (hu i), ?_⟩
  refine (hs.mul_left w).congr ?_
  intro j
  rw [step_scale w (fun j => t j - c), step_shift, mul_sub, mul_div_assoc]

/-! ## Volume and lifetime transports -/

/-- If the predicted times hit both windows (where finite), the shift is
indeed available at x, and hence those are indeed the new lifetimes. -/
lemma shift_life (W : Side → Set ℝ) (hw : ∀ s, Window (W s))
    {a : ℝ} (ha : 0 < a) (h : ℝ)
    (good : ∀ s, (m.vf d).life s x ≠ ⊤ →
      a ^ 3 * (((m.vf d).life s x).toReal - s.time h) ∈ W s) :
    h ∈ (m.vf d).times x ∧ ∀ s,
      let y := similarity a ((m.vf d).flow h x)
      (m.vf d).life s y ≠ ⊤ → ((m.vf d).life s y).toReal ∈ W s := by
  have hp := pow_pos ha 3
  have reach (s : Side) (hs : 0 ≤ s.time h) : h ∈ (m.vf d).times x := by
    suffices s.time (s.time h) ∈ (m.vf d).times x from (s.time_time h) ▸ this
    rcases eq_or_ne ((m.vf d).life s x) ⊤ with ht | ht
    · exact (m.vf d).life_top_iff.mp ht _ hs
    · apply ((m.vf d).time_mem_times_of_finite ht hs).mpr
      exact sub_pos.mp (pos_of_mul_pos_right ((hw s).1 (good s ht)) hp.le)
  have hr : h ∈ (m.vf d).times x :=
    (le_total 0 h).elim (reach .future) (fun hh => reach .past (neg_nonneg.mpr hh))
  refine ⟨hr, ?_⟩
  intro s
  dsimp only
  rw [m.life_similarity ha]
  intro ht
  have ht' : (m.vf d).life s x ≠ ⊤ := by
    intro he
    rw [((m.vf d).life_flow_eq_top s hr).mpr he,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne'] at ht
    exact ht rfl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, (m.vf d).toReal_life_flow ht' hr]
  exact good s ht'

def prior (m : Mass (Fin n)) (a h : ℝ) (A : Set (Phase (Fin n) d)) :
    Set (Phase (Fin n) d) :=
  {x | h ∈ (m.vf d).times x ∧ similarity a ((m.vf d).flow h x) ∈ A}

lemma sweep_prior {a h t : ℝ} {A : Set (Phase (Fin n) d)}
    (ht : t ∈ (m.vf d).times x) (hp : x ∈ prior m a (h + t) A) :
    (m.vf d).flow t x ∈ prior m a h A := by
  refine ⟨((m.vf d).mem_times_flow ht).mpr hp.1, ?_⟩
  rw [← (m.vf d).flow_add ht hp.1]
  exact hp.2

/-- Infinite joint volume transports through *fixed* shifts and
dilation; no point-dependent shift estimate is needed. -/
lemma transport (hm : m.Pos) {a : ℝ} (ha : 0 < a) (h : ℝ) {A : Set (Phase (Fin n) d)}
    (E : ℝ) (J : Biv d)
    (hp : ∀ (E' : ℝ) (J' : Biv d), centeredInput E' J' = centeredInput E J →
      m.vol (.joint E' J') (prior m a h A) = ⊤) :
    m.vol (.joint E J) A = ⊤ := by
  let l := (Level.joint E J).scale a⁻¹
  let X := m.vf d
  have lv : m.vol l (X.flow h '' prior m a h A) = ⊤ := by
    rw [(hm.carries_flow l h).measure_image_of_subset (fun _ hx => hx.1)]
    apply hp (E / a⁻¹ ^ 2) (a⁻¹ • J)
    unfold centeredInput
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have lg : l.scale a = .joint E J := by
    rw [Level.scale_scale, mul_inv_cancel₀ ha.ne', Level.scale_one]
  have scale := m.transform_similarity l ha
  have span := scale.vol_image (X.flow h '' prior m a h A)
  rw [lv, ENNReal.mul_top (ENNReal.ofReal_pos.mpr scale.pos).ne', lg] at span
  apply top_unique
  rw [← span]
  apply measure_mono
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact hx.2

/-- A fixed volume available at arbitrarily large diameters suffices,
even with no event measurability. -/
lemma infinite_of_diameter (μ : Measure (Phase (Fin n) d)) {A : Set (Phase (Fin n) d)}
    {v : ℝ} (hv : 0 < v) (h : ∀ k : ℝ, ENNReal.ofReal v ≤ μ {x | x ∈ A ∧ k ≤ diameter x.1}) :
    μ A = ⊤ := by
  by_contra hfin
  let S k := {x | x ∈ toMeasurable μ A ∧ k ≤ diameter x.1}
  have hm k : MeasurableSet (S k) :=
    (measurableSet_toMeasurable ..).inter
      (measurableSet_le measurable_const (continuous_diameter.comp continuous_fst).measurable)
  have anti : Antitone S :=
    fun _ _ he _ hx => ⟨hx.1, he.trans hx.2⟩
  have fin : μ (S 0) ≠ ⊤ :=
    measure_ne_top_of_subset (s := toMeasurable μ A) (fun _ hx => hx.1)
      ((measure_toMeasurable _).trans_ne hfin)
  have empty : (⋂ k, S k) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (lt_add_one _).not_ge (mem_iInter.mp hx _).2
  have lim := tendsto_measure_iInter_atTop (fun k => (hm k).nullMeasurableSet) anti ⟨0, fin⟩
  rw [empty, measure_empty] at lim
  refine (ENNReal.ofReal_pos.mpr hv).not_ge (ge_of_tendsto' lim ?_)
  exact fun k => (h k).trans (measure_mono (fun _ hx => ⟨subset_toMeasurable _ _ hx.1, hx.2⟩))

end Windows

/-! ## Stop requests -/

open Set Filter MeasureTheory Rates
open scoped ENNReal Topology Classical

variable {n d r : ℕ} {m : Mass (Fin n)} {tab : Table r} {θ : Theme r} {g : Song r}
  {plan : Side → Prop}

/-- The stop quotas used here are either all zero or immediately one. -/
def request (plan : Side → Prop) : ℕ → ℝ :=
  if plan .future then fun _ => 0 else fun i => if i = 0 then 0 else 1

lemma request_quota (plan : Side → Prop) : Quota (request plan) := by
  unfold request
  split
  · exact ⟨monotone_const, fun _ => zero_le_one, rfl⟩
  · refine ⟨?_, fun i => ?_, ite_eq_left rfl⟩
    · intro i j hij
      dsimp only
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · split <;> simp

lemma request_robust (m : Mass (Fin n)) (G : Set ℝ) (plan : Side → Prop) :
    RobustCut m G (fun _ _ => request plan) := by
  intro α C z j k _ _ hk
  refine ⟨fun a => request plan (k a), ?_, Eventually.of_forall fun a => ?_⟩
  · unfold request
    split
    · exact NC.RunsQ.zero
    · exact NC.RunsQ.ite (hk.runs.eq (NC.Runs.const 0)) NC.RunsQ.zero NC.RunsQ.one
  · rw [sub_self, abs_zero]
    positivity

def askPast (plan : Side → Prop) : Bool :=
  decide (¬ plan .past)

/-! ## Supply of systems for held tapes -/

def heldTape (θ : Theme r) (c : ℕ) (e : Tape r) : Tape r :=
  fun s => hold θ.pal s c (e s)

def heldSong (θ : Theme r) (c : ℕ) (e : Tape r) : Song r :=
  ⟨θ, c, heldTape θ c e, fun _ => []⟩

def heldAlbum (θ : Theme r) (c : ℕ) (m : Mass (Fin n)) (z : ℝ) (e : Ghost → Tape r) :
    Album r :=
  ⟨θ, c, fun ξ => heldTape θ c (e (Echo.ghost m z ξ))⟩

lemma hasPrelude (θ : Theme r) (c : ℕ) (e : Tape r) (s : Side) :
    Prelude (heldSong θ c e) s (e s) where
  start _ hi := ite_eq_left hi
  rest i := by
    change hold _ _ c _ (2 ^ c + i) = _
    rw [hold, ite_eq_right (by omega), Nat.add_sub_cancel_left]

def Supply (m : Mass (Fin n)) (d : ℕ) (θ : Theme r) (tab : Table r)
    (plan : Side → Prop) (G : Set ℝ) (e : ℝ → Ghost → Tape r) : Prop :=
  ∀ B : ℝ, ∀ᶠ c in atTop, ∀ (E : ℝ) (J : Biv d), ‖(E, J)‖ ≤ B → centeredInput E J ∈ G →
    HasSystem m tab (heldAlbum θ c m (centeredInput E J) (e (centeredInput E J)))
      (request plan) (fun _ => askPast plan) (m.vol (.joint E J))

/-- Sweeps and timing data available from a center point x. -/
structure Center (m : Mass (Fin n)) (tab : Table r) (θ : Theme r)
    (c : ℕ) (z : ℝ) (e : Ghost → Tape r)
    (plan : Side → Prop) (δ : ℝ) (ij : ShrinkingPair (Fin n)) (x : Phase (Fin n) d) :
    Prop where
  sweep : ∀ t ∈ Icc 0 tab.C⁻¹,
    t ∈ (m.vf d).times x ∧
      ratioD θ θ.pal.central ^ c / tab.C ≤ diameter ((m.vf d).flow t x).1
  run (s) : plan s → ∃ τ, Echo.Faithful m z τ ∧
    ∃ R : Run m tab (heldSong θ c (e τ)) s x, R.ij = ij ∧ |R.χ 0 - tab.center| ≤ δ
  signal (s) : ¬ plan s →
    Miss.Signal m s tab.C (ratioT θ θ.pal.central ^ c) (θ.g θ.pal.central ^ c) x

variable {c : ℕ} {z : ℝ} {e : Ghost → Tape r}
variable {δ : ℝ}

/-- Central scale sufficiently large. -/
structure Large (tab : Table r) (δ : ℝ) (c : ℕ) : Prop where
  pos : 0 < c
  toll : Volume.toll c ≤ δ
  pad : 7 * Volume.toll c ≤ tab.pad δ / 2

lemma eventually_large (tab : Table r) (hδ : 0 < δ) :
    ∀ᶠ c in atTop, Large tab δ c := by
  have h : Tendsto (fun c => 7 * toll c) atTop (𝓝 0) := by
    simpa only [mul_zero] using toll_tendsto.const_mul 7
  filter_upwards [eventually_gt_atTop 0, toll_tendsto.eventually (ge_mem_nhds hδ),
    h.eventually (ge_mem_nhds (half_pos (tab.pad_pos hδ)))] with c hc ht hp
  exact ⟨hc, ht, hp⟩

def floorVol (tab : Table r) (δ b : ℝ) : ℝ :=
  b / tab.C * (tab.pad δ / 2)

lemma floorVol_pos (tab : Table r) (hδ : 0 < δ) {b : ℝ} (hb : 0 < b) :
    0 < floorVol tab δ b :=
  mul_pos (div_pos hb tab.pos) (half_pos (tab.pad_pos hδ))


/-- This is how we'll use sweeps. A test set A has the claimed uniform
lower volume bound if on each suitable orbit, good times for A in
the sweep interval have a uniform length available. We apply survival
to get enough flux of such orbits, then apply the system sweep bound. -/
lemma lower (hr : Ready n d θ) {μ : Measure (Phase (Fin n) d)}
    (hsys : HasSystem m tab (heldAlbum θ c m z e) (request plan) (fun _ => askPast plan) μ)
    (hδ : 0 < δ) (hc : Large tab δ c)
    {b : ℝ} (hb : b ∈ Icc 0 tab.C⁻¹) {A : Set (Phase (Fin n) d)}
    (h : ∀ ij x, Center m tab θ c z e plan δ ij x →
      ENNReal.ofReal b ≤ volume {t ∈ Icc 0 tab.C⁻¹ | (m.vf d).flow t x ∈ A}) :
    ENNReal.ofReal (floorVol tab δ b) ≤ μ A := by
  obtain ⟨α, _, ⟨W⟩⟩ := hsys
  let G := heldAlbum θ c m z e
  have sub : Icc 0 tab.C⁻¹ ⊆ Icc 0 ((G.play 0).T 0 / tab.C) := by
    rw [← one_div]
    exact Icc_subset_Icc le_rfl (div_le_div_of_nonneg_right (Ready.time hr) tab.pos.le)
  have hz (f : plan .future) i : request plan (i + 1) = 0 := by rw [request, ite_eq_left f]
  have ho (f : ¬ plan .future) : request plan 1 = 1 := by rw [request, ite_eq_right f,
    ite_eq_right one_ne_zero]
  have hm : tab.pad δ / 2 ≤ tab.pad δ - 7 * toll c := by linear_combination hc.pad
  apply W.sweep_volume (sub hb) (hm.trans (W.plan_mass hc.pos plan hz ho hδ))
  rintro a ha ⟨hon, hw⟩ hc'
  refine le_trans (h W.pair ((W.link 0).point a) ?_) (measure_mono fun _ ht => ⟨sub ht.1, ht.2⟩)
  constructor
  · intro t ht
    obtain ⟨h₁, _, h₂⟩ := W.sweep.sweep ha t (sub ht)
    rw [D_zero] at h₂
    exact ⟨h₁, h₂⟩
  · intro s hs
    have live : W.Survives s a := by
      cases s
      · exact hon.future hs
      · exact hon.past
    have no i : turn (fun _ => askPast plan) ⟨s, i⟩ = false := by
      cases s
      · rfl
      · exact decide_eq_false (not_not_intro hs)
    obtain ⟨ξ, hξ, R, hχ, hij⟩ := W.read_survival hc.pos live no hc'
    exact ⟨_, Echo.faithful_ghost m z hξ, R, hij, hχ.symm ▸ hw.le⟩
  · intro s hs
    suffices ∃ ξ, Miss.Signal m s tab.C ((G.play ξ).T 0) ((G.play ξ).V 0) ((W.link 0).point a) by
      obtain ⟨_, hs'⟩ := this
      rw [T_zero, Song.V_zero] at hs'
      exact hs'
    cases s
    · exact ⟨_, (W.transfer ⟨.future, 0⟩).signal (hon.miss hs) hc'⟩
    · obtain ⟨f, rfl, hf⟩ := hon.past
      obtain ⟨hy, he⟩ := hf 0
      rw [← he] at hc' ⊢
      exact ⟨_, (W.transfer ⟨.past, 0⟩).past_signal hy (decide_eq_true hs) hc'⟩

/-! ## Compact uniform volumes with observations -/

lemma compact (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (h : Ready n d θ) {G : Set ℝ} {e : ℝ → Ghost → Tape r}
    (hs : Supply m d θ tab (· = .future) G e) :
    CompactVolume (d := d) m G (fun z v x => ∃ τ, Echo.Faithful m z τ ∧
      Anchored m .future x θ.b (height θ.pal (e z τ .future)) v) := by
  have grow : 1 < θ.g θ.pal.central := (θ.one_lt_gain _ h.stride h.good).2
  have u := inv_pos.mpr tab.pos
  apply compactVolume hn hd hm _ _ grow tab.pos u
  · intro B
    filter_upwards [eventually_large tab zero_lt_one, hs B] with c hc hc'
    refine ⟨_, _, _, mul_pos (mul_pos u (shortest_pos h.K)) (headWeight_pos θ .future c),
      pow_pos (ratioT_pos θ θ.pal.central) c, floorVol_pos tab zero_lt_one (half_pos u), ?_⟩
    intro E J hn hz A hA
    refine lower h (hc' E J hn hz) zero_lt_one hc ⟨(half_pos u).le, half_le_self u.le⟩ ?_
    intro ij x p
    obtain ⟨τ, f, R, _⟩ := p.run .future rfl
    exact hA x (fun _ ht => (p.sweep _ ht).1) (p.signal .past (by decide))
      ⟨τ, f, R.anchor h (hasPrelude ..)⟩
  · rintro _ _ _ ⟨τ, f, k⟩ R hr
    exact ⟨τ, f, anchor_rotate hr k⟩
  · rintro _ _ _ ⟨τ, f, k⟩ t ht ht'
    exact ⟨τ, f, anchor_shift ht ht' k⟩

/-! ## Timing to windows -/

variable {x : Phase (Fin n) d} {s : Side} {W : Side → Set ℝ} {ij : ShrinkingPair (Fin n)}

def Timed (m : Mass (Fin n)) (x : Phase (Fin n) d) (W : Side → Set ℝ)
    (a u : ℝ) : Prop :=
  ∀ s, (m.vf d).life s x ≠ ⊤ →
    a ^ 3 * (((m.vf d).life s x).toReal - s.time u) ∈ W s

/-- The fixed shift u, dilation a and sweep length L work uniformly
on enough of each sweep. Thus u+t is the total shift from center point
x if we use the swept launch at t. -/
lemma calibrate (h : Ready n d θ) (tab : Table r)
    (plan : Side → Prop) (hw : ∀ s, Window (W s))
    (hb : ∀ s, Budget m z θ.b (fun τ => height θ.pal (e τ s))) :
    ∃ a u L δ, 0 < a ∧ 0 < L ∧ L ≤ tab.C⁻¹ ∧ 0 < δ ∧
      ∀ᶠ c in atTop, Large tab δ c → ∀ ij (x : Phase (Fin n) d),
        Center m tab θ c z e plan δ ij x →
        ENNReal.ofReal (L / 2) ≤ volume {t ∈ Icc 0 L | Timed m x W a (u + t)} := by
  choose B hB using hb
  obtain ⟨a, u, L, ha, hL, hl, good⟩ := aim W hw _ (tab.target_pos h.K) (inv_pos.mpr tab.pos)
  have safe := eventually_all.mpr (fun s => tab.safe θ s (B s) hL)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hd, ok⟩ := (pos.and (safe.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a, u, L, δ, ha, hL, hl, hd, ?_⟩
  filter_upwards [eventually_all.mpr ok] with c hc'
  intro hc ij x p
  let f s := if (m.vf d).life s x = ⊤ then tab.target θ s else ((m.vf d).life s x).toReal
  refine (good f ?_).trans (measure_mono ?_)
  · intro s
    by_cases hs : (m.vf d).life s x = ⊤
    · rw [show f s = _ from ite_eq_left hs, sub_self, abs_zero]
      exact hL.le
    · have through : plan s := by
        by_contra hn
        exact hs (p.signal s hn).normal.2.1
      obtain ⟨τ, faith, R, _, hχ⟩ := p.run s through
      rw [show f s = _ from ite_eq_right hs]
      exact R.lifetime (hasPrelude ..) h hc.pos hc.toll hχ (hB s τ faith) (hc' s) hs
  · rintro t ⟨ht, ht'⟩
    refine ⟨ht, fun s hs => ?_⟩
    simpa only [f, ite_eq_right hs] using ht' s

/-! ## Geometry of runs -/

lemma Run.end_of_steps (R : Run m tab g s x) (h : Ready n d g.toTheme)
    {P : ℝ → Prop}
    (hP : ∀ᶠ i in atTop, ∀ t ∈ Icc (R.t i) (R.t (i + 1)), P t) :
    ∀ᶠ t in (m.vf d).endFilter s x, P t := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp hP
  have r := R.reads h
  filter_upwards [r.block, r.tendsto_idx.eventually (eventually_ge_atTop j)] with t hb ht
  obtain ⟨_, _, hi⟩ := R.block_slot h.K _ hb
  exact hj _ ((ht.trans (Nat.le_mul_of_pos_left _ h.K)).trans (Nat.le_add_right _ _)) t hi

lemma Run.tendsto (R : Run m tab g s x) (h : Ready n d g.toTheme) :
    Tendsto R.t atTop ((m.vf d).endFilter s x) := by
  have lt (i) : ENNReal.ofReal (R.t i) < (m.vf d).life s x :=
    ((m.vf d).time_mem_times s
      (R.zero ▸ R.strictMono.monotone (Nat.zero_le i))).mp (R.times i)
  rw [VF.endFilter, tendsto_endFilter_iff (bot_le.trans_lt (lt 0))]
  refine ⟨tendsto_order.2 ⟨fun a ha => ?_, fun _ h => .of_forall fun i => (lt i).trans h⟩,
    .of_forall lt⟩
  obtain ⟨j, hj⟩ := (((tendsto_ofReal_endFilter _).comp (R.reads h).tendsto).eventually
    (lt_mem_nhds ha)).exists
  exact (eventually_ge_atTop (g.K * j)).mono fun i hi =>
    lt_of_lt_of_le hj (ENNReal.ofReal_le_ofReal (R.strictMono.monotone hi))

/-- The limiting line argument can use overlap of closed adjacent
segments and summability of the relative transverse errors. -/
lemma Run.recedes (R : Run m tab g s x) (hm : m.Pos) (h : Ready n d g.toTheme) (hc : 0 < g.c) :
    Recedes m s tab.recession R.ij x := by
  have sum := summable_err hc
  constructor
  · refine R.end_of_steps h (Eventually.of_forall fun i => ?_)
    obtain ⟨_, _, hg⟩ := R.geo i
    exact fun _ hu => (hg _ hu).2.far
  · refine Metric.tendsto_nhds.mpr fun ε hε => R.end_of_steps h ?_
    filter_upwards [sum.tendsto_atTop_zero.eventually (gt_mem_nhds hε)] with i hi
    obtain ⟨_, _, hg⟩ := R.geo i
    intro u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt (hg _ hu).2.pair hi
  · let q u := ((m.vf d).flow (s.time u) x).1
    have hd (i) : 0 < diameter (q (R.t i)) := by
      obtain ⟨_, _, hg⟩ := R.geo i
      have hv := hg (R.t i) ⟨le_rfl, R.strictMono.monotone (Nat.le_succ _)⟩
      exact (div_pos (g.D_pos _) tab.pos).trans_le hv.1.1
    have : Nonempty (Fin n) := ⟨R.ij.1.1⟩
    obtain ⟨v, hv, hl⟩ := limiting_line hm R.strictMono.monotone sum hd (fun i => by
      obtain ⟨_, he, hg⟩ := R.geo i
      exact ⟨_, he, fun _ hu => (hg _ hu).2.transverse⟩)
    exact ⟨v, hv, fun ε hε => R.end_of_steps h (hl ε hε)⟩
  · intro k r hr B
    have e : Tendsto (fun i => err (g.c + i)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨sum.tendsto_atTop_zero,
        .of_forall fun i => by simp only [err, mem_Ioi]; positivity⟩
    refine Frequently.filter_mono (frequently_map.mpr ?_) (R.tendsto h)
    refine ((R.visits k).and_eventually ((sum.tendsto_atTop_zero.eventually (ge_mem_nhds hr)).and
      ((tendsto_inv_nhdsGT_zero.comp e).eventually (eventually_ge_atTop B)))).mono ?_
    exact fun i h => h.1.mono h.2.1 h.2.2

/-! ## Infinite volume -/

def success (m : Mass (Fin n)) (d : ℕ) (θ : Theme r) (ε z : ℝ) (e : Ghost → Tape r)
    (plan : Side → Prop) (W : Side → Set ℝ) : Set (Phase (Fin n) d) :=
  {x | ∃ ij, ∀ s,
    (plan s → (∃ τ, Echo.Faithful m z τ ∧
      ∃ t, Reads m s x θ.b (height θ.pal (e τ s)) t ∧
        Precise θ.b (height θ.pal (e τ s)) t (e τ s)) ∧ Recedes m s ε ij x) ∧
    (¬plan s → m.Normal s x) ∧
    ((m.vf d).life s x ≠ ⊤ → ((m.vf d).life s x).toReal ∈ W s)}

variable {ε : ℝ}

lemma Center.win (p : Center m tab θ c z e plan δ ij x)
    (hm : m.Pos) (h : Ready n d θ) (hc : 0 < c) (hε : tab.recession < ε)
    (hw : ∀ s, Window (W s)) {a u : ℝ} (ha : 0 < a) (hu : Timed m x W a u) :
    x ∈ prior m a u (success m d θ ε z e plan W) := by
  obtain ⟨ht, life⟩ := shift_life W hw ha u hu
  refine ⟨ht, ij, fun s => ⟨?_, ?_, life s⟩⟩
  · intro hp
    obtain ⟨τ, f, R, rfl, _⟩ := p.run s hp
    have k := hasPrelude θ c (e τ) s
    have r := reads_shift ht (k.reads h (R.reads h))
    exact ⟨⟨τ, f, _, reads_similarity ha r,
      precise_change (pow_pos ha 3) _ (k.precise (R.precise h.K hc))⟩,
      ((R.recedes hm h hc).flow ht).similarity r.tendsto_diam ha hε⟩
  · exact fun hn => (Mass.normal_similarity ha).mpr
      ((Mass.normal_flow ht).mpr (p.signal s hn).normal)

lemma infinite (hm : m.Pos) (h : Ready n d θ)
    (hs : Supply m d θ tab plan {z} (fun _ => e))
    (hb : ∀ s, Budget m z θ.b (fun τ => height θ.pal (e τ s)))
    (hε : tab.recession < ε) (hw : ∀ s, Window (W s))
    {E : ℝ} {J : Biv d} (hz : centeredInput E J = z) :
    m.vol (.joint E J) (success m d θ ε z e plan W) = ⊤ := by
  -- Fix timing parameters once, before choosing how far out.
  obtain ⟨a, u, L, δ, ha, hL, hl, hd, cal⟩ := calibrate h tab plan hw hb
  refine transport hm ha u E J ?_
  intro E' J' hv
  have half := half_pos hL
  refine infinite_of_diameter _ (floorVol_pos tab hd half) (fun k => ?_)
  -- For any diameter floor k we can work with a large enough center scale.
  have grow := (tendsto_pow_atTop_atTop_of_one_lt
    (h.ratioD_gt θ.pal.central)).atTop_div_const tab.pos
  obtain ⟨c, matchTimes, hc, wid, systems⟩ := (cal.and ((eventually_large tab hd).and
    ((grow.eventually (eventually_ge_atTop k)).and (hs ‖(E', J')‖)))).exists
  have sys := systems E' J' le_rfl (mem_singleton_iff.mpr (hv.trans hz))
  rw [hv.trans hz] at sys
  refine lower h sys hd hc ⟨half.le, (half_le_self hL.le).trans hl⟩ ?_
  intro ij x p
  -- At least half the short sweep shifts and scales into the event.
  refine (matchTimes hc ij x p).trans (measure_mono ?_)
  rintro t ⟨ht, good⟩
  have mem := And.intro ht.1 (ht.2.trans hl)
  obtain ⟨ht', diam⟩ := p.sweep t mem
  exact ⟨mem, sweep_prior ht' (p.win hm h hc.pos hε hw ha good), wid.trans diam⟩

/-! ## Both outputs -/

public theorem paletteBlocks (buildSystems : Construction) : PaletteBlocks := by
  intro n d m hn hd hm htotal ε hε r pal hg hc
  have hlt := half_lt_self hε.1
  -- Request extra recession to allow for scaling.
  obtain ⟨l, P, J, hl, hP, H⟩ := buildSystems m hn hd hm htotal pal hg (ε / 2)
    ⟨half_pos hε.1, hlt.trans hε.2⟩
  let θ : Theme r := ⟨pal, l, P⟩
  have h : Ready n d θ := ⟨hg, hc, hl, Nat.mul_pos (by decide) hP⟩
  -- Install each robust tape after a hold, as a test with chosen through ends.
  have supply (plan : Side → Prop) (G : Set ℝ) (e : ℝ → Ghost → Tape r)
      (hr : ∀ s, Chat m G (fun z τ => e z τ s) J) :
      ∃ tab : Table r, Supply m d θ tab plan G e ∧ tab.recession < ε := by
    obtain ⟨t, rt, hp, good, stop, past, sched⟩ := hold_test pal (e := e) hr
      (stop := fun _ _ => request plan) (request_robust m G plan)
      (past := fun _ _ _ => askPast plan)
      (fun _ _ _ => NC.Runs.const _)
    obtain ⟨tab, he, H'⟩ := H t rt hp
    refine ⟨tab, fun B => ?_, he.trans_lt hlt⟩
    filter_upwards [H' B, sched] with c sys tape
    rw [good, stop, past] at sys
    intro E J hb hz
    have heq z τ : t.sched z c τ = heldTape θ c (e z τ) := funext (tape z τ)
    have k := sys E J hb hz (request_quota plan)
    simp only [heq] at k
    exact k
  refine ⟨θ.b, J, h.b, ⟨?_, ?_⟩⟩
  · intro G e hr
    obtain ⟨_, hs, _⟩ := supply (· = .future) G (fun z τ _ => e z τ) (fun _ => hr)
    exact compact (e := fun z τ _ => e z τ) hn hd hm h hs
  · intro E J plan e hr hb W hw
    obtain ⟨_, hs, lt⟩ := supply plan _ (fun _ τ s => e s τ) hr
    exact infinite (e := fun τ s => e s τ) hm h hs hb lt hw rfl

end OAI.MathematicalPhysics.NewtonianGravity.One.Volume
