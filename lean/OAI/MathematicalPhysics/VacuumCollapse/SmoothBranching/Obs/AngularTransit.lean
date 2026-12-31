module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Playback
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Two contributions to one arrival

Given the sky and observer frequency estimates:
* grow and compare the source/sink profiles;
* integrate them by barriers and endpoint variation;
* pass also to the coarser explicit profile;
* fixed-receiver laws.

`Path` packages the data for the profiles (the gains and emission clocks).
For the passage to statistics we'll work with a `Focus`: the center and
nonnegative, monotone staircase cost for each depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter Real Asymptotics Readings Playback
open scoped Topology

local notation "soon" => 𝓝[>] (0 : ℝ)

/-! ## Two-sided barriers

Dini support suffices to control growth on any interval if we have
a barrier whose derivative strictly dominates (or is strictly dominated
by) a supporting slope at each point. Take the maximum of gap minus
barrier — in both cases.
-/

namespace Barrier

/-- A supporting lower slope. -/
def Supports (g : ℝ → ℝ) (m t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 t, g t + m * (u - t) - ε * |u - t| ≤ g u

variable {g b : ℝ → ℝ} {l r : ℝ}

lemma Supports.sub_deriv {m d t} (hg : Supports g m t) (hb : HasDerivAt b d t) :
    Supports (g - b) (m - d) t := by
  intro ε hε
  filter_upwards [hg _ (half_pos hε), hb.isLittleO.def (half_pos hε)] with u h h'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, smul_eq_mul] at h'
  rw [Pi.sub_apply, Pi.sub_apply]
  rarith [h, h'.2]

lemma max (hl : l ≤ r) {P : ℝ → Prop}
    (h : ∀ t ∈ Icc l r, ContinuousAt g t ∧
      ∃ d m, HasDerivAt b d t ∧ Supports g m t ∧ P (m-d)) :
    ∃ t ∈ Icc l r, (∀ u ∈ Icc l r, g u - b u ≤ g t - b t) ∧
      ∃ m, P m ∧ (m < 0 → l = t) ∧ (0 < m → r = t) := by
  have hc : ContinuousOn (g - b) (Icc l r) := by
    intro t ht
    obtain ⟨hg, d, m, hb, _, _⟩ := h t ht
    exact (hg.sub hb.continuousAt).continuousWithinAt
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) hc
  obtain ⟨_, d, m, hb, hg, hmd⟩ := h t ht
  have slope ε (he : 0 < ε) :
      ∀ᶠ u in 𝓝 t, u ∈ Icc l r → (m - d) * (u - t) ≤ ε * |u - t| := by
    filter_upwards [hg.sub_deriv hb ε he] with u hu hi
    have h' : (g-b) u ≤ (g-b) t := hm hi
    rarith [hu, h']
  refine ⟨t, ht, fun _ hi => hm hi, m-d, hmd, ?_, ?_⟩
  · intro hn
    rcases ht.1.eq_or_lt with he|hlt
    · exact he
    have near : ∀ᶠ u in 𝓝[<] t, u ∈ Ico l t := Ico_mem_nhdsLT hlt
    obtain ⟨u, ⟨hlu, hut⟩, hu⟩ := (near.and
      ((slope _ (half_pos (neg_pos.mpr hn))).filter_mono nhdsWithin_le_nhds)).exists
    specialize hu ⟨hlu, hut.le.trans ht.2⟩
    have neg := sub_neg.mpr hut
    rw [abs_of_neg neg] at hu
    rarith [hu, hn * neg]
  · intro hp
    rcases ht.2.eq_or_lt with he|htr
    · exact he.symm
    have near : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t r := Ioc_mem_nhdsGT htr
    obtain ⟨u, ⟨htu, hur⟩, hu⟩ := (near.and
      ((slope _ (half_pos hp)).filter_mono nhdsWithin_le_nhds)).exists
    specialize hu ⟨ht.1.trans htu.le, hur⟩
    have pos := sub_pos.mpr htu
    rw [abs_of_pos pos] at hu
    rarith [hu, hp * pos]

lemma upper (hl : l ≤ r)
    (h : ∀ t ∈ Icc l r, ContinuousAt g t ∧
      ∃ d m, HasDerivAt b d t ∧ Supports g m t ∧ m-d < 0) :
    g r - b r ≤ g l - b l := by
  obtain ⟨t, _, ht, m, hm, hlt, _⟩ := max (P := (· < 0)) hl h
  rw [hlt hm]
  exact ht r ⟨hl, le_rfl⟩

lemma lower (hl : l ≤ r)
    (h : ∀ t ∈ Icc l r, ContinuousAt g t ∧
      ∃ d m, HasDerivAt b d t ∧ Supports g m t ∧ 0 < m-d) :
    g l - b l ≤ g r - b r := by
  obtain ⟨t, _, ht, m, hm, _, hrt⟩ := max (P := (0 < ·)) hl h
  rw [hrt hm]
  exact ht l ⟨le_rfl, hl⟩

end Barrier

lemma speed_ge {s t} (ht : t ∈ Ioc 0 s) : speed s ≤ speed t :=
  neg_le_neg (log_le_log ht.1 ht.2)

lemma speed_deriv {t} (ht : 0 < t) : HasDerivAt speed (-t⁻¹) t :=
  (hasDerivAt_log ht.ne').neg

namespace Barrier

/-- Slopes of the form exp(-y) divided by t. A log deficit at most
A over the last unit of speed gives a lower bound on the gap. A lower
bound B on y with logarithmic growth back gives an upper bound. -/
lemma integrate {g : ℝ → ℝ} {s A B} (hs : 0 < s) (hg : Tendsto g soon (𝓝 0))
    (h : ∀ t ∈ Ioc 0 s, ContinuousAt g t ∧ 0 < g t ∧
      ∃ y, Supports g (exp (-y) / t) t ∧
        (speed t ≤ speed s + 1 → y < A) ∧ B + 2 * log (1 + (speed t - speed s)) < y) :
    -log (g s) ∈ Icc B A := by
  have gp := (h s ⟨hs, le_rfl⟩).2.1
  rw [mem_Icc, le_neg, neg_le, log_le_iff_le_exp gp, le_log_iff_exp_le gp]
  constructor
  · let k t := 1 + (speed t - speed s)
    have kp t (ht : t ∈ Ioc 0 s) : 0 < k t :=
      add_pos_of_pos_of_nonneg one_pos (sub_nonneg.mpr (speed_ge ht))
    let b t := exp (-B) / k t
    have aux u (hu : u ∈ Ioc 0 s) : g s - b s ≤ g u - b u := by
      apply upper hu.2
      intro t ht
      have hts : t ∈ Ioc 0 s := ⟨hu.1.trans_le ht.1, ht.2⟩
      obtain ⟨c, _, y, hy, _, hB⟩ := h t hts
      have dk : HasDerivAt k (-t⁻¹) t := ((speed_deriv hts.1).sub_const _).const_add _
      refine ⟨c, _, _, (hasDerivAt_const _ _).div dk (kp _ hts).ne', hy, sub_neg.mpr ?_⟩
      rw [zero_mul, zero_sub, mul_neg, neg_neg, ← div_eq_mul_inv, div_right_comm _ t]
      apply div_lt_div_of_pos_right _ hts.1
      rw [← log_lt_log_iff (exp_pos _) (div_pos (exp_pos _) (pow_pos (kp _ hts) _)),
        log_div (exp_pos _).ne' (pow_pos (kp _ hts) _).ne', log_exp, log_exp, log_pow,
        Nat.cast_ofNat]
      change B + 2 * log (k t) < y at hB
      rarith [hB]
    have z : g s - b s ≤ 0 := by
      apply ge_of_tendsto hg
      filter_upwards [Ioc_mem_nhdsGT hs] with u hu
      exact (aux u hu).trans (sub_le_self _ (div_pos (exp_pos _) (kp u hu)).le)
    simpa only [b, k, sub_self, add_zero, div_one] using sub_nonpos.mp z
  · let a := exp (-(speed s + 1))
    have ha : a ∈ Ioc 0 s :=
      ⟨exp_pos _, (exp_le_exp.mpr (neg_le_neg (lt_add_one _).le)).trans (back_speed hs).le⟩
    have eq : speed a = speed s + 1 := speed_back _
    let b t := -exp (-A) * speed t
    have z : g a - b a ≤ g s - b s := by
      apply lower ha.2
      intro t ht
      have hts : t ∈ Ioc 0 s := ⟨ha.1.trans_le ht.1, ht.2⟩
      obtain ⟨c, _, y, hy, hA, _⟩ := h t hts
      refine ⟨c, _, _, (speed_deriv hts.1).const_mul _, hy, sub_pos.mpr ?_⟩
      rw [neg_mul_neg, ← div_eq_mul_inv]
      exact div_lt_div_of_pos_right (exp_lt_exp.mpr
        (neg_lt_neg (hA ((speed_ge ⟨ha.1, ht.1⟩).trans eq.le)))) hts.1
    simp only [b, eq] at z
    rarith [z, (h a ha).2.1]

end Barrier

/-! ## Paths and stairs -/

structure Path (f : Firmware) (scr : Script) (w : Dials) where
  U : ℕ → ℝ
  W : ℕ → ℝ
  τ : Bool → ℝ → ℝ
  fw : f.Valid
  allow : f.Allows scr
  valid : w.Valid f
  gains : w.Gains scr U W
  twin : Twin f.d τ

lemma clip_val (δ : ℕ∞) (n) : (clip δ n : ℕ∞) = min δ n :=
  ENat.natCast_toNat (ne_of_lt ((min_le_right ..).trans_lt (WithTop.coe_lt_top n)))

lemma clip_le (δ : ℕ∞) (n) : clip δ n ≤ n :=
  ENat.natCast_le_natCast.mp ((clip_val δ n).le.trans (min_le_right ..))

lemma clip_full {δ : ℕ∞} {n : ℕ} (h : (n : ℕ∞) ≤ δ) : clip δ n = n :=
  ENat.natCast_inj.mp ((clip_val δ n).trans (min_eq_right h))

lemma clip_sat {δ : ℕ∞} {n : ℕ} (h : δ ≤ n) : clip δ n = δ.toNat := by
  rw [clip, min_eq_left h]

variable {f : Firmware} {scr : Script} {w : Dials}

def rootErr (n : ℕ) := √(rr n)

lemma rootErr_pos (n) : 0 < rootErr n := sqrt_pos.mpr (rr_pos _)

lemma rootErr_zero : Tendsto rootErr atTop (𝓝 0) := by
  unfold rootErr
  simpa only [sqrt_zero] using rr_limit.sqrt

lemma rr_small : rr =o[atTop] rootErr := by
  apply makeo (.of_forall rootErr_pos)
  exact rootErr_zero.congr (fun n => (eq_div_iff (rootErr_pos n).ne').mpr
    (mul_self_sqrt (rr_pos n).le))

lemma rootErr_anti : Antitone rootErr :=
  fun _ _ h => sqrt_le_sqrt (rr_anti h)

/-- Multiply an O-estimate out in the other direction. -/
lemma getLower {α : Type} {l : Filter α} {p q : α → ℝ}
    (h : p =O[l] q) (hq : ∀ᶠ x in l, 0 < q x) :
    ∃ a > 0, ∀ᶠ x in l, a * p x ≤ q x := by
  obtain ⟨C, hc, hC⟩ := unO h hq
  refine ⟨C⁻¹, inv_pos.mpr hc, ?_⟩
  filter_upwards [hC] with x hx
  exact (inv_mul_le_iff₀ hc).mpr ((le_abs_self _).trans hx)

namespace Path

variable (p : Path f scr w)

include p in
lemma src_estimates :
    Tendsto (fun n => p.U (n+1) - p.U n) atTop (𝓝 0) ∧
    ∃ a > 0, ∀ᶠ n in atTop, a * rootErr n ≤ p.U (n+1) - p.U n := by
  obtain ⟨k, hk, err⟩ := p.gains.u
  have kr : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right w.cal.P_pos).mp
    (hk ▸ p.valid.T_pos)
  have kp := Nat.cast_pos.mp kr
  have h2 := mul_pos zero_lt_two kr
  let z (n : ℕ) := 2 * k * √(w.cal.detune scr ((n : ℤ) * k))
  have bounds := Years.bounds p.valid.timed p.allow p.fw
  have zp : ∀ᶠ n in atTop, 0 < z n :=
    .of_forall fun _ => mul_pos h2 (sqrt_pos.mpr (bounds.detune_pos _))
  have size : z =Θ[atTop] rootErr := by
    have hn : Tendsto (· * k) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ kp) tendsto_id
    have d := IsTheta.trans ⟨bounds.detune.1.comp_tendsto hn,
      bounds.detune.2.comp_tendsto hn⟩ (rr_block k kp).isTheta
    simp only [Function.comp_def, Int.natCast_mul] at d
    exact (isTheta_const_mul_left h2.ne').mpr (d.sqrt
      (.of_forall fun _ => (bounds.detune_pos _).le)
      (.of_forall fun _ => (rr_pos _).le))
  have small := err.trans_isLittleO rr_small
  have eq : (fun n => p.U (n+1) - p.U n) ~[atTop] z :=
    (small.trans_isTheta size.symm).isEquivalent
  refine ⟨(eq.isTheta.trans size).tendsto_zero_iff.mpr rootErr_zero, ?_⟩
  obtain ⟨a, ha, hz⟩ := getLower size.2 zp
  refine ⟨a / 2, half_pos ha, ?_⟩
  filter_upwards [hz, uno small (.of_forall rootErr_pos) (half_pos ha)] with n hn he
  change |p.U (n+1) - p.U n - z n| ≤ _ at he
  rarith [hn, (abs_le.mp he).1]

def stair := profile p.U p.W

lemma step (δ : ℕ∞) (n) :
    p.stair δ (n+1) - p.stair δ n = p.U (n+1) - p.U n ∨
    p.stair δ (n+1) - p.stair δ n = p.W (n+1) - p.W n := by
  simp only [stair, profile]
  rcases le_or_gt δ n with h|h
  · left
    rw [clip_sat h, clip_sat (h.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ _)))]
    rarith
  · right
    rw [clip_full h.le, clip_full (by
      cases δ with
      | top => exact le_top
      | coe i => exact ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp h))]
    rarith

lemma lip : ∃ C > 0, ∀ δ (m n : ℕ),
    |p.stair δ n - p.stair δ m| ≤ C * |(n : ℝ) - m| := by
  obtain ⟨B, hB⟩ := (p.src_estimates.1.abs.max p.gains.sink.abs).bddAbove_range
  let C := max B 1
  refine ⟨C, one_pos.trans_le (le_max_right ..), fun δ => ?_⟩
  have step' n : |p.stair δ (n+1) - p.stair δ n| ≤ C := by
    refine le_max_of_le_left (le_trans ?_ (hB (mem_range_self n)))
    rcases p.step δ n with e|e
    · rw [e]
      exact le_max_left ..
    · rw [e]
      exact le_max_right ..
  intro m n
  wlog h : m ≤ n generalizing m n
  · rw [abs_sub_comm, abs_sub_comm (n : ℝ)]
    exact this n m (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    refine (abs_sub_le _ (p.stair δ n) _).trans ((add_le_add (step' n) ih).trans ?_)
    rw [Nat.cast_add, Nat.cast_one]
    rarith

lemma growth : ∃ a > 0, ∀ᶠ m : ℕ in atTop, ∀ n ≥ m, ∀ δ,
    a * rootErr n * ((n : ℝ) - m) ≤ p.stair δ n - p.stair δ m := by
  obtain ⟨a, ha, hU⟩ := p.src_estimates.2
  have hW := (rootErr_zero.const_mul a).eventually_lt p.gains.sink
    (by rw [mul_zero]; exact mul_pos p.valid.chi_pos p.valid.T_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.and hW)
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm n hn δ
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have step' : a * rootErr n ≤ p.stair δ (n+1) - p.stair δ n := by
      have w := hN _ (hm.trans h)
      rcases p.step δ n with e|e
      · rw [e]; exact w.1
      · rw [e]; exact w.2.le
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rootErr_anti (Nat.le_succ n)) ha.le)
      (sub_nonneg.mpr (Nat.cast_le.mpr (h.trans (Nat.le_succ n))))).trans ?_
    rw [Nat.cast_succ]
    rarith [step', ih]

def seam (i : Bool) (s : ℝ) : ℕ := ⌊p.τ i s / w.T⌋₊

lemma counts (i) : Tracks soon (fun s => (p.seam i s : ℝ)) speed :=
  ((tracks_of_sharp p.fw.d_pos (p.twin.each i).sharp).div p.valid.T_pos).floor

/-- Common profile. -/
def ref (δ : ℕ∞) (s : ℝ) := p.stair δ (p.seam false s)

lemma seam_growth : ∃ c > 0, ∃ C > 0,
    ∀ᶠ s in soon, ∀ t ∈ Ioc 0 s, p.seam false s ≤ p.seam false t ∧
    (p.seam false t : ℝ) - p.seam false s ∈
      Icc (c * (speed t - speed s) - 1) (C * (speed t - speed s) + 1) := by
  have hp := p.valid.T_pos
  obtain ⟨c, hc, C, h⟩ := (p.twin.each false).increments
  have cp := hc.trans_le (le_max_left c C)
  refine ⟨c / w.T, div_pos hc hp, max c C / w.T, div_pos cp hp, ?_⟩
  filter_upwards [tendsto_speed.eventually h, high_pos (p.twin.each false).tends,
    soon_pos] with s hs hp0 hs0 t ht
  have dv := sub_nonneg.mpr (speed_ge ht)
  have jump := hs _ (speed_ge ht)
  rw [back_speed ht.1, back_speed hs0] at jump
  have st := sub_nonneg.mp ((mul_nonneg hc.le dv).trans jump.1)
  have mono := div_le_div_of_nonneg_right st hp.le
  refine ⟨Nat.floor_mono mono, ?_⟩
  have lo := div_le_div_of_nonneg_right jump.1 hp.le
  have hi := div_le_div_of_nonneg_right
    (jump.2.trans (mul_le_mul_of_nonneg_right (le_max_right c C) dv)) hp.le
  rw [sub_div, ← div_mul_eq_mul_div] at lo hi
  have ps := (div_pos hp0 hp).le
  have pt := ps.trans mono
  unfold seam
  exact ⟨by rarith [lo, Nat.floor_le ps, Nat.lt_floor_add_one (p.τ false t / w.T)],
    by rarith [hi, Nat.floor_le pt, Nat.lt_floor_add_one (p.τ false s / w.T)]⟩

lemma root_lower : ∃ a > 0, ∀ᶠ s in soon, a / √(ell s) ≤ rootErr (p.seam false s) := by
  have h : (fun s => (√(ell s))⁻¹) =O[soon] (fun s => rootErr (p.seam false s)) := by
    simp_rw [← sqrt_inv]
    exact ((rr_equiv (p.counts false)).isTheta.sqrt (.of_forall fun _ => (rr_pos _).le)
      (ell_pos.mono fun _ hp => (inv_pos.mpr hp).le)).2
  simp_rw [div_eq_mul_inv]
  exact getLower h (.of_forall fun _ => rootErr_pos _)

lemma ref_growth : ∃ a > 0, ∃ D > 0, ∀ᶠ s in soon,
    ∀ t ∈ Ioc 0 s, ∀ δ, p.ref δ s ≤ p.ref δ t ∧
      (speed t ≤ speed s + 1 → p.ref δ t ≤ p.ref δ s + D) ∧
      (ell t ≤ speed t - speed s → a * √(speed t - speed s) ≤ p.ref δ t - p.ref δ s) := by
  obtain ⟨c, hc, C, hC, grow⟩ := p.seam_growth
  obtain ⟨b, hb, stair⟩ := p.growth
  obtain ⟨k, hk, root⟩ := p.root_lower
  obtain ⟨L, hL, lip⟩ := p.lip
  refine ⟨b*k*c/2, by positivity, L * (C+1), by positivity, ?_⟩
  filter_upwards [grow, (p.counts false).nat.eventually stair, eventually_sooner
    (root.and (ell_pos.and (tendsto_ell.eventually (eventually_ge_atTop (2/c)))))]
    with s hs hg hok t ht δ
  obtain ⟨hst, lo, hi⟩ := hs _ ht
  have st := sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hst)
  have g := hg _ hst δ
  refine ⟨sub_nonneg.mp ((mul_nonneg (mul_pos hb (rootErr_pos _)).le st).trans g), ?_, ?_⟩
  · intro near
    have l := (le_abs_self _).trans (lip δ (p.seam false s) (p.seam false t))
    rw [abs_of_nonneg st] at l
    rw [← sub_le_iff_le_add']
    exact l.trans (mul_le_mul_of_nonneg_left (by rarith [hi, hC * near]) hL.le)
  · intro far
    obtain ⟨r, ep, high⟩ := hok _ ht
    let d := speed t - speed s
    have dp : 0 < d := ep.trans_le far
    have eq : b*k*c/2 * √d = b*(k / √d) * (c*d/2) := by
      field_simp
      rw [sq_sqrt dp.le]
    rw [eq]
    refine le_trans ?_ g
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hb.le) ?_ (by positivity)
      (mul_pos hb (rootErr_pos _)).le
    · exact (div_le_div_of_nonneg_left hk.le (sqrt_pos.mpr ep) (sqrt_le_sqrt far)).trans r
    · unfold d
      rarith [lo, (div_le_iff₀' hc).mp (high.trans far)]

private lemma log_step {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    log y - log x ≤ (y-x)/2 := by
  have p := zero_lt_two.trans_le hx
  have q := p.trans_le hy
  rw [← log_div q.ne' p.ne']
  refine (log_le_sub_one_of_pos (div_pos q p)).trans ?_
  rw [← div_self p.ne', ← sub_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy) zero_lt_two hx

private lemma near : ∀ᶠ s in soon, ∀ t ∈ Ioc 0 s, speed t - speed s ≤ ell t →
    noise t ≤ 2 * noise s ∧ log (1 + (speed t - speed s)) ≤ 2 * noise s := by
  filter_upwards [tendsto_speed.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp tendsto_speed).eventually (eventually_ge_atTop 2),
    ell_pos, eventually_sooner ell_pos] with s hp hq he he' t ht hn
  have st := speed_ge ht
  have e : ell t ≤ 2 * ell s := by
    have h : ell t - ell s ≤ (log (speed t) - log (speed s)) / 2 :=
      log_step hq (log_le_log (zero_lt_two.trans_le hp) st)
    rarith [hn, h, log_step hp st, st]
  have no : noise t ≤ 2 * noise s := by
    have ep := he' _ ht
    have h := log_le_log (show 0 < 2 + ell t by positivity)
      (show 2 + ell t ≤ (2 + ell s)^2 by rarith [e, he, he * he])
    rwa [log_pow, Nat.cast_ofNat] at h
  refine ⟨no, le_trans ?_ no⟩
  exact log_le_log (by rarith [st]) (by rarith [hn])

private lemma far {a C} (ha : 0 < a) (hc : 0 < C) :
    ∀ᶠ t in soon, ∀ d ≥ ell t, C * noise t + 2 * log (1+d) ≤ a * √d := by
  have h : (fun d => (C+2) * log (2+d)) =o[atTop] (fun d => √d) := by
    refine IsLittleO.const_mul_left ?_ _
    exact ((Tracks.refl (show Tendsto (fun x => x) atTop atTop from tendsto_id)).add 2).logs.trans_isLittleO (by
      simp_rw [Real.sqrt_eq_rpow]
      exact isLittleO_log_rpow_atTop (by norm_num))
  obtain ⟨x, hx⟩ := eventually_atTop.mp (uno h (high_pos tendsto_sqrt_atTop) ha)
  filter_upwards [ell_pos, tendsto_ell.eventually (eventually_ge_atTop x)]
    with t ht hxt d hd
  refine le_trans ?_ ((le_abs_self _).trans (hx _ (hxt.trans hd)))
  rw [add_mul]
  have dp := ht.trans_le hd
  exact add_le_add
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by rarith [hd])) hc.le)
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by rarith)) zero_lt_two.le)

/-- If readings approximating the profile with noise are used in the
barriers, we can take both barrier parameters near the profile at s,
again within noise-level error. Over speed length up to the final ell,
noise and log-length grow at most to twice the initial noise, and for
greater lengths the profile growth already pays both costs. -/
lemma margins {C} (hc : 0 < C) : ∃ K > 0, ∀ᶠ s in soon, ∀ t ∈ Ioc 0 s,
    ∀ δ y, |y - p.ref δ t| ≤ C * noise t →
      (speed t ≤ speed s + 1 → y < p.ref δ s + K * noise s) ∧
      p.ref δ s - K * noise s + 2 * log (1 + (speed t - speed s)) < y := by
  obtain ⟨a, ha, D, hd, grow⟩ := p.ref_growth
  refine ⟨2*C + D + 5, by positivity, ?_⟩
  filter_upwards [grow, near, eventually_sooner ((far ha hc).and
    (tendsto_ell.eventually (eventually_ge_atTop 1))), noise_top.eventually (eventually_ge_atTop 1)]
    with s hg hn hf hs t ht δ y hy
  have hp := one_pos.trans_le hs
  obtain ⟨lo, hi⟩ := abs_le.mp hy
  obtain ⟨mono, short, long⟩ := hg _ ht δ
  obtain ⟨ff, e⟩ := hf _ ht
  constructor
  · intro local'
    have no := (hn _ ht ((sub_le_iff_le_add'.mpr local').trans e)).1
    rarith [short local', hi, hc * no, hd * hs, hp]
  · rcases le_total (speed t - speed s) (ell t) with w|w
    · obtain ⟨no, lg⟩ := hn _ ht w
      rarith [mono, lo, hc * no, lg, hd * hp, hp]
    · have pp : 0 < (2*C + D + 5) * noise s := by positivity
      rarith [pp, lo, long w, ff _ w]

/-! ## Integrating the gap estimate -/

lemma seam_diff (i) :
    (fun s => (p.seam i s : ℝ) - p.seam false s) =O[soon] (fun _ => (1 : ℝ)) := by
  cases i
  · simp only [sub_self]
    exact isBigO_zero _ _
  have g (i) : (fun s => (p.seam i s : ℝ) - p.τ i s / w.T)
      =O[soon] (fun _ => (1 : ℝ)) :=
    floor_gap ((p.twin.each i).tends.atTop_div_const p.valid.T_pos)
  refine (((g true).sub (g false)).add
    (p.twin.agree.const_mul_left w.T⁻¹)).congr_left fun s => ?_
  rw [Pi.sub_apply, ← div_eq_inv_mul, sub_div]
  rarith

lemma uniform_noise (a : Bool → ℝ → ℝ) (h : ∀ i, (a i) =O[soon] noise) :
    ∃ C > 0, ∀ᶠ s in soon, ∀ i, |a i s| ≤ C * noise s := by
  obtain ⟨C, hc, hC⟩ := unO (h false) noise_pos
  obtain ⟨D, _, hD⟩ := unO (h true) noise_pos
  refine ⟨max C D, lt_max_of_lt_left hc, ?_⟩
  filter_upwards [hC, hD, noise_pos] with s hs ht hp i
  cases i
  · exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)
  · exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)

abbrev Air (B : ℝ) (δ : ℕ∞) (tr : Trace) (s : ℝ) :=
  tr.FlightAt w.T p.τ p.U p.W δ B s

lemma freq (B : ℝ) :
    ∃ C > 0, ∀ᶠ s in soon, ∀ δ tr, p.Air B δ tr s → ∀ i, ∀ r ∈ tr.freq i s,
      |log (r / s) - p.ref δ s| ≤ C * noise s := by
  obtain ⟨C, hc, hC⟩ := uniform_noise (fun i s => B * sigNoise (p.seam i s))
    (fun i => ((noise_equiv (p.counts i)).isBigO.const_mul_left B))
  obtain ⟨D, hd, hD⟩ := uniform_noise (fun i s => (p.seam i s : ℝ) - p.seam false s)
    (fun i => (p.seam_diff i).trans (o_const noise_top _).isBigO)
  obtain ⟨L, hL, lip⟩ := p.lip
  refine ⟨C + L * D, by positivity, ?_⟩
  filter_upwards [hC, hD] with s hs ht δ tr h i r hr
  rw [add_mul, mul_assoc]
  exact (abs_sub_le _ (p.stair δ (p.seam i s)) _).trans (add_le_add
    ((h.bound i r hr).trans ((le_abs_self _).trans (hs i)))
    ((lip δ _ _).trans (mul_le_mul_of_nonneg_left (ht i) hL.le)))

/-- Uniform sharp transit estimate, conditional at s on a flight
hypothesis holding from here to the end. -/
lemma sharp (B : ℝ) :
    ∃ C > 0, ∀ᶠ s in soon, ∀ δ (tr : Trace), tr.Ends →
      (∀ t ∈ Ioc 0 s, p.Air B δ tr t) → ∀ i, ∀ y ∈ tr.Y i s,
      |y - p.ref δ s| ≤ C * noise s := by
  obtain ⟨K, hk, hK⟩ := p.freq B
  obtain ⟨L, hl, hL⟩ := p.margins hk
  refine ⟨max L K, lt_max_of_lt_left hl, ?_⟩
  filter_upwards [eventually_sooner hK, hL, noise_pos, soon_pos]
    with s freq' margins' hn hs δ tr ends air c y hy
  obtain ⟨i, b⟩ := c
  cases b with
  | true =>
    obtain ⟨r, hr, rfl⟩ := show y ∈ (fun r => log (r / s)) '' (tr.freq i s) from hy
    have here : s ∈ Ioc (0 : ℝ) s := ⟨hs, le_rfl⟩
    exact (freq' s here _ _ (air _ here) i r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hn.le)
  | false =>
    rw [show y = -log (tr.gap i s) from hy]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) hn.le)
    refine abs_close (Barrier.integrate hs (ends i) fun t ht => ?_)
    have h := air t ht
    obtain ⟨r, hr⟩ := h.nonempty i
    have rp := h.freq_pos i r hr
    refine ⟨h.cont i, h.gap_pos i, log (r / t), ?_,
      margins' t ht δ _ (freq' t ht _ _ h i r hr)⟩
    rw [exp_neg, exp_log (div_pos rp ht.1), inv_div, div_right_comm, div_self ht.1.ne', one_div]
    intro ε he
    filter_upwards [h.dini i r hr ε he] with u hu
    rw [← div_eq_inv_mul]
    exact hu

/-! ## Explicit proxy -/

lemma up_to {n : ℝ → ℕ} (hn : Tracks soon (fun s => (n s : ℝ)) speed) :
    ∃ C > 0, ∀ᶠ s in soon, ∀ m ≤ n s, |p.U m - Z w.cal scr (m * w.T)| ≤ C * coarse s := by
  obtain ⟨B, hb, hB⟩ := unO_nat (gain_proxy p.fw p.allow p.valid p.gains)
    (fun _ => one_pos.trans_le (totErr_one _))
  obtain ⟨D, hd, hD⟩ := unO (totErr_coarse hn) coarse_pos
  refine ⟨B*D, mul_pos hb hd, ?_⟩
  filter_upwards [hD] with s hs m hm
  rw [mul_assoc]
  exact (hB m).trans (mul_le_mul_of_nonneg_left
    ((totErr_mono hm).trans ((le_abs_self _).trans hs)) hb.le)

lemma u_base {n : ℝ → ℕ} (hn : Tracks soon (fun s => (n s : ℝ)) speed)
    (he : (fun s => n s * w.T - A f.d s) =O[soon] coarse) :
    (fun s => p.U (n s) - baseline f scr w s) =O[soon] coarse := by
  obtain ⟨B, _, hB⟩ := p.up_to hn
  have a : (fun s => p.U (n s) - Z w.cal scr (n s * w.T)) =O[soon] coarse :=
    makeO B (hB.mono fun _ hs => hs _ le_rfl)
  have b := ((rRunning p.fw p.allow p.valid.timed).lip_O (fun s => n s * w.T) (A f.d)).trans he
  exact (a.add b).congr_left fun _ => sub_add_sub_cancel ..

lemma seam_snap : (fun s => p.seam false s * w.T - A f.d s) =O[soon] coarse :=
  snap p.fw.d_pos p.valid.T_pos (p.twin.each false).sharp

lemma transit (B : ℝ) :
    ∃ C, ∀ᶠ s in soon, ∀ δ (tr : Trace), tr.Ends →
      (∀ t ∈ Ioc 0 s, p.Air B δ tr t) →
      TransitAt f scr w (p.τ false) p.U p.W δ tr C s := by
  let n s := ⌊A f.d s / w.T⌋₊
  have hn : Tracks soon (fun s => (n s : ℝ)) speed :=
    ((tracks_A p.fw.d_pos).div p.valid.T_pos).floor
  have he : (fun s => n s * w.T - A f.d s) =O[soon] coarse :=
    snap p.fw.d_pos p.valid.T_pos (self_sharp _)
  have diff : (fun s => (p.seam false s : ℝ) - n s) =O[soon] coarse := by
    refine ((p.seam_snap.sub he).const_mul_left w.T⁻¹).congr_left fun s => ?_
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← div_eq_inv_mul,
      mul_div_cancel_right₀ _ p.valid.T_pos.ne']
  obtain ⟨K, hk, hK⟩ := p.sharp B
  obtain ⟨L, hl, lip⟩ := p.lip
  obtain ⟨D, hd, diff⟩ := unO diff coarse_pos
  obtain ⟨F, hf, base⟩ := unO (p.u_base hn he) coarse_pos
  obtain ⟨G, hg, upto⟩ := p.up_to hn
  refine ⟨K + L*D + F + G, ?_⟩
  filter_upwards [hK, diff, base, upto, noise_pos, o_le noise_coarse coarse_pos]
    with s hs hdiff hb hu hp le δ tr end' air i y hy
  intro m
  have ys := hs δ tr end' air i y hy
  refine ⟨ys.trans (mul_le_mul_of_nonneg_right (by rarith [hl * hd, hf, hg]) hp.le), ?_⟩
  have atn : |y - p.stair δ (n s)| ≤ (K + L*D) * coarse s := by
    rw [add_mul, mul_assoc L]
    exact (abs_sub_le _ (p.ref δ s) _).trans (add_le_add
      (ys.trans (mul_le_mul_of_nonneg_left le hk.le))
      ((lip δ _ _).trans (mul_le_mul_of_nonneg_left hdiff hl.le)))
  change |y - (p.U (n s) + p.W m - p.U m)| ≤ _ at atn
  have got := hu m (clip_le δ (n s))
  rw [abs_le] at atn hb got ⊢
  exact ⟨by rarith [atn.1, hb.1, got.2], by rarith [atn.2, hb.2, got.1]⟩

theorem passage {depth scar sky obs}
    (depths : DepthLaw w scar depth) (data : FlightData w.T p.τ p.U p.W depth sky obs) :
    Passage f scr w scar p.τ sky obs p.U p.W depth := by
  refine ⟨p.gains, p.src_estimates.1, depths, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := data.uniform
    obtain ⟨C, hC⟩ := p.transit B
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_sooner hB] with s hs hok θ
    exact hs _ _ (data.ends θ) (fun t ht => hok t ht θ)
  · intro θ tr h
    obtain ⟨e, B, hB⟩ := data.watch θ tr h
    obtain ⟨C, hC⟩ := p.transit B
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_sooner hB] with s hs hok
    exact hs _ _ e hok

end Path

/-! ## Preparing for statistics -/

/-- Linear depth coefficient. -/
def Dials.charge (w : Dials) := w.chi * w.T

lemma Dials.Valid.charge_pos (hw : w.Valid f) : 0 < w.charge := mul_pos hw.chi_pos hw.T_pos

structure Focus (f : Firmware) (scr : Script) (w : Dials) (scar : Angle) where
  fw : f.Valid
  allow : f.Allows scr
  valid : w.Valid f
  depth : Angle → ℕ∞
  fee : ℕ → ℝ
  count : ℝ → ℕ
  center : ℝ → ℝ
  depths : DepthLaw w scar depth
  nonneg (n) : 0 ≤ fee n
  mono : Monotone fee
  meas : Measurable (fun θ => fee (depth θ).toNat)
  rate : Tendsto (fun n => fee n / n) atTop (𝓝 w.charge)
  peak : Tendsto (fun s => fee (count s) / speed s) soon (𝓝 (w.k f))
  accuracy : (center - baseline f scr w) =O[soon] coarse

variable {scar : Angle}

namespace Focus

variable (F : Focus f scr w scar)

/-- Charge at full depth (only relevant off scar). -/
def cost (θ : Angle) : ℝ := F.fee (F.depth θ).toNat

/-- Charge at maximal observable depth. -/
def cap (s : ℝ) : ℝ := F.fee (F.count s)

/-- Observable charge. -/
def bump (s : ℝ) (θ : Angle) := F.fee (clip (F.depth θ) (F.count s))

lemma cost_nonneg (θ) : 0 ≤ F.cost θ := F.nonneg _

lemma cap_nonneg (s) : 0 ≤ F.cap s := F.nonneg _

lemma bump_nonneg (s θ) : 0 ≤ F.bump s θ := F.nonneg _

lemma capped (s θ) : F.bump s θ ≤ F.cap s := F.mono (clip_le ..)

lemma scar_eq (s) : F.bump s scar = F.cap s := by
  rw [bump, (F.depths.top_iff _).mpr rfl, clip_full le_top]
  rfl

lemma ordinary_eq {θ} (hne : θ ≠ scar) (s) : F.bump s θ = min (F.cost θ) (F.cap s) := by
  rw [bump, cost, cap, ← F.mono.map_min]
  have h : (↑(F.depth θ).toNat : ℕ∞) = F.depth θ :=
    ENat.natCast_toNat (mt (F.depths.top_iff θ).mp hne)
  congr 1
  apply ENat.natCast_inj.mp
  have hm : Monotone (fun n : ℕ => (n : ℕ∞)) := fun _ _ le => ENat.natCast_le_natCast.mpr le
  rw [clip_val]
  refine Eq.trans ?_ (hm.map_min).symm
  exact congrArg (fun d => min d (F.count s : ℕ∞)) h.symm

lemma bump_cost {θ} (hne : θ ≠ scar) (s) : F.bump s θ ≤ F.cost θ :=
  (F.ordinary_eq hne s).le.trans (min_le_left ..)

structure Predicts (tr : Trace) (θ : Angle) (C s : ℝ) : Prop where
  valid : tr.ValidAt s
  error (i) : ∀ y ∈ tr.Y i s, |y - (F.center s + F.bump s θ)| ≤ C * noise s

structure Models (sky : Angle → Trace) (obs : Angle → Set Trace) : Prop where
  sky : ∃ C > 0, ∀ᶠ s in soon, ∀ θ, F.Predicts (sky θ) θ C s
  watch (θ) : ∀ tr ∈ obs θ, ∃ C > 0, ∀ᶠ s in soon, F.Predicts tr θ C s

end Focus

lemma DepthLaw.measurable_part {depth} (h : DepthLaw w scar depth) {N}
    (hN : ∀ n ≥ N, IsClosed (deep depth n)) :
    Measurable (fun θ => max N (depth θ).toNat) := by
  apply measurable_of_Ioi
  intro k
  by_cases hk : k < N
  · have eq : (fun θ => max N (depth θ).toNat) ⁻¹' Ioi k = univ :=
      eq_univ_of_forall fun _ => lt_max_of_lt_left hk
    rw [eq]
    exact MeasurableSet.univ
  have eq : (fun θ => max N (depth θ).toNat) ⁻¹' Ioi k = deep depth k \ {scar} := by
    ext θ
    rw [mem_preimage, mem_Ioi, lt_max_iff, or_iff_right hk, Set.mem_sdiff, mem_singleton_iff,
      ← h.top_iff, deep, mem_ofPred]
    cases depth θ with
    | top => simp
    | coe n => simp
  rw [eq]
  exact (hN k (le_of_not_gt hk)).measurableSet.diff (measurableSet_singleton _)

lemma delta_rate {u : ℕ → ℝ} {a} (h : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 a)) :
    Tendsto (fun n => u n / n) atTop (𝓝 a) := by
  have main := h.cesaro
  have c : Tendsto (fun n : ℕ => u 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := main.add c
  rw [add_zero] at v
  refine v.congr fun n => ?_
  rw [Finset.sum_range_sub, ← div_eq_inv_mul, ← add_div, sub_add_cancel]

namespace Path

variable (p : Path f scr w)

lemma make_fee {depth} (depths : DepthLaw w scar depth) :
    ∃ fee : ℕ → ℝ, (∀ n, 0 ≤ fee n) ∧ Monotone fee ∧
      Measurable (fun θ => fee (depth θ).toNat) ∧
      Tendsto (fun n => fee n / n) atTop (𝓝 w.charge) ∧
      ∃ C, ∀ n, |(p.W n - p.U n) - fee n| ≤ C := by
  let raw n := p.W n - p.U n
  have step : Tendsto (fun n => raw (n+1) - raw n) atTop (𝓝 w.charge) := by
    have h := p.gains.sink.sub p.src_estimates.1
    rw [sub_zero] at h
    exact h.congr fun n => by unfold raw; rarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((step.eventually (lt_mem_nhds p.valid.charge_pos)).and depths.closed)
  have mono {m n} (hm : N ≤ m) (hmn : m ≤ n) : raw m ≤ raw n := by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact ih.trans (sub_pos.mp (hN _ (hm.trans h)).1).le
  let fee n := raw (max N n) - raw N
  refine ⟨fee, fun n => sub_nonneg.mpr (mono le_rfl (le_max_left ..)),
    fun _ _ h => sub_le_sub (mono (le_max_left ..) (max_le_max le_rfl h)) le_rfl,
    (measurable_of_countable (fun k => raw k - raw N)).comp
      (depths.measurable_part (fun n hn => (hN n hn).2)),
    delta_rate ?_, ?_⟩
  · refine step.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold fee
    rw [max_eq_right hn, max_eq_right (hn.trans (Nat.le_succ _))]
    rarith
  · have gap : Tendsto (fun n => raw n - fee n) atTop (𝓝 (raw N)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      unfold fee
      rw [max_eq_right hn, sub_sub_cancel]
    obtain ⟨C, hC⟩ := gap.abs.bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩

lemma peak {fee : ℕ → ℝ} (rate : Tendsto (fun n => fee n / n) atTop (𝓝 w.charge)) :
    Tendsto (fun s => fee (p.seam false s) / speed s) soon (𝓝 (w.k f)) := by
  have err := (p.seam_snap.trans_isLittleO coarse_speed).tendsto_div_nhds_zero
  have ratio : Tendsto (fun s => p.seam false s * w.T / speed s) soon (𝓝 (1 / f.d)) := by
    have lim := err.add_const (1 / f.d)
    rw [zero_add] at lim
    refine lim.congr' ?_
    filter_upwards [speed_pos] with s hs
    rw [sub_div, A, div_right_comm (speed s), div_self hs.ne', sub_add_cancel]
  have lim := ((rate.comp (p.counts false).nat).mul ratio).div_const w.T
  have ht := p.valid.T_pos
  have eq : w.charge * (1 / f.d) / w.T = w.k f := by
    rw [Dials.charge, mul_right_comm, mul_div_cancel_right₀ _ ht.ne', ← div_eq_mul_one_div]
    rfl
  rw [eq] at lim
  refine lim.congr' ?_
  filter_upwards [(p.counts false).pos] with s hs
  rw [Function.comp_apply]
  field_simp

theorem focus {depth sky obs}
    (depths : DepthLaw w scar depth) (data : FlightData w.T p.τ p.U p.W depth sky obs) :
    ∃ F : Focus f scr w scar, F.Models sky obs := by
  obtain ⟨fee, pos, mono, meas, rate, C, close⟩ := p.make_fee depths
  let F : Focus f scr w scar :=
    ⟨p.fw, p.allow, p.valid, depth, fee, p.seam false, p.U ∘ p.seam false,
      depths, pos, mono, meas, rate, p.peak rate, p.u_base (p.counts false) p.seam_snap⟩
  have link B : ∃ K > 0, ∀ᶠ s in soon, ∀ θ (tr : Trace), tr.Ends →
      (∀ t ∈ Ioc 0 s, p.Air B (depth θ) tr t) → F.Predicts tr θ K s := by
    obtain ⟨D, hd, hD⟩ := p.sharp B
    refine ⟨D+1, add_pos hd one_pos, ?_⟩
    filter_upwards [hD, soon_pos, noise_top.eventually (eventually_ge_atTop C)]
      with s hs hp hC θ tr ends air
    refine ⟨(air s ⟨hp, le_rfl⟩).toValidAt, fun i y hy => ?_⟩
    rw [add_mul, one_mul]
    refine (abs_sub_le _ (p.ref (depth θ) s) _).trans (add_le_add (hs _ _ ends air i y hy) ?_)
    let m := clip (depth θ) (p.seam false s)
    change |F.center s + p.W m - p.U m - (F.center s + fee m)| ≤ _
    rw [add_sub_assoc, add_sub_add_left_eq_sub]
    exact (close m).trans hC
  refine ⟨F, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := data.uniform
    obtain ⟨K, hk, hK⟩ := link B
    refine ⟨K, hk, ?_⟩
    filter_upwards [hK, eventually_sooner hB] with s hs hok θ
    exact hs θ _ (data.ends θ) (fun t ht => hok t ht θ)
  · intro θ tr h
    obtain ⟨ends, B, hB⟩ := data.watch θ tr h
    obtain ⟨K, hk, hK⟩ := link B
    refine ⟨K, hk, ?_⟩
    filter_upwards [hK, eventually_sooner hB] with s hs hok
    exact hs θ tr ends hok

end Path

/-! ## Fixed receivers -/

lemma noise_typical : noise =o[soon] typical := noise_coarse.trans coarse_typical

lemma typical_mid : Midscale typical := ⟨typical_pos, noise_typical, typical_speed⟩

lemma noise_speed : noise =o[soon] speed := noise_typical.trans typical_speed

namespace Focus

variable (F : Focus f scr w scar)

include F in
lemma base : BaselineLaw f scr w := baselineLaw F.fw F.allow F.valid

lemma center_tracks : Tracks soon F.center typical := by
  have h : Tracks soon (baseline f scr w) typical :=
    ⟨grows_of_O F.base.size.2 typical_top F.base.pos, typical_top, F.base.size⟩
  exact h.equiv (F.accuracy.trans_isLittleO
    (coarse_typical.trans_isTheta h.symm.theta)).isEquivalent

lemma shifted_top (C : ℝ) :
    Tendsto (fun s => F.center s - C * noise s) soon atTop := by
  have err := (noise_typical.trans_isTheta F.center_tracks.symm.theta).const_mul_left C
  have eq : (fun s => F.center s - C * noise s) ~[soon] F.center := by
    simp_rw [sub_eq_add_neg, add_comm (F.center _)]
    exact err.neg_left.add_isEquivalent .refl
  exact (F.center_tracks.equiv eq).left

lemma center_small : F.center =o[soon] speed :=
  F.center_tracks.theta.trans_isLittleO typical_speed

lemma upper_total (C : ℝ) :
    Tendsto (fun s => (F.center s + F.cap s + C * noise s) / speed s) soon (𝓝 (w.k f)) := by
  have a := F.center_small.tendsto_div_nhds_zero
  have b := (noise_speed.const_mul_left C).tendsto_div_nhds_zero
  have lim := (a.add F.peak).add b
  rw [zero_add, add_zero] at lim
  simp_rw [add_div]
  exact lim

lemma typical_of {y} (hy : (y - F.center) =O[soon] noise) :
    TypicalLaw f scr w y :=
  Playback.typicalLaw F.fw F.allow F.valid (((hy.trans noise_coarse.isBigO).add F.accuracy).congr_left
    fun _ => sub_add_sub_cancel ..)

lemma small_of {y} (hy : (y - F.center) =O[soon] noise) :
    y =o[soon] speed :=
  ((hy.trans_isLittleO noise_speed).add F.center_small).congr_left fun _ => sub_add_cancel ..

lemma amortize {θ} (hne : θ ≠ scar) (C : ℝ) :
    ∀ᶠ s in soon, ∀ y, |y - (F.center s + F.bump s θ)| ≤ C * noise s →
      |y - F.center s| ≤ (C + 1) * noise s := by
  filter_upwards [noise_top.eventually (eventually_ge_atTop (F.cost θ))] with s hs y h
  rw [add_mul, one_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  rw [add_sub_cancel_left, abs_of_nonneg (F.bump_nonneg ..)]
  exact (F.bump_cost hne s).trans hs

lemma gap_small (C : ℝ) (i : Bool) {ε} (hε : 0 < ε) :
    ∀ᶠ s in soon, ∀ tr θ, F.Predicts tr θ C s → tr.gap i s < ε := by
  filter_upwards [(F.shifted_top C).eventually (eventually_gt_atTop (-log ε))]
    with s hs tr θ h
  have hy := h.error (i, false) (-log (tr.gap i s)) rfl
  apply (log_lt_log_iff (h.valid.gap_pos i) hε).mp
  rarith [hs, (abs_le.mp hy).1, F.bump_nonneg s θ]

lemma freq_small (C : ℝ) (i : Bool) {ε} (hε : 0 < ε) :
    ∀ᶠ s in soon, ∀ tr θ, F.Predicts tr θ C s → ∀ r ∈ tr.freq i s, r < ε := by
  have k : Tendsto (fun s => (log ε + speed s) / speed s) soon (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := log ε)).div_atTop tendsto_speed).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [speed_pos] with s hs
    rw [add_div, div_self hs.ne']
  filter_upwards [(F.upper_total C).eventually_lt k F.valid.k_range.2, speed_pos, soon_pos]
    with s hs hp hsp tr θ h r hr
  have rp := h.valid.freq_pos i r hr
  have hy := h.error (i, true) (log (r / s))
    (show log (r / s) ∈ (fun t => log (t / s)) '' _ from ⟨r, hr, rfl⟩)
  rw [log_div rp.ne' hsp.ne'] at hy
  apply (log_lt_log_iff rp hε).mp
  have gap := (div_lt_div_iff_of_pos_right hp).mp hs
  rw [speed] at gap
  rarith [gap, (abs_le.mp hy).2, F.capped s θ]

theorem fixed {tr θ C} (h : ∀ᶠ s in soon, F.Predicts tr θ C s) :
    FixedLaw f scr w scar θ tr where
  valid := h.mono fun _ hs => hs.valid
  ends i := by
    apply tendsto_order.2
    refine ⟨fun _ ha => h.mono fun _ hs => ha.trans (hs.valid.gap_pos i), ?_⟩
    intro ε hε
    filter_upwards [h, F.gap_small C i hε] with s hs he
    exact he tr θ hs
  redshift i ε hε := by
    filter_upwards [h, F.freq_small C i hε] with s hs he
    exact he tr θ hs
  exceptional i y he hy := by
    subst θ
    have both : ∀ᶠ s in soon, y s / speed s ∈
        Icc ((F.center s + F.cap s + -C * noise s) / speed s)
            ((F.center s + F.cap s + C * noise s) / speed s) := by
      filter_upwards [h, hy, speed_pos] with s hs here hp
      have w := hs.error i (y s) here
      rw [F.scar_eq, abs_le] at w
      exact ⟨div_le_div_of_nonneg_right (by rarith [w.1]) hp.le,
        div_le_div_of_nonneg_right (by rarith [w.2]) hp.le⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (F.upper_total _) (F.upper_total _)
      (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  ordinary i y he hy := by
    have err : (y - F.center) =O[soon] noise := by
      apply makeO (C+1)
      filter_upwards [h, hy, F.amortize he C] with s hs here ha
      exact ha _ (hs.error i (y s) here)
    exact ⟨(F.small_of err).tendsto_div_nhds_zero, F.typical_of err⟩

end Focus

lemma FlightData.surveys {T τ U W depth} {sky : Angle → Trace} {obs}
    (data : FlightData T τ U W depth sky obs) :
    ∃ y, ∀ μ, Surveys sky μ y := by
  have obs' : ∀ᶠ s in soon, ∀ c : Channel, ∃ x, Measurable x ∧ ∀ θ, x θ ∈ (sky θ).Y c s := by
    rw [eventually_all]
    rintro ⟨i, b⟩
    filter_upwards [data.measured i] with s hs
    cases b with
    | false => exact ⟨_, hs.1.log.neg, fun _ => rfl⟩
    | true =>
      obtain ⟨x, hx, he⟩ := hs.2
      refine ⟨_, (hx.div_const s).log, fun θ => ?_⟩
      change _ ∈ (fun t => log (t / s)) '' _
      exact ⟨x θ, he θ, rfl⟩
  obtain ⟨S, hS, h⟩ := eventually_iff_exists_mem.mp obs'
  choose! x hx he using h
  refine ⟨fun s θ c => x s c θ, fun μ => ?_⟩
  filter_upwards [hS] with s hs
  exact ⟨(measurable_pi_iff.mpr (hx s hs)).aemeasurable, fun θ c => he s hs c θ⟩

/-- Absorb fixed constants in exponential slack. -/
lemma absorb {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * exp (n * a) ≤ exp (n * b) := by
  have t := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h))
  filter_upwards [t.eventually (eventually_ge_atTop c)] with n hn
  rw [Function.comp_apply, mul_sub, exp_sub, le_div_iff₀ (exp_pos _)] at hn
  exact hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
