module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceScript
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart

/-! # Daylight -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Beacon

set_option autoImplicit false

noncomputable section

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## Window bounds

Uniform physical estimates in one of the chambers. Use a normalized window
all the way to the tip; no summability needed for the bounds here.
-/

open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.World SmoothBranching.Emitter SmoothBranching.Slope

public lemma k_win {L : ℝ} (hL : L ≠ 0) (g : MatField) (a : ℝ) (p : V 4) :
    Coord.K (Coord.window g a L) p = L ^ 4 * Coord.K g (tx a 0 + p) := by
  have h := congrArg Complex.re (Lift.pair_window (g := g) a _ hL p)
  rw [Complex.smul_re] at h
  exact h

public lemma k_flat {G : Lor (flat 4)} (x : V 4) : G.kretsch x = Coord.K G.mat x := by
  rw [Lor.kretsch, Mfd.riemann_flat]
  rfl

public lemma k_limit {ι : Type} {u : Filter ι} {f : ι → MatField} {g : MatField} {x : V 4}
    (h : TendsCAt 2 u f g x) (hd : (g x).det ≠ 0) {p : ι → V 4} (hp : Tendsto p u (𝓝 x)) :
    Tendsto (fun i => Coord.K (f i) (p i)) u (𝓝 (Coord.K g x)) :=
  Curvature.tends_k hd (h.tendsto_apply hp) ((h.riemann (k := 0) (by decide) hd).tendsto_apply hp)

-- Bounded cost of pure elapsed time, first on the velocity sphere.

lemma proper_unit {u : Ultrafilter ℝ} (hu : Tendsto id (u : Filter ℝ) atTop)
    {f : ℝ → Mat 4 4} {g : Mat 4 4} (hf : Tendsto f u (𝓝 g)) (hg : SpacelikeTime g) :
    ∀ᶠ c in u, ∀ v, ‖v‖ = 1 → bil (f c) v v ≤ 0 → √(-bil (f c) v v) ≤ c * |v 0| := by
  refine ev_all fun v => Ultrafilter.eventually_imp.mpr fun hv =>
    Ultrafilter.eventually_imp.mpr fun ht => ?_
  obtain ⟨w, hw, h⟩ := compact_lim (isCompact_sphere 0 1)
    (hv.mono fun c hc => mem_sphere_zero_iff_norm.mpr hc)
  have h0 : w 0 ≠ 0 := by
    intro hz
    have := hg _ (le_of_tendsto (hf.bil h h) ht) hz
    simp [this] at hw
  have hs := hu.inv_tendsto_atTop.mul (hf.bil h h).neg.sqrt
  rw [zero_mul] at hs
  filter_upwards [hu.eventually (eventually_gt_atTop 0),
    hs.eventually_lt (tendsto_pi_nhds.mp h 0).abs (abs_pos.mpr h0)] with c hc hb
  exact (inv_mul_le_iff₀ hc).mp hb.le

lemma proper {u : Ultrafilter ℝ} (hu : Tendsto id (u : Filter ℝ) atTop)
    {f : ℝ → Mat 4 4} {g : Mat 4 4} (hf : Tendsto f u (𝓝 g)) (hg : SpacelikeTime g) :
    ∀ᶠ c in u, ∀ v, bil (f c) v v ≤ 0 → √(-bil (f c) v v) ≤ c * |v 0| := by
  filter_upwards [proper_unit hu hf hg] with c hc v hv
  rcases eq_or_ne v 0 with rfl | hn
  · simp [bil]
  obtain ⟨r, hr, he⟩ := exists_pos_smul_unit hn
  specialize hc _ he (bil_smul_nonpos hv r)
  rwa [bil_smul_smul, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
    Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, mul_left_comm c r,
    mul_le_mul_iff_right₀ hr] at hc

-- Compact-window bounds including the shallow end.

lemma measures {K : Set (V 4)} (hk : IsCompact K) {G : ℕ → MatField} {g : MatField}
    (hr : ∀ n p, p ∈ K → ContDiffAt ℝ 2 (G n) p ∧ Sliced (G n p))
    (ht : ∀ p ∈ K, TendsCAt 2 atTop G g p ∧ (g p).det ≠ 0 ∧ SpacelikeTime (g p)) :
    ∃ C > 0, ∀ n p, p ∈ K →
      |Coord.K (G n) p| ≤ C ∧
      ∀ v, bil (G n p) v v ≤ 0 → √(-bil (G n p) v v) ≤ C * |v 0| := by
  refine Eventually.exists ((eventually_gt_atTop 0).and ?_)
  refine ev_ultra fun u hu => ev_all fun n => ev_all fun p =>
    Ultrafilter.eventually_imp.mpr fun hp => ?_
  obtain ⟨x, hx, hx'⟩ := compact_lim hk hp
  have hc := tendsto_id.mono_left hu
  have lim : ∃ f, TendsCAt 2 u (G ∘ n) f x ∧ (f x).det ≠ 0 ∧ SpacelikeTime (f x) := by
    rcases (u.map n).le_cofinite_or_eq_pure with hn | ⟨m, hm⟩
    · rw [Nat.cofinite_eq_atTop] at hn
      exact ⟨g, (ht _ hx).1.reindex hn, (ht _ hx).2⟩
    · have he : ∀ᶠ c in u, n c = m := by
        change ∀ᶠ k in u.map n, k = m
        rw [hm]
        exact eventually_pure.mpr rfl

      obtain ⟨hd, hs⟩ := hr m _ hx
      refine ⟨G m, hd.tendsCAt.congr ?_ .rfl, hs.det_ne, hs.spacelikeTime⟩
      exact (tendsto_fst.eventually he).mono fun q h => congrArg (G · q.2) h.symm
  obtain ⟨f, hf, hd, hs⟩ := lim
  refine Eventually.and ?_ (proper hc (hf.tendsto_apply hx') hs)
  obtain ⟨b, hb⟩ := exists_gt |Coord.K f x|
  filter_upwards [(k_limit hf hd hx').abs.eventually (ge_mem_nhds hb),
    hc.eventually (eventually_ge_atTop b)] with c hl hr
  exact le_trans hl hr

/-- Window weather gives curvature and duration estimates. `σ` will be +1
or −1 according as we're in I or E. -/
structure Bounds (σ ρ : ℝ) (D : Set (V 3)) (g : MatField) : Prop where
  range : ∃ C : ℝ, ∀ t ≥ 0, ∀ x ∈ D,
    Real.log (1 + |Coord.K g (tx (σ*t) x)|) ≤ 4 * ρ * t + C
  speed : ∃ C > 0, ∀ t ≥ 0, ∀ x ∈ D, ∀ w, bil (g (tx (σ*t) x)) w w ≤ 0 →
    √(-bil (g (tx (σ*t) x)) w w) ≤ C * Real.exp (-ρ * t) * |w 0|

lemma stride {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    ∃ n : ℕ, ∃ u ∈ Icc 0 T, t = n * T + u := by
  refine ⟨⌊t/T⌋₊, t - _ , ⟨?_, ?_⟩, (add_sub_cancel ..).symm⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (by positivity)))
  · have := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
    rw [add_mul, one_mul] at this
    exact sub_le_iff_le_add'.mpr this.le

variable {σ ρ T A : ℝ} {D : Set (V 3)} {g f : MatField} {L : ℕ → ℝ}

lemma price_log (hr : 0 < ρ) (ha : 0 < A) {C : ℝ}
    {p : V 4} {s : ℝ} (hs : 0 ≤ s)
    (hk : |(A * Real.exp (-ρ * s)) ^ 4 * Coord.K g p| ≤ C) :
    Real.log (1 + |Coord.K g p|) ≤ 4 * ρ * s +
      (Real.log (A ^ 4 + C) - 4 * Real.log A) := by
  have h : (A * Real.exp (-ρ * s)) ^ 4 * (1 + |Coord.K g p|) ≤ A ^ 4 + C := by
    rw [mul_add, mul_one]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (A * Real.exp (-ρ * s)) ^ 4)] at hk
    have e := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hs)
    exact add_le_add (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right ha.le e) _) hk
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul ha.ne' (by positivity), Real.log_exp] at e
  norm_num only [Nat.cast_ofNat] at e
  linear_combination e

lemma bounds (hD : IsCompact D) (hT : 0 < T) (hr : 0 < ρ) (ha : 0 < A)
    (hL : ∀ n, L n = A * Real.exp (-ρ * (n*T)))
    (hg : ∀ t ≥ 0, ∀ x ∈ D, ContDiffAt ℝ 2 g (tx (σ*t) x) ∧ Sliced (g (tx (σ*t) x)))
    (ht : ∀ t ∈ Icc 0 T, ∀ x ∈ D,
      TendsCAt 2 atTop (fun n : ℕ => Coord.window g (σ*(n*T)) (L n)) f (tx (σ*t) x) ∧
        (f (tx (σ*t) x)).det ≠ 0 ∧ SpacelikeTime (f (tx (σ*t) x))) :
    Bounds σ ρ D g := by
  let K := (fun q : ℝ × V 3 => tx (σ*q.1) q.2) '' (Icc 0 T ×ˢ D)
  have hk : IsCompact K := (isCompact_Icc.prod hD).image ((txCLE 3).continuous.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  let G (n : ℕ) := Coord.window g (σ*(n*T)) (L n)
  have hp (n) : 0 < L n := by rw [hL]; positivity
  have plus (n : ℕ) (u : ℝ) (x : V 3) :
      tx (σ*(n*T)) 0 + tx (σ*u) x = tx (σ*(n*T+u)) x := by
    rw [← tx_add, zero_add, mul_add]
  have mem {u x} (hu : u ∈ Icc 0 T) (hx : x ∈ D) : tx (σ*u) x ∈ K :=
    ⟨(u,x), ⟨hu, hx⟩, rfl⟩
  have regular (n : ℕ) (p) (hm : p ∈ K) : ContDiffAt ℝ 2 (G n) p ∧ Sliced (G n p) := by
    obtain ⟨⟨u, x⟩, ⟨hu, hx⟩, rfl⟩ := hm
    have h0 := show 0 ≤ u from hu.1
    have h := hg (n*T+u) (by positivity) x hx
    rw [← plus] at h
    exact ⟨(contDiffAt_const (c := (L n ^ 2)⁻¹)).smul (h.1.comp _ (contDiffAt_const.add contDiffAt_id)),
      h.2.smul (inv_pos.mpr (pow_pos (hp _) _))⟩
  obtain ⟨C, hc, hb⟩ := measures hk regular (g := f) (by
    rintro _ ⟨⟨u,x⟩, ⟨hu,hx⟩, rfl⟩; exact ht u hu x hx)
  constructor
  · refine ⟨Real.log (A ^ 4 + C) - 4 * Real.log A, fun t h0 x hx => ?_⟩
    obtain ⟨n, u, hu, rfl⟩ := stride hT h0
    have b := (hb n _ (mem hu hx)).1
    unfold G at b
    rw [k_win (hp n).ne', plus, hL] at b
    exact (price_log hr ha (by positivity) b).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu.1) (by positivity)) _)
  · refine ⟨A * Real.exp (ρ * T) * C, by positivity, fun t h0 x hx w hw => ?_⟩
    obtain ⟨n, u, hu, rfl⟩ := stride hT h0
    have b := (hb n _ (mem hu hx)).2 w
    unfold G at b
    rw [Coord.window, plus, smul_bil] at b
    specialize b (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw)
    rw [← mul_neg, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (hp n).le,
      inv_mul_le_iff₀ (hp n)] at b
    have h : L n ≤ A * Real.exp (ρ * T) * Real.exp (-ρ * (n*T+u)) := by
      rw [hL, mul_assoc, ← Real.exp_add, mul_le_mul_iff_right₀ ha, Real.exp_le_exp]
      linear_combination ρ * hu.2
    exact b.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))

/-! ## Application to both chambers -/

variable {c : Core}

namespace Setup

variable (h : Setup ρ c)
include h

lemma i : Bounds 1 ρ disk c.gi := by
  obtain ⟨s, hs⟩ := h.spec
  obtain ⟨A, ha, hl⟩ := hs.scale_exact
  refine bounds hs.compact hs.period h.pos ha hl ?_ (f := s.g) ?_
  · intro t ht x hx
    rw [one_mul]
    have h := h.reg (tx t x) ⟨ht, (sp_tx t x).symm ▸ hx⟩
    exact ⟨h.1, h.2.self_of_nhds⟩
  · intro t ht x hx
    have hu := Icc_subset_uIcc ht
    have he := hs.conv t hu x hx
    simp only [one_mul]
    exact ⟨he.tends, he.metric.det_ne, hs.temporal t hu x hx⟩

lemma e : Bounds (-1) ρ annulus c.ge := by
  obtain ⟨f, r, hv⟩ := h.market.view
  refine bounds isCompact_annulus h.market.pos h.pos one_pos
    (L := unit ρ c) (f := f) ?_ ?_ ?_
  · intro n; rw [unit, seam, one_mul, neg_mul, mul_neg]
  · intro t ht x hx
    rw [neg_one_mul]
    have h := h.market.reg (tx (-t) x) (neg_nonpos.mpr ht)
    exact ⟨h.1, h.2.self_of_nhds⟩
  · intro t _ x hx
    simp only [neg_one_mul]
    have hm : sp (tx (-t) x) ∈ annulus := by rwa [sp_tx]
    exact ⟨hv.metric _ hm, (hv.sliced _ hm).det_ne, (hv.sliced _ hm).spacelikeTime⟩

public lemma range : RangeBound c ρ := by
  constructor
  · obtain ⟨C, hb⟩ := h.i.range
    refine ⟨C, fun p hp => ?_⟩
    specialize hb _ hp.1 _ hp.2
    rw [one_mul, tx_sp] at hb
    rw [k_flat]
    exact hb
  · obtain ⟨C, hb⟩ := h.e.range
    refine ⟨C, fun p hp => ?_⟩
    specialize hb _ (neg_nonneg.mpr hp.1) _ hp.2
    rw [neg_one_mul, neg_neg, tx_sp] at hb
    rw [k_flat]
    exact hb

public lemma steep : Steep c := by
  obtain ⟨C, hc, hb⟩ := h.i.speed
  have hr := h.pos
  refine ⟨fun p => -(C / ρ) * Real.exp (-ρ * p 0), fun p hp => ⟨?_, ?_, fun w hw => ?_⟩⟩
  · dsimp only
    rw [neg_mul, neg_nonpos]; positivity
  · exact contDiffAt_const.mul
      (contDiffAt_const.mul (contDiff_apply _ _ _).contDiffAt).exp
  · specialize hb _ hp.1 _ hp.2 w
    have hw0 := (h.reg _ hp).2.self_of_nhds.causal_nonneg hw
    rw [one_mul, tx_sp, abs_of_nonneg hw0] at hb
    rw [(((hasFDerivAt_apply 0 p).const_mul (-ρ)).exp.const_mul _).fderiv]
    refine (hb hw.1).trans_eq ?_
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp

public lemma fast : 2 < 4 * ρ / c.decay := by
  obtain ⟨s, hs⟩ := h.spec
  change 2 < 4 * ρ / (profile c).d
  rw [lt_div_iff₀ hs.d_pos, ← mul_lt_mul_iff_left₀ hs.period]
  have b := Real.log_lt_log (by positivity) hs.blow
  rw [Real.log_pow, Real.log_exp, (div_eq_iff hs.period.ne').mp hs.d_eq] at b
  norm_num only [Nat.cast_ofNat] at b
  linear_combination 2 * b

end Setup

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Beacon
