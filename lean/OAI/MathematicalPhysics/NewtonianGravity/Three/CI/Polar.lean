module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Projection
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Signal calibration and polar filtering (§CI.1–3)

Derive bounds on the calibration coefficients of the measurement
problem. Yaw and duration of comparison are nonvanishing, as are the
positive extreme amplitudes in the differentiated signal: there can
be no cancellation of the part due to the drift tide. See (CI1).

Also, all sensor readings have appreciable variation in the
spin variable.

We work over the normalized base, with Hamiltonian evolution
for the actual drift and an (α-dependent) geometric calibration
coefficient. Combine the extreme charge expansion with filter
cancellation to isolate the desired moment/derivative.

The main result here is the filter up to cutoff. We can specialize
to any evaluation slice on which q is indeed small.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI
open Filter Asymptotics Cal AGerm
open scoped FastNormed FastBox FastBoxCLM FastCore
set_option maxSynthPendingDepth 3

variable {ι : Type} {l : Filter ι}

/-! ## Non-vanishing on the Alpha germs -/

section
variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]

/-- A lower bound with good analytic behavior: there is a weight at
least as large, giving both upper and lower bounds in germs.
Use this to control the cost of inversion. -/
def Strength (s : Scale l) (p : ℝ) (a : AlphaGerm l K) : Prop :=
  ∃ w, s.w p =O[l] w ∧ GEst w a ∧ ∀ x, w =O[l] (fun i => a.rep i x)

namespace Strength

variable {s : Scale l} {p q : ℝ} {a b : AlphaGerm l K}

private theorem reference {f} (hf : a.Rep f) {w : ι → ℝ}
    (hw : s.w p =O[l] w) (ha : GEst w a)
    (hl : ∀ x, w =O[l] (fun i => f i x))
    (hc : Close w (b - a)) :
    Strength s p b := by
  refine ⟨w, hw, sub_add_cancel b a ▸ hc.bound.add ha, fun x => ?_⟩
  have e : (fun i => b.rep i x) ~[l] (fun i => f i x) :=
    ((Close.rep_iff (b.rep_ok.sub hf)).mp hc x (Set.mem_univ x)).2.trans_isBigO (hl x)
  exact (hl x).trans e.symm.isBigO

private theorem of_rep {f} (hf : a.Rep f)
    {w : ι → ℝ} (hw : s.w p =O[l] w) (ha : GEst w a)
    (hl : ∀ x, w =O[l] (fun i => f i x)) :
    Strength s p a :=
  reference hf hw ha hl (by rw [sub_self]; exact Close.zero)

theorem mono (ha : Strength s p a) (h : q ≤ p) : Strength s q a :=
  let ⟨_, hw, hf⟩ := ha
  ⟨_, (s.big h).trans hw, hf⟩

theorem mul (ha : Strength s p a) (hb : Strength s q b) :
    Strength s (p + q) (a * b) := by
  obtain ⟨wa, w, a1, a2⟩ := ha
  obtain ⟨wb, v, b1, b2⟩ := hb
  exact of_rep (a.rep_ok.mul b.rep_ok) (s.w_add p q ▸ w.mul v)
    (a1.mul b1) (fun x => (a2 x).mul (b2 x))

theorem ofReal {a : AlphaGerm l ℝ} (ha : Strength s p a) :
    Strength s p (ofReal a) := by
  obtain ⟨_, w, a1, a2⟩ := ha
  refine of_rep a.rep_ok.ofReal w a1.ofReal (fun x => ?_)
  rw [← isBigO_norm_right, show (fun i => ‖(a.rep i x : ℂ)‖) =
    fun i => ‖a.rep i x‖ from funext (fun _ => Complex.norm_real _),
    isBigO_norm_right]
  exact a2 x

theorem perturb (ha : Strength s p a) (hh : Est s q (b - a)) (h : q < p) :
    Strength s p b :=
  let ⟨_, hw, h1, h2⟩ := ha
  reference a.rep_ok hw h1 h2 (Close.of_small hh ((s.little h).trans_isBigO hw))

theorem fitted {c : ι → K} {w : ι → ℝ} (hc : s.w p =O[l] c)
    (hh : Close w (b - const c)) (hw : w =O[l] c) :
    Strength s p b :=
  reference (const_rep c) hc.norm_right (.const (isBigO_refl c l).norm_right)
    (fun _ => (isBigO_refl c l).norm_left) (hh.mono hw.norm_right)

theorem const {c : ι → K} (hc : s.w p =O[l] c) :
    Strength s p (const c) :=
  of_rep (const_rep c) hc.norm_right (.const (isBigO_refl c l).norm_right)
    (fun _ => (isBigO_refl c l).norm_left)

theorem fixed (s : Scale l) {c : K} (hc : c ≠ 0) :
    Strength s 0 (AGerm.const (fun _ => c)) :=
  const (by rw [s.w_zero]; exact isBigO_const_const 1 hc l)

theorem nz (ha : Strength s p a) :
    ∀ᶠ x in (ADom.local l Set.univ).filter, a.rep x.1 x.2 ≠ 0 := by
  obtain ⟨w, hw, h, h'⟩ := ha
  refine ADom.eventually_local.mpr fun x hx => ?_
  have hq := (h x hx).littleO
  change _ =o[near _ _ (fun _ => 1)] _ at hq
  rw [near_const] at hq
  have e : (fun y => a.rep y.1 y.2) ~[l ×ˢ nhds x] (fun y => a.rep y.1 x) :=
    hq.trans_isBigO ((h' x).comp_tendsto tendsto_fst)
  exact (((hw.trans (h' x)).comp_tendsto tendsto_fst).trans
    e.symm.isBigO).eq_zero_imp.mono fun _ H h0 => (s.w_pos p _).ne' (H h0)

/-- Invert after dividing by center value, using a fixed analytic
function at 1. -/
theorem inv [CompleteSpace K] (ha : Strength s p a) (x : Alpha) :
    AEst l (fun _ => x) 1 (fun i y => (a.rep i y)⁻¹) (s.w (-p)) := by
  obtain ⟨w, hw, h, h'⟩ := ha
  have hx := h x (Set.mem_univ x)
  let c i := a.rep i x
  have hn : ∀ᶠ i in l, c i ≠ 0 :=
    (hw.trans (h' x)).eq_zero_imp.mono fun _ H h0 => (s.w_pos p _).ne' (H h0)
  let u i y := (c i)⁻¹ * a.rep i y
  have nw : ∀ᶠ i in l, w i ≠ 0 :=
    hw.eq_zero_imp.mono fun _ H h0 => (s.w_pos p _).ne' (H h0)
  have hu : AEst l (fun _ => x) 1 u 1 := by
    have hi : c⁻¹ =O[l] w⁻¹ :=
      (h' x).inv_rev (nw.mono fun _ H h0 => (H h0).elim)
    exact ((AEst.const hx.pos hi).mul hx).mono
      ((isBigO_refl (1 : ι → ℝ) l).congr' (nw.mono fun _ H => (inv_mul_cancel₀ H).symm) .rfl)
  have ht : Tendsto (fun i => u i x) l (nhds 1) :=
    tendsto_const_nhds.congr' (hn.mono fun _ H => (inv_mul_cancel₀ H).symm)
  have hc : c⁻¹ =O[l] s.w (-p) := by
    rw [s.w_neg]
    exact (hw.trans (h' x)).inv_rev (.of_forall fun _ h0 => ((s.w_pos p _).ne' h0).elim)
  have hi : AnalyticAt ℝ (fun z : K => z⁻¹) 1 := analyticAt_id.inv one_ne_zero
  rw [← mul_one (s.w (-p))]
  refine ((AEst.const hx.pos hc).mul ((AEst.fixed hi ht).comp hu)).congr ?_
  rw [show (1 : ι → ℝ) = fun _ => 1 from rfl, near_const]
  filter_upwards [tendsto_fst.eventually hn] with y hy
  dsimp only [u, Pi.inv_apply]
  rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hy]

end Strength

end

/-- Both germ and inverse are allowed cost p. -/
structure Solid (s : Scale l) (p : ℝ) (a : AlphaGerm l ℂ) : Prop where
  upper : Est s p a
  lower : Strength s (-p) a

namespace Solid

variable {s : Scale l} {p q : ℝ} {a b : AlphaGerm l ℂ}

theorem mono (ha : Solid s p a) (h : p ≤ q) : Solid s q a :=
  ⟨ha.upper.mono h, ha.lower.mono (neg_le_neg h)⟩

theorem mul (ha : Solid s p a) (hb : Solid s q b) : Solid s (p + q) (a * b) :=
  ⟨ha.upper.mul hb.upper, neg_add p q ▸ ha.lower.mul hb.lower⟩

theorem fixed (s : Scale l) {c : ℂ} (hc : c ≠ 0) : Solid s 0 (const (fun _ => c)) :=
  ⟨(GEst.const_fixed _).est s, by rw [neg_zero]; exact Strength.fixed s hc⟩

end Solid

/-! ## Calibration data

Work with explicit witnesses for both the drift and each measurement
component. We scale to **actual** values (not per bottom tick).
The comparison for the drift is that of drift divided by sc.
-/

variable {D : Dim}

/-- Calibration witnesses.

* H is the actual drift. Its expansion has comparison g and
  extreme amplitudes b (in units of sc).
* f is the vector observation, before mixing any channels as
  in `measure`. It has expansion data gf and bf componentwise,
  and comparison very close to n times the target linear
  response (`probe`), for some n in the count bounds.

These expansions incur only small power costs and have precise
spectral content (see `Cal`). -/
structure Experiment (M : Model D l) (H : NGerm D l ℝ) (f : Axis D.d → NGerm D l ℝ) where
  g : AlphaGerm l ℝ
  b : ℕ → AlphaGerm l ℂ
  base : M.BaseInfo 0.001 H g b
  yaw : Strength M.scale (-0.99) (M.valid.delta g)
  duration : Strength M.scale 0 (M.duration g)
  moment {m} : D.Required m → Strength M.scale 0 (b m)
  gf : Axis D.d → AlphaGerm l ℝ
  bf : Axis D.d → ℕ → AlphaGerm l ℂ
  coeff (a) : M.CoeffInfo (-0.0009) (f a) (gf a) (bf a)
  n : ι → ℝ
  count : Count M n
  response (a) : Est M.scale (-0.00128) (gf a - const n * M.probe a)

variable {M : Model D l} {H : NGerm D l ℝ} {f : Axis D.d → NGerm D l ℝ}

namespace Count
variable {n : ι → ℝ}

theorem lower (h : Count M n) : M.w 0 =O[l] n := by
  rw [M.w_zero]
  refine .of_bound 1 (h.1.mono fun i hi => ?_)
  rw [one_mul, Pi.one_apply, norm_one]
  exact hi.trans (le_abs_self _)

theorem strength (h : Count M n) : Strength M.scale 0 (const n) :=
  .const h.lower

private theorem cancel (h : Count M n) (a : NGerm D l ℝ) :
    const n * (const n⁻¹ * a) = a := by
  have e : const n * const n⁻¹ = (1 : NGerm D l ℝ) :=
    ((const_rep n).mul (const_rep n⁻¹)).eq one_rep
      (ADom.tendsto_local_fst.eventually (h.1.mono fun _ hi =>
        mul_inv_cancel₀ (zero_lt_one.trans_le hi).ne'))
  rw [← mul_assoc, e, one_mul]

end Count

private theorem response_exists (a : Axis D.d) {n} (hn : Count M n)
    (hf : M.Unitless (-0.0013) (const n⁻¹ * f a - NB.lift D (M.probe a))) :
    ∃ g b, M.CoeffInfo (-0.0009) (f a) g b ∧
      Est M.scale (-0.00128) (g - const n * M.probe a) := by
  obtain ⟨g, b, h⟩ := hf
  have hf₀ : M.CoeffInfo (-0.001) (const n⁻¹ * f a) (g + M.probe a) (b + 0) := by
    have e := (h.coeff_mono (by est : (-0.0013 : ℝ) ≤ -0.001)).add
      (Model.CoeffInfo.of_lift (M.est_probe a))
    rwa [sub_add_cancel] at e
  have hf₁ := hf₀.coeff_scale hn.2
  rw [hn.cancel] at hf₁
  refine ⟨_, _, hf₁.coeff_mono (by est), ?_⟩
  rw [mul_add, add_sub_cancel_right]
  exact ((Est.const hn.2).mul h.cmp).mono (by est)

/-- Transfer input calibration to strengths. -/
theorem Input.setup (h : Input M H f) : Nonempty (Experiment M H f) := by
  obtain ⟨⟨r, hr, g, b, hB, fit⟩, n, hn, hf⟩ := h
  choose gf bf hi hk using fun a => response_exists a hn (hf a)
  have base := hB.base_scale hr.2
  rw [hr.cancel] at base
  refine ⟨⟨_, _, base.mono (by est), ?_, ?_, ?_, gf, bf, hi, n, hn, hk⟩⟩
  · have hc := fit.yaw
    rw [one_mul] at hc
    have hy : Strength M.scale (-0.99) (M.valid.delta g) :=
      .fitted (isBigO_refl ..) hc (isBigO_refl ..)
    rw [M.delta_scale]
    exact (hr.strength.mul hy).mono (by est)
  · have hc := fit.clock
    rw [one_mul] at hc
    have hy : Strength M.scale 0 (M.duration g) :=
      .fitted (by rw [Scale.w_zero]; exact M.omega_lower) hc (isBigO_refl ..)
    rw [Model.duration, M.delta_scale, mul_left_comm, ← mul_sub]
    exact (hr.strength.mul hy).mono (by est)
  · intro m hm
    have hc := fit.moment hm
    rw [one_smul] at hc
    have hy : Strength M.scale 0 (b m) :=
      .fitted (by rw [Scale.w_zero]; exact M.moment_lower hm) hc (isBigO_refl _ _).norm_left
    rw [real_smul]
    exact (hr.strength.ofReal.mul hy).mono (by est)

/-! ## Variation in the spin direction -/

private def spinA : AlphaGerm l Alpha := const (fun _ => (1, 0))
private def spinN (D : Dim) : NGerm D l D.NB := const (fun _ => spinDirection D)

private theorem delta_eq (M : Model D l) (g : AlphaGerm l ℝ) :
    M.valid.delta g = const (fun i => (M.nb i).ell⁻¹) * g.dir spinA := by
  have e : (const (fun i => (M.nb i).ell⁻¹) : AlphaGerm l ℝ) • spinA =
      const (fun i => (((M.nb i).ell⁻¹, 0) : Alpha)) :=
    ((const_rep _).smul (const_rep _)).eq (const_rep _) (.of_forall fun _ =>
      Prod.ext (mul_one _) (smul_zero _))
  exact (congrArg g.dir e.symm).trans (dir_smul ..)

private theorem dir_spin_lift (D : Dim) (g : AlphaGerm l ℝ) :
    (NB.lift D g).dir (spinN D) = NB.lift D (g.dir spinA) := by
  apply ((g.rep_ok.lift D).dir (const_rep _)).eq ((g.rep_ok.dir (const_rep _)).lift D)
  have hm := NB.alpha_rep.into_iff.mp (NB.alpha_into (D := D) (l := l))
  filter_upwards [hm.eventually g.analytic_rep] with z ha
  change AnalyticAt ℝ (g.rep z.1) (NB.projAlpha D z.2) at ha
  change fderiv ℝ (g.rep z.1 ∘ NB.projAlpha D) z.2 _ = _
  rw [(ha.differentiableAt.hasFDerivAt.comp _ (NB.projAlpha D).hasFDerivAt).fderiv]
  rfl

private def column (M : Model D l) (a : Axis D.d) : ι → ℝ :=
  if a = D.firstAxis then M.t else 0

private theorem probe_spin (M : Model D l) (a : Axis D.d) :
    (M.probe a).dir spinA = const (column M a) := by
  apply ((M.probe_rep a).dir (const_rep _)).eq (const_rep _)
  filter_upwards [ADom.tendsto_local_fst.eventually M.V_column] with z hz
  let V : Alpha →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp (M.V z.1)
  change fderiv ℝ V z.2 _ = _
  rw [V.hasFDerivAt.fderiv]
  change M.V z.1 (1, 0) a = _
  rw [hz, Pi.single_apply, column]
  split <;> rfl

theorem complex_const_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ADom ι E} (c : ℂ) (g : AGerm d ℂ) :
    const (fun _ => c) * g = c • g :=
  ((const_rep _).mul g.rep_ok).eq' (g.rep_ok.const_smul c)

namespace Experiment
variable (s : Experiment M H f)

private theorem response_spin (a) :
    Est M.scale (-0.00128) ((s.gf a).dir spinA - const (s.n * column M a)) := by
  have e : Est M.scale 0 spinA := (GEst.const_fixed _).est _
  have h := (s.response a).dir e
  rw [add_zero, sub_dir, mul_dir, const_dir, mul_zero, add_zero, probe_spin,
    ← const_mul] at h
  exact h

private theorem spin_est (M : Model D l) {p : ℝ} {g : NGerm D l ℝ}
    (hg : Est M.scale p g) :
    Est M.scale p (g.dir (spinN D)) :=
  (hg.dir ((GEst.const_fixed _).est M.scale)).mono (add_zero _).le

private theorem cmp_gap (a) :
    Est M.scale (-0.00128) (f a - NB.lift D (s.gf a)) := by
  obtain ⟨t, ht, e⟩ := (s.coeff a).diff
  rw [e]
  exact (((NB.gest_q.est M.scale).pow 3).mul ht).mono (by est)

private theorem coeff_spin (a) :
    Est M.scale (-0.00128) ((f a).dir (spinN D) - const (s.n * column M a)) := by
  have h := (spin_est M (s.cmp_gap a)).add ((s.response_spin a).lift D)
  rw [sub_dir, dir_spin_lift, map_sub, Model.lift_const, sub_add_sub_cancel] at h
  exact h

section
include s

private theorem derivatives (r : ℕ) :
    M.Unitless (-0.01) ((fun g => M.tensor.pb g H)^[r + 1] (f D.firstAxis)) := by
  induction r with
  | zero => exact ((s.coeff _).unitless.pb_pure s.base.pure).mono (by est)
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.pb_pure s.base.pure).mono (by est)

/-- Unitless size of every observation. -/
theorem unitless (a : D.Sensor) :
    M.Unitless (-0.0009) (observations M H f a) := by
  have h := (s.coeff D.firstAxis).unitless
  cases a with
  | inl a =>
    rw [observations, Dim.measure]
    split
    · exact h
    · exact h.add (s.coeff a).unitless
  | inr r => exact h.add ((s.derivatives r).mono (by est))

/-- For every sensor, the leading slope is due entirely to
the first-axis scalar signal. All others have negligible slope,
either because that entry of the probe's spin column is zero or
because they are positive-order drift derivatives (small). -/
private theorem variation (a : D.Sensor) :
    Est M.scale (-0.00128) ((observations M H f a).dir (spinN D) - const (s.n * M.t)) := by
  have h := s.coeff_spin D.firstAxis
  rw [column, ite_eq_left rfl] at h
  cases a with
  | inl a =>
    rw [observations, Dim.measure]
    split
    · exact h
    next he =>
      have ha := s.coeff_spin a
      rw [column, ite_eq_right he, mul_zero, const_zero, sub_zero] at ha
      rw [add_dir, add_sub_right_comm]
      exact h.add ha
  | inr r =>
    rw [observations, Dim.measure, add_dir, add_sub_right_comm]
    exact h.add (spin_est M ((s.derivatives r).est.mono (by est)))

private theorem t_lower : M.w (-0.001) =O[l] (s.n * M.t) := by
  rw [← zero_add (-0.001 : ℝ), M.w_add]
  exact s.count.lower.mul M.t_lower

/-- Slope everywhere locally (even without fixing the q coordinate). -/
theorem slope (a : D.Sensor) (q) :
    ObsSlope l M.nb q (observations M H f a).rep := by
  have ht : M.w (-0.00128) =o[l] (s.n * M.t) :=
    (M.little (by est : (-0.00128 : ℝ) < -0.001)).trans_isBigO s.t_lower
  refine ADom.eventually_local.mpr fun x hx => ?_
  have h := ((s.variation a).gest.aest
    (((observations M H f a).rep_ok.dir (const_rep _)).sub (const_rep _)) hx).near.isBigO
  change _ =O[near _ _ (fun _ => 1)] _ at h
  rw [near_const] at h
  have hz : (fun z => fderiv ℝ ((observations M H f a).rep z.1) z.2
      (spinDirection D)) ~[l ×ˢ nhds x] (s.n * M.t) ∘ Prod.fst :=
    h.trans_isLittleO (ht.comp_tendsto tendsto_fst)
  have he : (fun i => (M.nb i).ell) =o[l] (s.n * M.t) :=
    (M.ell_upper.trans (M.big (by est))).trans_isLittleO ht
  exact ((he.comp_tendsto tendsto_fst).trans_isBigO hz.symm.isBigO).eventuallyLE.mono
    fun _ h _ => (le_abs_self _).trans h

/-! ## Calibration coefficients

The three Alpha-dependent coefficients:
* yaw frequency Δ
* propagation speed Ω
* extreme amplitude of the differentiated signal (η).

Each is solid with small cost. -/

def Δ : AlphaGerm l ℂ := ofReal (M.valid.delta s.g)
def Ω : AlphaGerm l ℂ := ofReal (M.duration s.g)

/-- See (CI1); this is i m Δ times the coefficient γ there. -/
def η (m : ℕ) : AlphaGerm l ℂ :=
  (Complex.I * m) •
    (M.valid.delta s.g • s.bf D.firstAxis m - M.valid.delta (s.gf D.firstAxis) • s.b m)

theorem est_Δ : Est M.scale 0 s.Δ :=
  s.base.delta.ofReal.mono (by est)

theorem solid_Δ : Solid M.scale 1 s.Δ :=
  ⟨s.est_Δ.mono (by est), s.yaw.ofReal.mono (by est)⟩

theorem solid_Ω : Solid M.scale 1 s.Ω :=
  ⟨(((M.est_j.mul s.base.delta).mono (by est)).sub
    (s.base.cmp.mono (by est))).ofReal, s.duration.ofReal.mono (by est)⟩

private theorem strength_delta :
    Strength M.scale 1 (M.valid.delta (s.gf D.firstAxis)) := by
  have he := s.response_spin D.firstAxis
  rw [column, ite_eq_left rfl] at he
  have ht := (Strength.const s.t_lower).perturb he (by est)
  have hi : M.w 1.001 =O[l] (fun i => (M.nb i).ell⁻¹) := by
    rw [← neg_neg (1.001 : ℝ), M.w_neg]
    exact M.ell_upper.inv_rev
      (M.valid.pos.mono fun _ h he => (h.1.ne' he).elim)
  rw [delta_eq]
  exact ((Strength.const hi).mul ht).mono (by est)

/-- No cancellation at the extreme (§CI.2). -/
theorem solid_η {m} (hm : D.Required m) : Solid M.scale 2 (s.η m) := by
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm.1; omega)
  have h := s.coeff D.firstAxis
  -- Δ bf has exponent at most -.989 + 1.9741 < 1.
  -- Meanwhile (δ gf) b has strength 1, so the
  -- difference has strength 1.
  have hsmall := s.base.delta.ofReal.mul (h.amp hm)
  have hlarge := h.delta.ofReal.mul (s.base.amp hm)
  rw [η, real_smul, real_smul]
  constructor
  · exact ((hsmall.mono (by est)).sub (hlarge.mono (by est))).const_smul _
  · rw [← neg_smul_neg (Complex.I * m) (_ - _), neg_sub, ← complex_const_mul]
    have hp := s.strength_delta.ofReal.mul (s.moment hm)
    have hc := Strength.fixed M.scale (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hn))
    exact (hc.mul (hp.perturb (by rw [sub_right_comm, sub_self, zero_sub]; exact hsmall.neg)
      (by est))).mono (by est)

end

open Projection

/-! ## Factors and actions -/

private abbrev Bounded (g : NGerm D l ℂ) := GEst 1 g
private structure Mode (b : ℤ) (g : NGerm D l ℂ) : Prop where
  charge : NB.Charge b g
  bound : Bounded g

private abbrev q : NGerm D l ℂ := ofReal NB.q
private def yawRate : NGerm D l ℂ := NB.lift D s.Δ
private def phase (a : ℤ) : NGerm D l ℂ := const (fun _ => Complex.I * a)

private def A (_s : Experiment M H f) : NGerm D l ℂ →+ NGerm D l ℂ :=
  (M.tensor.act.flip H).toAddMonoidHom

private theorem A_apply (g) : s.A g = M.tensor.act g H := rfl

/-- Propagate along exterior motion. -/
private def P (M : Model D l) (g : NGerm D l ℂ) := g.dir M.valid.propField

private def dq (M : Model D l) : AlphaGerm l ℂ :=
  ofReal (const (fun i => (M.nb i).dq))

private def V (g : NGerm D l ℂ) : NGerm D l ℂ :=
  NB.lift D (dq M * s.Ω) * P M g

private theorem Bounded.mul {g h : NGerm D l ℂ} (hg : Bounded g) (hh : Bounded h) :
    Bounded (g * h) := by
  have h := GEst.mul hg hh
  rwa [one_mul] at h

private theorem Bounded.dir {g : NGerm D l ℂ} {v} (hg : Bounded g) (hv : GEst 1 v) :
    Bounded (g.dir v) := by
  have h := GEst.dir hg hv
  rwa [one_mul] at h

private theorem Mode.mul {g h : NGerm D l ℂ} {a b} (hg : Mode a g) (hh : Mode b h) :
    Mode (a + b) (g * h) :=
  ⟨hg.charge.mul hh.charge, hg.bound.mul hh.bound⟩

private theorem mode_lift {g : AlphaGerm l ℂ} (D : Dim) (hg : GEst 1 g) :
    Mode 0 (NB.lift D g) :=
  ⟨.lift .., hg.lift D⟩

private theorem phase_mode (a) : Mode 0 (phase a : NGerm D l ℂ) :=
  ⟨.const _, .const_fixed _⟩

private theorem yaw_mode : Mode 0 s.yawRate :=
  mode_lift D (s.est_Δ.bdd le_rfl)

private theorem dq_est (M : Model D l) : Est M.scale (-10) (dq M) :=
  (Est.const M.dq_upper).ofReal

private theorem speed_bound : GEst 1 (dq M * s.Ω) :=
  ((dq_est M).mul s.solid_Ω.upper).bdd (by est)

private theorem P_bound {g} (hg : Bounded g) (M : Model D l) : Bounded (P M g) :=
  hg.dir M.valid.gest_propField

private theorem propagate {b g} (hg : Mode b g) : Mode b (s.V g) :=
  zero_add b ▸ (mode_lift D s.speed_bound).mul
    ⟨hg.charge.prop M.valid, P_bound hg.bound M⟩

private theorem A_mul (g h) : s.A (g * h) = g * s.A h + s.A g * h := by
  rw [A_apply, Tensor.act_eq, mul_dir, mul_comm h]
  rfl

private theorem A_phase (a g) : s.A (phase a * g) = phase a * s.A g := by
  simp only [A_apply, Tensor.act_eq, mul_dir, phase, const_dir, mul_zero, add_zero]

private theorem A_bound {g} (hg : Bounded g) : Bounded (s.A g) :=
  hg.dir (s.base.pure.ham.bdd (by est))

private theorem casimir_cpb (M : Model D l) (k : ℕ) (g h) :
    M.tensor.cpb g (q ^ k * h) = q ^ k * M.tensor.cpb g h := by
  have hq : M.tensor.cpb g q = 0 := by
    rw [q, Tensor.cpb_ofReal, Tensor.act_eq, M.valid.ham_q, dir_zero]
  induction k with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc, Tensor.cpb_mul, hq, zero_mul, zero_add, ih, mul_assoc]

private theorem casimir (k : ℕ) (g) : s.A (q ^ k * g) = q ^ k * s.A g := by
  rw [A_apply, A_apply, ← Tensor.cpb_ofReal, ← Tensor.cpb_ofReal,
    Tensor.cpb_skew, casimir_cpb, ← mul_neg, ← Tensor.cpb_skew]

private theorem lam_eq (M : Model D l) : ofReal M.valid.lam = q * NB.lift D (dq M) := by
  rw [dq, ← NB.ofReal_lift, Model.lift_const, NBScale.Valid.lam, map_mul, mul_comm]

/-! ## Scattering and control -/

private theorem act_compare (g) :
    M.tensor.act g (M.valid.sc * NB.lift D s.g) =
      s.yawRate * g.dir NB.yaw + q * s.V g := by
  simp only [M.act_lift, real_smul, map_mul, NB.ofReal_lift, lam_eq, V, mul_assoc]
  rfl

variable {T : ℕ}

private theorem abs_lt {j : ℤ} {k : ℕ} (h : |j| < (k : ℤ)) : j.natAbs < k :=
  Int.ofNat_lt.mp (Int.natCast_natAbs j ▸ h)

/-- Spectral interaction rule. The tidal part of the drift
is a Cal tail. Its action via (complex) bracket has a strict
cost margin term by term (giving boundedness) and adds charges,
within the required order. -/
private theorem scattering (hT : T ≤ D.maxMoment + 3) {b g} (hg : Mode b g) :
    Scatter T Bounded Mode q b
      (s.A g - (s.yawRate * g.dir NB.yaw + q * s.V g)) := by
  rw [← s.act_compare, A_apply, ← map_sub, ← Tensor.cpb_ofReal]
  have hb {t} (ht : Est M.scale (0.001 - 22) t) : Bounded (M.tensor.cpb g t) :=
    (M.est_cpb (hg.bound.est M.scale) ht).bdd (by est)
  have h := s.base.tail_base
  generalize ofReal (H - _) = z at h ⊢
  induction h with
  | zero =>
    change Scatter _ _ _ _ _ (M.tensor.cpbL g 0)
    rw [map_zero]; exact .zero
  | add _ _ ih ik => rw [Tensor.cpb_add]; exact .add ih ik
  | low hk _ hj _ _ hc he =>
    rw [casimir_cpb]
    exact .low hk (abs_lt hj) ⟨hg.charge.cpb hc M.valid, hb he⟩
  | high he => rw [casimir_cpb]; exact .high (by omega) hT (hb he)

private def gap (b a : ℤ) : AlphaGerm l ℂ :=
  const (fun _ => Complex.I * b - Complex.I * a) * s.Δ

private theorem gap_bound (b a) : GEst 1 (s.gap b a) :=
  (((GEst.const_fixed _).est M.scale).mul s.est_Δ).bdd (by est)

private theorem gap_solid {b a} (h : a ≠ b) : Solid M.scale 1 (s.gap b a) :=
  have hne : Complex.I * b - Complex.I * a ≠ 0 := sub_ne_zero.mpr fun e =>
    h (Int.cast_inj.mp (mul_left_cancel₀ Complex.I_ne_zero e.symm))
  ((Solid.fixed _ hne).mul s.solid_Δ).mono (by est)

private theorem eigen_factor (b a) :
    (phase b - phase a) * s.yawRate = NB.lift D (s.gap b a) := by
  rw [yawRate, gap, map_mul]
  congr 1
  exact ((const_rep _).sub (const_rep _)).eq' ((const_rep _).lift D)

variable {O : Type} [AddCommGroup O]

/-- All the spectral hypotheses for cancellation. For frequency
variation note both yaw and propagation kill yawRate since it
depends just on internal parameters. -/
private theorem control (hT : T ≤ D.maxMoment + 3)
    (probe : Probe s.A s.yawRate phase O)
    (cut : ∀ {g k j}, Bounded g → T ≤ k + 2 * j → probe.test [] j (q ^ k * g) = 0) :
    Controlled T Bounded Mode q s.V probe where
  cut := cut
  bound := Mode.bound
  mul := Bounded.mul
  mul_mode := Mode.mul
  casimir := s.casimir
  residual h a :=
    (s.A_bound h).sub (((phase_mode a).bound.mul s.yaw_mode.bound).mul h)
  phase_mode := phase_mode
  eigen_mode b a := s.eigen_factor b a ▸ mode_lift D (s.gap_bound b a)
  propagate := s.propagate
  propagate_err {b g} h := by
    have he := s.scattering hT h
    rw [h.charge, ← complex_const_mul, ← mul_assoc, mul_comm s.yawRate,
      ← sub_sub] at he
    exact he
  frequency := by
    have he := s.scattering hT s.yaw_mode
    rw [V, P, yawRate, NB.lift_dir_yaw, M.valid.lift_dir_prop] at he
    simpa only [mul_zero, add_zero, sub_zero, yawRate] using he

/-! ## The surviving branch -/

private theorem mul_bound {a b : AlphaGerm l ℂ} (ha : GEst 1 a) (hb : GEst 1 b) :
    GEst 1 (a * b) := by
  have := ha.mul hb
  rwa [one_mul] at this

private theorem V_step (x) (g) :
    s.V (NB.lift D x * g) = NB.lift D (dq M * s.Ω * x) * P M g := by
  rw [map_mul _ _ x]
  simp only [V, P, mul_dir, M.valid.lift_dir_prop, mul_zero, add_zero, mul_assoc]

/-- Evaluate the surviving branch in the filter calculation. At each
step, update the coefficient (which depends only on internal parameters):
multiply by an eigenvalue difference or by Ω. Propagation through the
branch never differentiates this coefficient.

Bounds:
* Each multiplication costs at most 1 in both directions.
* If bounded including powers of dq, stays bounded. This one-sided
  bound is better than using accumulated (list length) costs, and
  lets us pass to the filter cutoff when straightening the motion.
-/
private theorem surviving (b : ℤ) (roots : List ℤ)
    (k : ℕ) {r z} (hz : Solid M.scale r z)
    (he : GEst 1 (dq M ^ k * z)) :
    ∃ c, Solid M.scale (r + roots.length) c ∧
      GEst 1 (dq M ^ (k + roots.count b) * c) ∧
      ∀ g, finish s.V s.yawRate phase b roots (NB.lift D (dq M ^ k * z) * g) =
        NB.lift D (dq M ^ (k + roots.count b) * c) * (P M)^[roots.count b] g := by
  induction roots generalizing k r z with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact ⟨z, hz, he, fun _ => rfl⟩
  | cons a roots ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, show r + (roots.length + 1 : ℝ) =
      1 + r + roots.length by rw [← add_assoc, add_comm _ 1, add_assoc],
      List.count_cons]
    by_cases h : a = b
    · have e : dq M ^ (k + 1) * (s.Ω * z) = (dq M * s.Ω) * (dq M ^ k * z) := by
        rw [pow_succ', mul_mul_mul_comm]
      obtain ⟨c, hc, hc', hg⟩ := ih (k + 1) (s.solid_Ω.mul hz)
        (e ▸ mul_bound s.speed_bound he)
      rw [ite_eq_left (beq_iff_eq.mpr h), show k + (roots.count b + 1) = k + 1 + roots.count b by omega]
      refine ⟨c, hc, hc', fun g => ?_⟩
      rw [finish, ite_eq_left h, s.V_step, ← e]
      exact hg (P M g)
    · have e := mul_left_comm (dq M ^ k) (s.gap b a) z
      obtain ⟨c, hc, hc', hg⟩ := ih k ((s.gap_solid h).mul hz)
        (e ▸ mul_bound (s.gap_bound b a) he)
      rw [ite_eq_right (mt beq_iff_eq.mp h)]
      refine ⟨c, hc, hc', fun g => ?_⟩
      rw [finish, ite_eq_right h, s.eigen_factor, ← mul_assoc, ← map_mul, ← e]
      exact hg g

/-! ### Replacing propagation by straight propagation -/

def straight (g : NGerm D l ℂ) := g.dir NB.straight

private theorem q_dir_straight : (q : NGerm D l ℂ).dir NB.straight = 0 := by
  have h : (NB.q : NGerm D l ℝ).dir NB.straight = 0 := by
    apply (NB.q_rep.dir NB.straight_rep).eq zero_rep
    refine .of_forall fun z => ?_
    let L : D.NB →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
    change fderiv ℝ L _ _ = 0
    rw [L.fderiv]
    rfl
  rw [q, ofReal_dir, h, map_zero]

private theorem straighten (M : Model D l) {g} (hg : Bounded g) (n : ℕ) :
    Bounded ((P M)^[n] g) ∧
    ∃ t, Bounded t ∧ (P M)^[n] g = straight^[n] g + q * t := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    exact ⟨hg, 0, GEst.zero, by rw [mul_zero, add_zero]⟩
  | succ n ih =>
    obtain ⟨hb, t, ht, e⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨a, ha, ea⟩ := M.valid.propField_straight
    have hd := ((dq_est M).lift D).bdd (by est)
    refine ⟨P_bound hb M, t.dir NB.straight +
      NB.lift D (dq M) * ((P M)^[n] g).dir a,
      (ht.dir NB.gest_straight).add (Bounded.mul hd (hb.dir ha)), ?_⟩
    have ee : ((P M)^[n] g).dir NB.straight =
        straight (straight^[n] g) + q * t.dir NB.straight := by
      rw [e, add_dir, mul_dir, q_dir_straight, mul_zero, add_zero]; rfl
    rw [P]
    simp only [ea, dir_add, dir_smul, real_smul, lam_eq, mul_add, ee, add_assoc, mul_assoc]

/-! ## Applying filter cancellation -/

variable {m ℓ : ℕ}

private theorem reject_tail {probe : Probe s.A s.yawRate phase O}
    (control : Controlled (target m ℓ) Bounded Mode q s.V probe)
    (hm : D.Required m) (hT : target m ℓ ≤ D.maxMoment + 3)
    {g} (hg : M.Tail True 0 m g) :
    probe.test (polar m ℓ) 0 g = 0 := by
  induction hg with
  | zero => exact map_zero _
  | add _ _ ih ik => rw [map_add, ih, ik, add_zero]
  | low hk _ hj he hz hc hb =>
    exact control.low _ _ _ ⟨hc, hb.bdd le_rfl⟩ (abs_lt hj)
      (.start hm.1 hk (abs_lt hj) he (hz trivial))
  | high hb => exact control.high _ _ _ hT (hb.bdd le_rfl)

private def lead (m : ℕ) : NGerm D l ℂ :=
  NB.lift D (dq M ^ (m + 1) * s.η m) * NB.moment m

private theorem edge_eq (m) :
    M.edge m (s.η m) = q ^ (m + 1) * s.lead m := by
  rw [Model.edge, mul_comm (NB.moment m)]
  simp only [lead, lam_eq, map_mul, map_pow, mul_pow, mul_assoc]

private theorem lead_bound (hm : D.Required m) :
    GEst 1 (dq M ^ (m + 1) * s.η m) :=
  (((dq_est M).pow _).mul (s.solid_η hm).upper).bdd (by
    rw [Nat.cast_add, Nat.cast_one]; est)

private theorem lead_mode (hm : D.Required m) :
    Mode (m : ℤ) (s.lead m) :=
  zero_add (m : ℤ) ▸ (mode_lift D (s.lead_bound hm)).mul
    ⟨NB.charge_moment m, NB.gest_moment m⟩

private def signalStart (_s : Experiment M H f) : NGerm D l ℂ :=
  ofReal (M.tensor.pb (f D.firstAxis) H)

/-- The differentiated signal decomposes into:
* a tail that meets the cancellation criterion
  (the missing zero mode matters here);
* a leading term to which we apply the single-surviving-branch lemma. -/
private theorem isolate {probe : Probe s.A s.yawRate phase O}
    (control : Controlled (target m ℓ) Bounded Mode q s.V probe)
    (hm : D.Required m) (hℓ : ℓ ≤ 2) (hT : target m ℓ ≤ D.maxMoment + 3) :
    probe.test (polar m ℓ) 0 s.signalStart =
      probe.test [] 0 (q ^ (m + 1 + ℓ) *
        finish s.V s.yawRate phase m (polar m ℓ) (s.lead m)) := by
  have tail : M.Tail True 0 m (s.signalStart - M.edge m (s.η m)) :=
    ((s.coeff D.firstAxis).pb_base_sharp s.base hm).mono (by est)
  have e := s.reject_tail control hm hT tail
  rw [map_sub, sub_eq_zero, s.edge_eq] at e
  rw [e, control.lead _ _ (s.lead_mode hm) (by omega)
    (by rw [polar_count_target hm.1]; unfold target; omega)
    (by unfold target; omega)]
  rw [show target m ℓ - 1 = m + 1 + ℓ by unfold target; omega]

private theorem main {probe : Probe s.A s.yawRate phase O}
    (control : Controlled (target m ℓ) Bounded Mode q s.V probe)
    (hm : D.Required m) (hℓ : ℓ ≤ 2) (hT : target m ℓ ≤ D.maxMoment + 3) :
    ∃ c, Solid M.scale (2 + (polar m ℓ).length) c ∧
      probe.test (polar m ℓ) 0 s.signalStart =
        probe.test [] 0 (ofReal M.valid.lam ^ (m + 1 + ℓ) *
          (NB.lift D c * straight^[ℓ] (NB.moment m))) := by
  obtain ⟨c, hc, hc', hg⟩ := s.surviving m (polar m ℓ) _ (s.solid_η hm) (s.lead_bound hm)
  rw [polar_count_target hm.1] at hc' hg
  obtain ⟨t, ht, et⟩ := (straighten M (NB.gest_moment m) ℓ).2
  refine ⟨c, hc, ?_⟩
  rw [s.isolate control hm hℓ hT, lead, hg, et, mul_add, mul_add, map_add]
  have e := control.cut (k := m + 1 + ℓ + 1) (j := 0) (Bounded.mul (hc'.lift D) ht)
    (by unfold target; omega)
  rw [pow_succ, mul_assoc, mul_left_comm q] at e
  rw [e, add_zero]
  simp only [lam_eq, mul_pow, map_mul, map_pow, mul_assoc]

def signalGerm (_s : Experiment M H f) (r : ℕ) : NGerm D l ℂ :=
  ofReal ((fun g => M.tensor.pb g H)^[r + 1] (f D.firstAxis))

private theorem signalGerm_eq (r) :
    s.signalGerm r = s.A^[r] s.signalStart := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih, A_apply, signalGerm,
      Function.iterate_succ_apply', signalGerm, Tensor.act_eq, ofReal_dir]
    rfl

/-- Polar filtering, up to a cutoff.

* Choose an evaluation / pullback E (e.g., setting q to physical
  coupling). Evaluate the yaw-frequency estimate (`hat`) on the
  same slice. Both are **after** taking Lie derivatives.
* Choose a cutoff π (additive map), e.g., working modulo a bound
  on that slice. We must be able to discard terms of high weight
  times any bounded germ: each power of q contributes one, each
  yaw estimation error contributes two.
* Then up to cutoff the filter polynomial on the differentiated
  signal gives exactly the straight-path moment derivative,
  multiplied by an Alpha-dependent factor with modest costs,
  and the expected power of λ.

The factor is specified existentially but its formula is clear in
`surviving` and `main`: start with η; multiply by Ω for each filter
factor at charge m, and by the eigenvalue gap i(m−a)Δ for each
other filter factor at a.

This is our replacement for passing to a yaw-averaged frame
in §CI.3.
-/
theorem filtering (hm : D.Required m) (hℓ : ℓ ≤ 2)
    (hT : target m ℓ ≤ D.maxMoment + 3)
    {S : Type} [CommRing S] (E : NGerm D l ℂ →+* S) (hat : S)
    (π : S →+ O)
    (cut : ∀ {g k j}, GEst 1 g → target m ℓ ≤ k + 2 * j →
      π ((E (NB.lift D s.Δ) - hat) ^ j * E (ofReal NB.q ^ k * g)) = 0) :
    ∃ c, Solid M.scale (2 + (polar m ℓ).length) c ∧
      π (project (fun a => E (const (fun _ => Complex.I * a)) * hat) (polar m ℓ)
        (fun r => E (s.signalGerm r)) 0) =
      π (E (ofReal M.valid.lam ^ (m + 1 + ℓ) *
        (NB.lift D c * straight^[ℓ] (NB.moment m)))) := by
  have ctl := s.control hT
    (buildProbe s.A E s.yawRate hat phase (s.A_mul _) s.A_phase π)
    (fun hb h => by rw [buildProbe_nil]; exact cut hb h)
  obtain ⟨c, hc, e⟩ := s.main ctl hm hℓ hT
  rw [buildProbe_nil, pow_zero, one_mul, buildProbe_order_zero] at e
  simp only [signalGerm_eq]
  exact ⟨c, hc, e⟩

end Experiment
end OAI.MathematicalPhysics.NewtonianGravity.Three.CI
