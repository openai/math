module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom

open Real Set Filter
open scoped Topology

/-! ## Radial eigenmodes

A cut pair is position and velocity in units `ρ², ρ⁻¹`, and `ρ²` is the size.
The signed radial speed on the nonrotating parabolic homography is `s b/ρ`, where
`b = √(2 U*)`. In log-radius, **after multiplying the pair by √ρ**, a tangent mode
of normalized constrained Hessian eigenvalue `k` evolves with generator

    [-3/2        2s/b]
    [sb(k−1)     3/2 ].

Here log-radius means log ρ; `s` is +1 (outgoing) or -1 (incoming). We use eigen-coordinates in the
hyperbolic case and complex amplitudes in the elliptic case.
-/

/-- Hyperbolic exponent. -/
@[expose] def μ (k : ℝ) : ℝ := √(2 * k + 1/4)

/-- Oscillation frequency. -/
@[expose] def freq (k : ℝ) : ℝ := √(-(2 * k + 1/4))

section
variable {k : ℝ}

private lemma μ_rad (hk : -1/8 < k) : 0 < 2 * k + 1/4 := by
  linear_combination 2 * hk

private lemma freq_rad (hk : k < -1/8) : 0 < -(2 * k + 1/4) := by
  linear_combination 2 * hk

theorem μ_pos (hk : -1/8 < k) : 0 < μ k := sqrt_pos.2 (μ_rad hk)
theorem freq_pos (hk : k < -1/8) : 0 < freq k := sqrt_pos.2 (freq_rad hk)

theorem μ_sq (hk : -1/8 < k) : (μ k)^2 = 2 * k + 1/4 := sq_sqrt (μ_rad hk).le
theorem freq_sq (hk : k < -1/8) : (freq k)^2 = -(2 * k + 1/4) :=
  sq_sqrt (freq_rad hk).le

theorem half_lt_μ (hk : 0 < k) : 1/2 < μ k :=
  lt_sqrt_of_sq_lt (by linear_combination 2 * hk)

-- Triangular basis with first component unchanged.
private def tri (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) : Pair ≃L[ℝ] Pair :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun x := (x.1, r * (3/2 * x.1 + t * x.2))
    invFun z := (z.1, (z.2 / r - 3/2 * z.1) / t)
    left_inv x := Prod.ext rfl (by
      dsimp only
      rw [mul_div_cancel_left₀ _ hr, add_sub_cancel_left, mul_div_cancel_left₀ _ ht])
    right_inv z := Prod.ext rfl (by
      dsimp only
      rw [mul_div_cancel₀ _ ht, add_sub_cancel, mul_div_cancel₀ _ hr])
    map_add' x y := Prod.ext rfl (by
      simp only [Prod.fst_add, Prod.snd_add]
      rw [mul_add (3/2), mul_add t, add_add_add_comm, ← mul_add])
    map_smul' a x := Prod.ext rfl (by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      rw [mul_left_comm (3/2), mul_left_comm t, ← mul_add, mul_left_comm r]) }

private def butterfly : Pair ≃L[ℝ] Pair :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun x := (x.1 + x.2, x.1 - x.2)
    invFun y := ((y.1 + y.2)/2, (y.1 - y.2)/2)
    left_inv x := Prod.ext
      (by dsimp only; rw [add_add_sub_cancel, add_self_div_two])
      (by dsimp only; rw [add_sub_sub_cancel, add_self_div_two])
    right_inv y := Prod.ext
      (by dsimp only; rw [← add_div, add_add_sub_cancel, add_self_div_two])
      (by dsimp only; rw [← sub_div, add_sub_sub_cancel, add_self_div_two])
    map_add' x y := Prod.ext (add_add_add_comm x.1 y.1 x.2 y.2)
      (add_sub_add_comm x.1 y.1 x.2 y.2)
    map_smul' a x := Prod.ext (mul_add a x.1 x.2).symm (mul_sub a x.1 x.2).symm }

variable (s : Side) {b : ℝ}

private lemma signed_half_ne (hb : 0 < b) : s.time b / 2 ≠ 0 :=
  div_ne_zero (by cases s; exact hb.ne'; exact neg_ne_zero.mpr hb.ne') two_ne_zero

private def triSafe (b t : ℝ) : Pair ≃L[ℝ] Pair :=
  if h : 0 < b ∧ t ≠ 0 then tri (s.time b / 2) t (signed_half_ne s h.1) h.2
  else .refl _ _

/-- Encode a tangent pair into growing then decaying coordinates.
Formula valid when `0 < b`, `-1/8 < k`. -/
def saddle (b k : ℝ) : Pair ≃L[ℝ] Pair :=
  (butterfly.trans (triSafe s b (μ k))).symm

/-- Encode a tangent pair into an oscillator amplitude (positive frequency).
Formula valid when `0 < b`, `k < -1/8`. -/
def center (b k : ℝ) : Pair ≃L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.trans (triSafe s b (-freq k))).symm

theorem saddle_apply (hb : 0 < b) (hk : -1/8 < k) (z : Pair) :
    saddle s b k z =
      let d := z.2 / (s.time b / 2) - 3/2 * z.1
      ((z.1 + d / μ k)/2, (z.1 - d / μ k)/2) := by
  rw [saddle, triSafe, dite_eq_left ⟨hb, (μ_pos hk).ne'⟩]
  rfl

theorem saddle_symm_apply (hb : 0 < b) (hk : -1/8 < k) (x : Pair) :
    (saddle s b k).symm x =
      (x.1 + x.2, s.time b / 2 * (3/2 * (x.1 + x.2) + μ k * (x.1 - x.2))) := by
  rw [saddle, triSafe, dite_eq_left ⟨hb, (μ_pos hk).ne'⟩]
  rfl

theorem center_apply (hb : 0 < b) (hk : k < -1/8) (z : Pair) :
    center s b k z =
      ⟨z.1, (z.2 / (s.time b / 2) - 3/2 * z.1) / -freq k⟩ := by
  rw [center, triSafe, dite_eq_left ⟨hb, neg_ne_zero.mpr (freq_pos hk).ne'⟩]
  rfl

theorem center_symm_apply (hb : 0 < b) (hk : k < -1/8) (x : ℂ) :
    (center s b k).symm x =
      (x.re, s.time b / 2 * (3/2 * x.re + -freq k * x.im)) := by
  rw [center, triSafe, dite_eq_left ⟨hb, neg_ne_zero.mpr (freq_pos hk).ne'⟩]
  rfl

/-- Action on one tangent pair of the nonrotating parabolic radial step
(in `log ρ` with either sign). We make no assertion for a repeated root. -/
structure Transport (s : Side) (b k t : ℝ) (z z' : Pair) : Prop where
  saddle (hk : -1/8 < k) : saddle s b k z' =
    (exp ((μ k - 1/2) * t) * (saddle s b k z).1,
     exp ((- μ k - 1/2) * t) * (saddle s b k z).2)
  center (hk : k < -1/8) : center s b k z' =
    exp (-t/2) • (Complex.exp (↑(freq k * t) * Complex.I) * center s b k z)

theorem Transport.of_period {s : Side} {t : ℝ} {z z' : Pair}
    (h : Transport s b k t z z') (hk : k < -1/8) (ht : freq k * t = 2 * π) :
    z' = exp (-t/2) • z := by
  apply (Hom.center s b k).injective
  rw [h.center hk, ht, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
    one_mul, ContinuousLinearEquiv.map_smul]

/-! ## Fees (duration and yaw, with signs as for `Hop`) -/

variable {h j ρ σ : ℝ}

/-- Squared radial speed times ρ² along a homographic motion. -/
@[expose] def rad (b h j ρ : ℝ) : ℝ :=
  b^2 + 2*h*ρ^2 - (j/ρ)^2

/-- Domain of transverse cuts. For fixed energy and angular momentum
the allowed radii form an interval, possibly empty. -/
@[expose] def Radial (b h j ρ : ℝ) : Prop :=
  0 < ρ ∧ 0 < rad b h j ρ

theorem Radial.zero (hb : 0 < b) (hρ : 0 < ρ) : Radial b 0 0 ρ := by
  refine ⟨hρ, ?_⟩
  rw [rad, mul_zero, zero_mul, add_zero, zero_div, sq (0:ℝ), zero_mul, sub_zero]
  exact pow_pos hb _

private lemma rad_tendsto {α : Type*} {l : Filter α} {B H J R : α → ℝ}
    (hρ : Radial b h j ρ) (hB : Tendsto B l (𝓝 b)) (hH : Tendsto H l (𝓝 h))
    (hJ : Tendsto J l (𝓝 j)) (hR : Tendsto R l (𝓝 ρ)) :
    Tendsto (fun a => rad (B a) (H a) (J a) (R a)) l (𝓝 (rad b h j ρ)) :=
  ((hB.pow 2).add ((hH.const_mul 2).mul (hR.pow 2))).sub
    ((hJ.div hR hρ.1.ne').pow 2)

/-- Openness under simultaneous perturbations. -/
theorem Radial.eventually {α : Type*} {l : Filter α} {B H J R : α → ℝ}
    (hρ : Radial b h j ρ) (hB : Tendsto B l (𝓝 b)) (hH : Tendsto H l (𝓝 h))
    (hJ : Tendsto J l (𝓝 j)) (hR : Tendsto R l (𝓝 ρ)) :
    ∀ᶠ a in l, Radial (B a) (H a) (J a) (R a) :=
  (hR.eventually (lt_mem_nhds hρ.1)).and <|
    (rad_tendsto hρ hB hH hJ hR).eventually (lt_mem_nhds hρ.2)

theorem Radial.uIcc (hρ : Radial b h j ρ) (hσ : Radial b h j σ)
    {r : ℝ} (hr : r ∈ uIcc ρ σ) : Radial b h j r := by
  -- Concavity in squared radius
  let f := fun x : ℝ => b^2 + 2*h*x - j^2 * x^(-1:ℤ)
  have eq (x : ℝ) : rad b h j x = f (x^2) := by
    dsimp only [rad, f]
    rw [zpow_neg_one, div_pow, div_eq_mul_inv]
  have cv : Convex ℝ (Ioi (0:ℝ)) := convex_Ioi _
  have hf : ConcaveOn ℝ (Ioi 0) f :=
    ((concaveOn_const (b^2) cv).add ((LinearMap.lsmul ℝ ℝ (2*h)).concaveOn cv)).sub
      ((convexOn_zpow (-1)).smul (sq_nonneg j))
  have inc := cv.ordConnected.uIcc_subset hρ.1 hσ.1
  have mono : MonotoneOn (fun x => x^2) (Set.uIcc ρ σ) :=
    pow_left_monotoneOn.mono (inc.trans Ioi_subset_Ici_self)
  refine ⟨inc hr, ?_⟩
  rw [eq]
  exact ((hf.convex_gt 0).ordConnected.uIcc_subset
    ⟨pow_pos hρ.1 _, (eq _).symm ▸ hρ.2⟩
    ⟨pow_pos hσ.1 _, (eq _).symm ▸ hσ.2⟩ (mono.mapsTo_uIcc hr)).2

open MeasureTheory intervalIntegral

/-- Parametric integration on moving intervals (local continuity suffices).
Clamp to the intervals to apply the global lemma. -/
theorem movingIntegral {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : X → ℝ} {f : X → ℝ → E}
    (hu : Continuous u) (hv : Continuous v)
    (hf : ∀ x t, t ∈ uIcc (u x) (v x) → ContinuousAt (Function.uncurry f) (x,t)) :
    Continuous fun x => ∫ t in u x..v x, f x t := by
  let c := fun p : X × ℝ =>
    max (min (u p.1) (v p.1)) (min p.2 (max (u p.1) (v p.1)))
  have hc : Continuous c :=
    ((hu.min hv).comp continuous_fst).max
      (continuous_snd.min ((hu.max hv).comp continuous_fst))
  let g := fun x t => f x (c (x,t))
  have hg : Continuous (Function.uncurry g) := continuous_iff_continuousAt.2 fun p =>
    (hf p.1 (c p) ⟨le_max_left .., max_le (min_le_max) (min_le_right ..)⟩).tendsto.comp
      (continuous_fst.prodMk hc).continuousAt
  have h {w : X → ℝ} (hw : Continuous w) : Continuous fun x => ∫ t in 0..w x, g x t :=
    continuous_parametric_intervalIntegral_of_continuous hg hw
  refine ((h hv).sub (h hu)).congr fun x => ?_
  have int := (hg.comp₂ (continuous_const (y := x)) continuous_id').intervalIntegrable
    (μ := volume) 0
  refine (integral_interval_sub_left (int _) (int _)).trans (intervalIntegral.integral_congr ?_)
  exact fun t ht => congrArg (f x) (by dsimp only [c]; rw [min_eq_left ht.2, max_eq_right ht.1])

/-- Integrand `(dt/dρ,dθ/dρ)` on the homographic orbit. -/
@[expose] def radialRate (b h j ρ : ℝ) : Pair :=
  let d := s.time √(rad b h j ρ)
  (2*ρ^2 / d, 2*j / ρ^2 / d)

/-- Fee on the monotone radial arc from size ρ² to σ². -/
@[expose] def radialFee (b h j ρ σ : ℝ) : Pair :=
  ∫ r in ρ..σ, radialRate s b h j r

variable {α : Type*} {l : Filter α} {B H J R S : α → ℝ}

theorem radialRate_tendsto (hρ : Radial b h j ρ)
    (hB : Tendsto B l (𝓝 b)) (hH : Tendsto H l (𝓝 h)) (hJ : Tendsto J l (𝓝 j))
    (hR : Tendsto R l (𝓝 ρ)) :
    Tendsto (fun x => radialRate s (B x) (H x) (J x) (R x)) l
      (𝓝 (radialRate s b h j ρ)) := by
  let d := s.time √(rad b h j ρ)
  have d0 : d ≠ 0 := by
    have := (sqrt_pos.2 hρ.2).ne'
    cases s
    · exact this
    · exact neg_ne_zero.mpr this
  have hR2 := hR.pow 2
  have cs : Continuous s.time := by cases s; exact continuous_id; exact continuous_neg
  have hd := cs.continuousAt.tendsto.comp (rad_tendsto hρ hB hH hJ hR).sqrt
  exact ((hR2.const_mul 2).div hd d0).prodMk_nhds
    (((hJ.const_mul 2).div hR2 (pow_ne_zero _ hρ.1.ne')).div hd d0)

theorem radialFee_tendsto (hρ : Radial b h j ρ) (hσ : Radial b h j σ)
    (hB : Tendsto B l (𝓝 b)) (hH : Tendsto H l (𝓝 h)) (hJ : Tendsto J l (𝓝 j))
    (hR : Tendsto R l (𝓝 ρ)) (hS : Tendsto S l (𝓝 σ)) :
    Tendsto (fun x => radialFee s (B x) (H x) (J x) (R x) (S x)) l
      (𝓝 (radialFee s b h j ρ σ)) := by
  let D := {p : (ℝ × ℝ × ℝ) × ℝ × ℝ |
    Radial p.1.1 p.1.2.1 p.1.2.2 p.2.1 ∧ Radial p.1.1 p.1.2.1 p.1.2.2 p.2.2}
  have hc : ContinuousOn (fun p =>
      radialFee s p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) D := by
    have hv : Continuous (Subtype.val (p := fun p => p ∈ D)) := continuous_subtype_val
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine movingIntegral hv.snd.fst hv.snd.snd
      (f := fun p : D => radialRate s p.val.1.1 p.val.1.2.1 p.val.1.2.2) fun p r hr => ?_
    have hp := (hv.fst.comp continuous_fst).continuousAt (x := (p,r))
    exact radialRate_tendsto s (p.prop.1.uIcc p.prop.2 hr)
      hp.fst hp.snd.fst hp.snd.snd (continuous_snd.tendsto _)
  have hm : ((b,h,j),ρ,σ) ∈ D := ⟨hρ,hσ⟩
  have hx : Tendsto (fun x => ((B x,H x,J x),R x,S x)) l (𝓝[D] ((b,h,j),ρ,σ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(hB.prodMk_nhds (hH.prodMk_nhds hJ)).prodMk_nhds (hR.prodMk_nhds hS),
       (hρ.eventually hB hH hJ hR).and (hσ.eventually hB hH hJ hS)⟩
  have h := (hc _ hm).tendsto.comp hx
  exact h

theorem radialRate_continuousAt (hρ : Radial b h j ρ) :
    ContinuousAt (radialRate s b h j) ρ :=
  radialRate_tendsto s hρ tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_id

theorem radialRate_continuousOn (hρ : Radial b h j ρ) (hσ : Radial b h j σ) :
    ContinuousOn (radialRate s b h j) (uIcc ρ σ) :=
  fun _ hr => (radialRate_continuousAt s (hρ.uIcc hσ hr)).continuousWithinAt

theorem radialFee_self (b h j ρ : ℝ) : radialFee s b h j ρ ρ = 0 :=
  integral_same

theorem radialFee_symm (b h j ρ σ : ℝ) :
    radialFee s b h j σ ρ = -radialFee s b h j ρ σ :=
  integral_symm ρ σ

theorem radialFee_add (hρ : Radial b h j ρ) (hσ : Radial b h j σ)
    {r : ℝ} (hr : Radial b h j r) :
    radialFee s b h j ρ σ + radialFee s b h j σ r = radialFee s b h j ρ r :=
  integral_add_adjacent_intervals (radialRate_continuousOn s hρ hσ).intervalIntegrable
    (radialRate_continuousOn s hσ hr).intervalIntegrable

/-- Positivity survives integration, also with signed orientations. -/
theorem duration_pos {f : ℝ → Pair} (hlt : ρ < σ) (hf : ContinuousOn f (uIcc ρ σ))
    (hp : ∀ t ∈ uIcc ρ σ, 0 < s.time (f t).1) :
    0 < s.time (∫ t in ρ..σ, f t).1 := by
  obtain ⟨L, he⟩ : ∃ L : Pair →L[ℝ] ℝ, ∀ p, s.time p.1 = L p := by
    cases s
    · exact ⟨.fst .., fun _ => rfl⟩
    · exact ⟨-(ContinuousLinearMap.fst ..), fun _ => rfl⟩
  have hp' t (ht : t ∈ Icc ρ σ) : 0 < L (f t) :=
    (he _).symm ▸ hp t (Icc_subset_uIcc ht)
  rw [he, ← L.intervalIntegral_comp_comm hf.intervalIntegrable]
  have hρ := left_mem_Icc.mpr hlt.le
  exact intervalIntegral.integral_pos hlt
    (L.continuous.comp_continuousOn (hf.mono Icc_subset_uIcc))
    (fun t ht => (hp' t (Ioc_subset_Icc_self ht)).le)
    ⟨ρ,hρ,hp' ρ hρ⟩

theorem yaw_zero {f : ℝ → Pair} (hf : ContinuousOn f (uIcc ρ σ))
    (hp : ∀ t ∈ uIcc ρ σ, (f t).2 = 0) :
    (∫ t in ρ..σ, f t).2 = 0 := by
  change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ t in ρ..σ, f t) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hf.intervalIntegrable]
  exact (intervalIntegral.integral_congr (fun t ht => hp t ht)).trans integral_zero

theorem radialFee_pos (hρ : Radial b h j ρ) (hσ : Radial b h j σ) (hlt : ρ < σ) :
    0 < s.time (radialFee s b h j ρ σ).1 := by
  refine duration_pos s hlt (radialRate_continuousOn s hρ hσ) fun r hr => ?_
  have := hρ.uIcc hσ hr
  have hh := div_pos (mul_pos zero_lt_two (pow_pos this.1 2)) (sqrt_pos.2 this.2)
  unfold radialRate
  cases s
  · exact hh
  · simpa only [Side.time_past, div_neg, neg_neg]

theorem radialFee_yaw (hρ : Radial b h 0 ρ) (hσ : Radial b h 0 σ) :
    (radialFee s b h 0 ρ σ).2 = 0 :=
  yaw_zero (radialRate_continuousOn s hρ hσ)
    (fun _ _ => by simp only [radialRate, mul_zero, zero_div])

/-- Parabolic homograph at positive angular momentum, parametrized
by the clock with `d(physical time)/dt = 2ρ³/b`. -/
@[expose] def turnRadius (b j t : ℝ) : ℝ := j/b * cosh t

/-- Positive clock time of a cut above periapse (its negative works too). -/
@[expose] def turnTime (b j ρ : ℝ) : ℝ := arcosh (ρ / (j/b))

/-- Fee derivative for the turning homograph. -/
@[expose] def turnRate (b j t : ℝ) : Pair :=
  (2 * (turnRadius b j t)^3 / b, 2 * (cosh t)⁻¹)

/-- Fee from the incoming cut ρ through periapse to the outgoing cut σ. -/
@[expose] def turnFee (b j ρ σ : ℝ) : Pair :=
  ∫ t in -turnTime b j ρ..turnTime b j σ, turnRate b j t

section
variable (hb : 0 < b) (hj : 0 < j) (hρ : j/b < ρ) (hσ : j/b < σ)
include hb hj

theorem turnRadius_pos (t : ℝ) : 0 < turnRadius b j t :=
  mul_pos (div_pos hj hb) (cosh_pos t)

include hρ

theorem turnRadial : Radial b 0 j ρ := by
  have hp := (div_pos hj hb).trans hρ
  have h : j/ρ < b := (div_lt_iff₀' hp).2 ((div_lt_iff₀ hb).1 hρ)
  refine ⟨hp, ?_⟩
  rw [rad, mul_zero, zero_mul, add_zero]
  exact sub_pos.2 (pow_lt_pow_left₀ h (div_pos hj hp).le two_ne_zero)

theorem turnTime_pos : 0 < turnTime b j ρ :=
  arcosh_pos ((one_lt_div (div_pos hj hb)).2 hρ)

theorem turnTime_cut : turnRadius b j (turnTime b j ρ) = ρ := by
  have hp := div_pos hj hb
  rw [turnRadius, turnTime, cosh_arcosh ((one_lt_div hp).2 hρ).le, mul_div_cancel₀ _ hp.ne']

theorem turnTime_tendsto (hJ : Tendsto J l (𝓝 j)) (hR : Tendsto R l (𝓝 ρ)) :
    Tendsto (fun x => turnTime b (J x) (R x)) l (𝓝 (turnTime b j ρ)) :=
  (continuousOn_arcosh.continuousAt
    (Ici_mem_nhds ((one_lt_div (div_pos hj hb)).2 hρ))).tendsto.comp
    (hR.div (hJ.div_const b) (div_pos hj hb).ne')

omit hb hj hρ in
theorem turnRate_continuous (b : ℝ) : Continuous (Function.uncurry (turnRate b)) := by
  have hc : Continuous (fun x : ℝ × ℝ => cosh x.2) := continuous_cosh.comp continuous_snd
  exact ((((continuous_fst.div_const b).mul hc).pow 3).const_mul 2 |>.div_const b).prodMk
    ((hc.inv₀ fun _ => (cosh_pos _).ne').const_mul 2)

include hσ

theorem turnFee_pos : 0 < (turnFee b j ρ σ).1 := by
  have hc : Continuous (turnRate b j) := (turnRate_continuous b).comp₂
    (continuous_const (y := j)) continuous_id
  exact duration_pos .future
    ((neg_neg_of_pos (turnTime_pos hb hj hρ)).trans (turnTime_pos hb hj hσ))
    hc.continuousOn
    (fun t _ => div_pos (mul_pos zero_lt_two (pow_pos (turnRadius_pos hb hj t) 3)) hb)

theorem turnFee_tendsto (hJ : Tendsto J l (𝓝 j)) (hR : Tendsto R l (𝓝 ρ))
    (hS : Tendsto S l (𝓝 σ)) :
    Tendsto (fun x => turnFee b (J x) (R x) (S x)) l (𝓝 (turnFee b j ρ σ)) := by
  have hc : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ t in -p.2.1..p.2.2, turnRate b p.1 t) :=
    movingIntegral continuous_snd.fst.neg continuous_snd.snd
      (f := fun p : ℝ × ℝ × ℝ => turnRate b p.1)
      (fun _ _ _ => ((turnRate_continuous b).comp₂
        continuous_fst.fst continuous_snd).continuousAt)
  have h := hc.continuousAt.tendsto.comp
    (hJ.prodMk_nhds ((turnTime_tendsto hb hj hρ hJ hR).prodMk_nhds
      (turnTime_tendsto hb hj hσ hJ hS)))
  exact h

end

/-! ## Passage statements -/

variable {o : PFrame}

/-- Germ of transition through a prescribed hop at the homographic motion.
Angular momentum and energy are fixed here. -/
structure Transition (o : PFrame) (s₁ s₂ : Side) (h j ρ σ : ℝ) (fee : Pair)
    (F : W → W) (δ : W → Pair) : Prop where
  zero : F 0 = 0
  fee_zero : δ 0 = fee
  diff : DifferentiableAt ℝ F 0
  fee_diff : DifferentiableAt ℝ δ 0
  hop : ∀ᶠ z in 𝓝 0, Hop o.m h
    (o.slice s₁ ρ h (j,z)) (o.slice s₂ σ h (j, F z)) (δ z)

/-- Group the two growing coordinates then the two decaying coordinates.
Imaginary pair first, as in `W`. -/
@[expose] def groups (o : PFrame) (s : Side) : W ≃L[ℝ] Pair × Pair :=
  ((saddle s o.b o.k₂).prodCongr (saddle s o.b o.k₁)).trans
    (.prodProdProdComm ℝ ℝ ℝ ℝ ℝ)

theorem groups_apply (o : PFrame) (s : Side) (z : W) :
    groups o s z =
      let a := saddle s o.b o.k₂ z.1
      let b := saddle s o.b o.k₁ z.2
      ((a.1,b.1), (a.2,b.2)) := rfl

/-- Cone around the decaying coordinates. -/
@[expose] def Cone (o : PFrame) (s : Side) (ε : ℝ) (z : W) : Prop :=
  ‖(groups o s z).1‖ ≤ ε * ‖(groups o s z).2‖

theorem on_iff (ho : o.Good) : o.On ρ h j 0 ↔ Radial o.b h j ρ := by
  rw [ho.central.on_zero, Radial, rad, ho.b_sq, mul_add, mul_assoc 2 h]

theorem Radial.on (hρ : Radial o.b h j ρ) (ho : o.Good) : o.On ρ h j 0 :=
  (on_iff ho).2 hρ

end

/-- The planar homography theorem. -/
structure HGSpec : Prop where
  /-- Actual radial passage. -/
  radial {o} (ho : PFrame.Good o) (s : Side) {h j ρ σ} :
    Radial o.b h j ρ → Radial o.b h j σ →
    Hop o.m h (o.slice s ρ h (j,0)) (o.slice s σ h (j,0))
      (radialFee s o.b h j ρ σ)
  /-- Linearization of a nonrotating parabolic radial step. -/
  linear {o} (ho : PFrame.Good o) {s : Side} {ρ σ t} (hρ : 0 < ρ)
      (hσ : σ = ρ * exp t) {F δ}
      (hF : Transition o s s 0 0 ρ σ (radialFee s o.b 0 0 ρ σ) F δ) (z : W) :
    Transport s o.b o.k₂ t z.1 (fderiv ℝ F 0 z).1 ∧
    Transport s o.b o.k₁ t z.2 (fderiv ℝ F 0 z).2
  /-- Actual turning passage. -/
  turn {o} (ho : PFrame.Good o) {j ρ σ} (hj : 0 < j)
      (hρ : j/o.b < ρ) (hσ : j/o.b < σ) :
    Hop o.m 0 (o.slice .past ρ 0 (j,0)) (o.slice .future σ 0 (j,0))
      (turnFee o.b j ρ σ)
  /-- Equilateral transversality test through the turn. -/
  separation {o} (ho : PFrame.Good o)
      (h₁ : 0 < o.k₁) (h₂ : 0 < o.k₂) (hs : o.k₁ + o.k₂ = 3)
      {j} (hj : 0 < j) :
    ∃ ε, 0 < ε ∧ ∃ R, j/o.b < R ∧
      ∀ {ρ σ}, R ≤ ρ → R ≤ σ → ∀ {F δ},
        Transition o .past .future 0 j ρ σ (turnFee o.b j ρ σ) F δ →
        ∀ {z}, Cone o .past ε z → Cone o .future ε (fderiv ℝ F 0 z) → z = 0

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
