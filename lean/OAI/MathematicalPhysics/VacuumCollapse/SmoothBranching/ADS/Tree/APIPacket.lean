module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Calibration packets

Estimates and a little calculus of concentrating profiles, for calibration
in the quartic computation of ADS. See especially the symbol extraction in
the forward-kernel argument.

* Single-leg limits for the coherent probe packets (also energy and weighted
  matrix elements).
* Both legs together: dilate by m so centers are fixed, and **keep packets
  unprojected as far as possible**. `Raw p C ξ L F a` means that F is a
  sequence of such packets with principal amplitude a. `Scale p C ξ L` for
  a compatible normalization scale L includes horizontality of ξ and
  nondegeneracy. Given a suitable center C and velocity ξ (`Spot`), the
  projected sequence of some such `F` is exactly the dilated probe pair for
  large m. `L` is shared in linear combinations but **needn't** be shared to
  compute inner products asymptotically.
* Raw packets are localized to all orders, and transform well by differential
  operators, flips, and shear. Normalized so the projected packets are
  asymptotically unit norm for unit amplitude. Zero amplitude gives even
  `O(1/m)` norm after any fixed charge projection.

The contract is `Tree.PacketAPI`. Most names are exported in `Tree.Packet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ContDiff FastInstances FastInstances.Normed Topology Real ComplexConjugate

namespace Packet

/-- Limiting Gaussian normalization factor (one leg, leading center or
momentum v). Rotationally invariant in v. -/
def mass (v : V 4) : ℝ :=
  √((2 * π)⁻¹ * ∫ t : ℝ, Real.exp (-pairing v v * t^2 / 4))

structure Spot (p : ℕ) (C : Pr) (ξ : V 4) : Prop where
  hp : 2 ≤ p
  reg : RegPair C
  hor : Horizontal C.1 ξ
  radial : rad ξ ≠ 0

structure Scale (p : ℕ) (C : Pr) (ξ : V 4) (L : ℕ → ℝ) : Prop extends Spot p C ξ where
  limit : Tendsto (fun m ↦ L m / √(probeScale p m)) atTop
    (𝓝 (mass ξ * mass C.2)⁻¹)

/-- Phase-space displacement parameter *before* dilation. -/
def center (p : ℕ) (C : Pr) (ξ : V 4) (m : ℕ) : Pr × Pr :=
  ((m:ℝ) • C, ((m:ℝ)^p • ξ, 0))

def carry (p : ℕ) (C : Pr) (ξ : V 4) (L : ℕ → ℝ) (m : ℕ) (f : PairFn) : PairFn :=
  L m • dilate m (disp (center p C ξ m) f)

/-- A packet is built with a profile w that depends smoothly on 1/m, and
equals a scalar multiple of the standard Gaussian in the limit. -/
def Raw (p : ℕ) (C : Pr) (ξ : V 4) (L : ℕ → ℝ) (F : ℕ → PairFn) (a : ℂ) : Prop :=
  ∃ w : ℝ → PairFn, RapAt w 0 ∧ w 0 = a • oscVac ∧
    F =ᶠ[atTop] fun m ↦ carry p C ξ L m (w (m:ℝ)⁻¹)

end Packet

open Packet

class PacketAPI : Prop where
  -- Single-leg limits
  high_energy {a ξ} {p : ℕ} : 2 ≤ p → Horizontal a ξ → rad a ≠ 0 → rad ξ ≠ 0 →
    ∀ s : Bool, Tendsto
      (fun m ↦ ip2 (high (mirror s a) (mirror s ξ) p m) (Grav.energy (high a ξ p m)) /
        (m:ℂ)^(2*p))
      atTop (𝓝 (if s then 0 else ↑(pairing ξ ξ / 4)))
  low_weighted {F : V 4 → ℝ} {k : ℕ} :
    Integrable (fun x ↦ F x / (1 + ‖x‖)^k) →
    (∀ t x, F (Spin.phase t x) = F x) → (∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r^2 * F x) →
    ∀ {b}, rad b ≠ 0 → ContinuousAt F b → ∀ s : Bool,
      Tendsto (fun m ↦ (∫ x, conj (low (mirror s b) m x) * low b m x * F x) / (m:ℂ)^2)
        atTop (𝓝 (if s then 0 else (F b : ℂ)))

  -- Probe pair
  probe_raw {p C ξ} : Spot p C ξ → ∃ L F, Scale p C ξ L ∧ Raw p C ξ L F 1 ∧
    ∀ᶠ m in atTop, projectCh (F m) = dilate m (probe C ξ p m)

  -- Transformations
  diff {p C ξ L F a} : Raw p C ξ L F a → 2 ≤ p →
    ∀ {V : Pr → Pr}, V.HasTemperateGrowth →
      Raw p C ξ L (fun m ↦ (probeScale p m)⁻¹ • (fun x ↦ fderiv ℝ (F m) x (V x)))
        (Complex.I * pairing ξ (V C).1 * a)
  mul {p C ξ L F a} : Raw p C ξ L F a →
    ∀ {u : PairFn}, u.HasTemperateGrowth →
      Raw p C ξ L (fun m x ↦ u x * F m x) (u C * a)
  flip {p C ξ L F a} : Raw p C ξ L F a → ∀ s : Signs,
    Raw p (flips s C) (mirror s.1 ξ) L (fun m x ↦ F m (flips s x)) a
  shear {p C ξ L F a} : Raw p C ξ L F a → 2 ≤ p →
    ∀ {H : Mat 2 2}, H.IsSymm →
      Raw p (C.1 + act H ξ, C.2) ξ L (fun m ↦ shear ((probeScale p m)⁻¹ • H) (F m)) a

  -- After projection
  projected {p C ξ L F a} : Raw p C ξ L F a → Scale p C ξ L → ∀ k : Charges,
    ∃ A, ∀ᶠ m in atTop, norm2 (projectAs k (F m)) ≤ A
  projected_zero {p C ξ L F} : Raw p C ξ L F 0 → Scale p C ξ L → ∀ k : Charges,
    ∃ A, ∀ᶠ m : ℕ in atTop, (m:ℝ) * norm2 (projectAs k (F m)) ≤ A
  ip_lim {p C ξ L F a M G b} :
    Raw p C ξ L F a → Raw p C ξ M G b → Scale p C ξ L → Scale p C ξ M →
    Tendsto (fun m ↦ ip2 (G m) (projectCh (F m))) atTop (𝓝 (conj b * a))

  -- Localization without projection
  localize {p C ξ L F a D η M G b} :
    Raw p C ξ L F a → Raw p D η M G b → Scale p C ξ L → Scale p D η M →
    ∀ {u v : PairFn}, u.HasTemperateGrowth → u =ᶠ[𝓝 C] 1 →
      v.HasTemperateGrowth → v =ᶠ[𝓝 D] 1 →
      ∀ {K : PairOp}, RapOp K →
        Tendsto (fun m ↦ form K (F m) (G m) - form K (u * F m) (v * G m)) atTop (𝓝 0)

namespace Packet
export PacketAPI (high_energy low_weighted)
namespace Spot
export PacketAPI (probe_raw)
end Spot
namespace Raw
export PacketAPI (diff mul flip shear projected projected_zero ip_lim localize)
end Raw

/-! ## Helpers -/

variable {p : ℕ} {C : Pr} {ξ : V 4} {L : ℕ → ℝ}

theorem spot (hp : 2 ≤ p) (h : ProbeOK C ξ) : Spot p C ξ :=
  ⟨hp,h.reg,h.hor,h.rad_ne⟩

theorem rad_mirror_ne (h : rad ξ ≠ 0) (s : Bool) : rad (mirror s ξ) ≠ 0 := by
  rwa [← abs_ne_zero, abs_rad_mirror, abs_ne_zero]

theorem mass_mirror (s : Bool) (ξ : V 4) : mass (mirror s ξ) = mass ξ := by
  simp only [mass, pairing_pi, dot_mirror]

theorem Spot.flip (h : Spot p C ξ) (s : Signs) : Spot p (flips s C) (mirror s.1 ξ) :=
  ⟨h.hp,h.reg.flips s,h.hor.mirror _,rad_mirror_ne h.radial s.1⟩

theorem Scale.flip (h : Scale p C ξ L) (s : Signs) : Scale p (flips s C) (mirror s.1 ξ) L :=
  ⟨h.toSpot.flip s, by simpa only [flips, mass_mirror] using h.limit⟩

theorem Scale.move (h : Scale p C ξ L) {a : V 4}
    (ha : RegPair (a, C.2)) (hξ : Horizontal a ξ) : Scale p (a, C.2) ξ L :=
  ⟨⟨h.hp,ha,hξ,h.radial⟩,h.limit⟩

theorem probeScale_tendsto (p : ℕ) : Tendsto (probeScale p) atTop atTop :=
  (tendsto_pow_atTop (by omega : p+1 ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem small_tendsto : Tendsto (fun m : ℕ ↦ (m:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.inv_tendsto_atTop

section
variable (p C ξ L) (m : ℕ)

theorem carry_add (f g : PairFn) :
    carry p C ξ L m (f+g) = carry p C ξ L m f + carry p C ξ L m g := by
  funext x
  simp only [carry, disp_add, dilate, Pi.add_apply, Pi.smul_apply, smul_add]

theorem carry_smul (c : ℂ) (f : PairFn) :
    carry p C ξ L m (c • f) = c • carry p C ξ L m f := by
  funext x
  simp only [carry, disp_smul, dilate, Pi.smul_apply, smul_comm _ c]

theorem carry_zero : carry p C ξ L m 0 = 0 := by
  simpa only [zero_smul] using carry_smul p C ξ L m 0 0

theorem rapid_carry [SchAPI] {f} (hf : Rapid f) (hm : 0 < m) :
    Rapid (carry p C ξ L m f) := by
  let e := Units.mk0 (m:ℝ) (by positivity) • ContinuousLinearEquiv.refl ℝ Pr
  exact (((hf.disp (center p C ξ m)).compCLE e).smul ((m:ℝ)^4)).smul (L m)

end

namespace Raw

variable {F G : ℕ → PairFn} {a b : ℂ}

theorem congr (hf : Raw p C ξ L F a) (h : F =ᶠ[atTop] G) : Raw p C ξ L G a := by
  obtain ⟨w,hw,hw₀,e⟩ := hf
  exact ⟨w,hw,hw₀,h.symm.trans e⟩

theorem add (hf : Raw p C ξ L F a) (hg : Raw p C ξ L G b) :
    Raw p C ξ L (fun m ↦ F m + G m) (a+b) := by
  obtain ⟨w,hw,hw₀,e⟩ := hf
  obtain ⟨v,hv,hv₀,d⟩ := hg
  refine ⟨_,hw.add hv,by rw [hw₀, hv₀, add_smul], ?_⟩
  filter_upwards [e,d] with m hm hm'
  rw [hm, hm', carry_add]

variable [SchAPI]

theorem rapid (hf : Raw p C ξ L F a) : ∀ᶠ m in atTop, Rapid (F m) := by
  obtain ⟨w,hw,_,e⟩ := hf
  filter_upwards [e, small_tendsto.eventually hw.eventually, eventually_gt_atTop 0] with m hm h h'
  rw [hm]
  exact rapid_carry _ _ _ _ _ h.rapid h'

theorem zero : Raw p C ξ L (fun _ ↦ 0) 0 :=
  ⟨_, RapAt.const rapid_zero _, (zero_smul ..).symm, .of_forall fun _ ↦ (carry_zero ..).symm⟩

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℕ → PairFn} {a : ι → ℂ}
    (hf : ∀ i ∈ s, Raw p C ξ L (F i) (a i)) :
    Raw p C ξ L (fun m ↦ ∑ i ∈ s, F i m) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

theorem smul_time (hf : Raw p C ξ L F a) {c : ℝ → ℂ} (hc : c.HasTemperateGrowth) :
    Raw p C ξ L (fun m ↦ c (m:ℝ)⁻¹ • F m) (c 0 * a) := by
  obtain ⟨w,hw,hw₀,e⟩ := hf
  refine ⟨fun t ↦ c t • w t, hw.param_temp_mul
    (hc.comp (ContinuousLinearMap.fst ℝ ℝ Pr).hasTemperateGrowth),
    by simp only [hw₀, smul_smul], ?_⟩
  filter_upwards [e] with m hm
  rw [hm, carry_smul]

theorem smul (hf : Raw p C ξ L F a) (c : ℂ) :
    Raw p C ξ L (fun m ↦ c • F m) (c*a) :=
  hf.smul_time (.const c)

theorem down (hf : Raw p C ξ L F a) :
    Raw p C ξ L (fun m ↦ (probeScale p m)⁻¹ • F m) 0 := by
  have hc : (fun t : ℝ ↦ (↑(t^(p+1)) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.HasTemperateGrowth.pow (f := fun t : ℝ ↦ t) .id' _)
  simpa only [inv_pow, probeScale, zero_pow (Nat.succ_ne_zero p), Complex.coe_smul,
    Complex.ofReal_zero, zero_mul] using hf.smul_time hc

theorem neg (hf : Raw p C ξ L F a) : Raw p C ξ L (fun m ↦ -F m) (-a) := by
  simpa only [neg_one_smul, neg_one_mul] using hf.smul (-1)

theorem sub (hf : Raw p C ξ L F a) (hg : Raw p C ξ L G b) :
    Raw p C ξ L (fun m ↦ F m - G m) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Raw

/-! ## The one-leg Gaussian overlap

Projecting a horizontal coherent beam of phase-space radius of order R,
the norm shrinks by order `R^(-1/2)`. We calculate the positive asymptotic
factor by rescaling the phase angle in the overlap integral.
-/

theorem pairing_pos (h : rad ξ ≠ 0) : 0 < pairing ξ ξ :=
  lt_of_le_of_ne' (pairing_nonneg ξ) fun he ↦ h (by
    rw [(pairing_self_eq_zero _).mp he]
    simp [rad, wedge, reCol, imCol])

theorem mass_pos (h : rad ξ ≠ 0) : 0 < mass ξ := by
  have hξ := pairing_pos h
  have hi : Integrable (fun x : ℝ ↦ Real.exp (-pairing ξ ξ * x^2 / 4)) := by
    simp_rw [show ∀ y, -pairing ξ ξ * y / 4 = -(pairing ξ ξ/4) * y by intro; ring]
    exact integrable_exp_neg_mul_sq (by positivity)
  exact Real.sqrt_pos_of_pos (mul_pos (by positivity)
    (integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hi
      (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'))

theorem angle_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {r : ℝ} (hr : 0 ≤ r) :
    r • (∫ t, f t ∂angle) =
      (2 * π)⁻¹ • ∫ x : ℝ, (Set.Ioc (-π) π).indicator f (r⁻¹ * x) := by
  rw [angle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← integral_indicator measurableSet_Ioc, smul_comm]
  congr 1
  simpa using (Measure.integral_comp_smul_of_nonneg volume
    ((Set.Ioc (-π) π).indicator f) r⁻¹ (hR := inv_nonneg.mpr hr)).symm

namespace Laplace

private theorem cos_limit (x : ℝ) :
    Tendsto (fun r : ℝ ↦ r^2 * (1 - Real.cos (r⁻¹*x))) atTop (𝓝 (x^2 / 2)) := by
  have h : Tendsto (fun r : ℝ ↦ Real.sinc (r⁻¹*x/2)) atTop (𝓝 1) := by
    simpa using! Real.continuous_sinc.continuousAt.tendsto.comp
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const x).div_const 2)
  have he := (h.pow 2).const_mul (x^2/2)
  rw [one_pow, mul_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  let t := r⁻¹*x/2
  have ht : r⁻¹*x = 2*t := by unfold t; ring
  have hx : x = r*(2*t) := by rw [← ht, mul_inv_cancel_left₀ hr.ne']
  have hs : Real.sin t = t * Real.sinc t := by
    rcases eq_or_ne t 0 with e|e
    · simp [e]
    · rw [Real.sinc_of_ne_zero e, mul_div_cancel₀ _ e]
  have hc : 1 - Real.cos (r⁻¹*x) = 2 * Real.sin t ^ 2 := by
    rw [ht, Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq t]
  change x^2 / 2 * Real.sinc t ^ 2 = _
  rw [hc, hs, hx]
  ring

def integrand (d : ℝ) (t : ℝ) : ℂ :=
  cis (4*t) * ↑(Real.exp (-d * (1 - Real.cos t) / 2))

private def cut (d r x : ℝ) : ℂ := (Set.Ioc (-π) π).indicator (integrand d) (r⁻¹*x)

variable {d r : ℕ → ℝ} {s : ℝ}

private theorem cut_lim (hr : Tendsto r atTop atTop)
    (hd : Tendsto (fun m ↦ d m / r m^2) atTop (𝓝 s)) (x : ℝ) :
    Tendsto (fun m ↦ cut (d m) (r m) x) atTop (𝓝 (Real.exp (-s * x^2 / 4) : ℂ)) := by
  have h : Tendsto (fun m ↦ (r m)⁻¹*x) atTop (𝓝 0) := by
    simpa using hr.inv_tendsto_atTop.mul_const x
  have hcis : Tendsto (fun m ↦ cis (4*((r m)⁻¹*x))) atTop (𝓝 1) := by
    have hc : Continuous (fun t ↦ cis (4*t)) := by unfold cis; fun_prop
    simpa using! hc.continuousAt.tendsto.comp h
  have hg := hcis.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((hd.neg.mul ((cos_limit x).comp hr)).div_const 2).rexp)
  rw [one_mul, show -s * (x^2/2) / 2 = -s * x^2 / 4 by ring] at hg
  refine hg.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    h.eventually (Ioc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with m hm hx
  change _ ∈ Set.Ioc (-π) π at hx
  simp only [cut, Set.indicator_of_mem hx, integrand, Function.comp_apply]
  rw [← mul_assoc _ (r m ^ 2), neg_mul, div_mul_cancel₀ _ (by positivity)]

private theorem cut_bound {r d b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hd : b ≤ d/r^2) (x : ℝ) :
    ‖cut d r x‖ ≤ Real.exp (-(b/π^2) * x^2) := by
  by_cases hx : r⁻¹*x ∈ Set.Ioc (-π) π
  · have h := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hx.1.le,hx.2⟩)
    have he := mul_le_mul ((le_div_iff₀ (by positivity)).mp hd)
      (le_sub_comm.mp h) (by positivity)
      ((mul_nonneg hb (sq_nonneg r)).trans ((le_div_iff₀ (by positivity)).mp hd))
    rw [show b * r^2 * (2/π^2 * (r⁻¹*x)^2) = 2 * (b/π^2) * x^2 by field_simp] at he
    rw [cut, Set.indicator_of_mem hx, integrand, norm_mul, norm_cis, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith only [he]
  · rw [cut, Set.indicator_of_notMem hx, norm_zero]
    exact (Real.exp_pos _).le

private theorem sq_limit (hr : Tendsto r atTop atTop)
    (hd : Tendsto (fun m ↦ d m / r m^2) atTop (𝓝 s)) (hs : 0 < s) :
    Tendsto (fun m ↦ r m • ∫ t, integrand (d m) t ∂angle) atTop
      (𝓝 (↑((2*π)⁻¹ * ∫ x : ℝ, Real.exp (-s * x^2 / 4)) : ℂ)) := by
  have hr' := hr.eventually (eventually_gt_atTop 0)
  rw [Complex.ofReal_mul, ← Complex.real_smul, ← integral_complex_ofReal]
  have h : Tendsto (fun m ↦ ∫ x, cut (d m) (r m) x) atTop
      (𝓝 (∫ x : ℝ, (Real.exp (-s * x^2 / 4) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun m ↦ ?_) ?_
      (integrable_exp_neg_mul_sq (b := (s/2)/π^2) (by positivity)) (.of_forall (cut_lim hr hd))
    · have hi : Continuous (integrand (d m)) := by unfold integrand cis; fun_prop
      exact ((hi.measurable.indicator measurableSet_Ioc).comp
        (measurable_const.mul measurable_id')).aestronglyMeasurable
    · filter_upwards [hr', hd.eventually (le_mem_nhds (half_lt_self hs))] with m hm h
      exact .of_forall (cut_bound hm (half_pos hs).le h)
  refine (h.const_smul _).congr' ?_
  filter_upwards [hr'] with m hm
  exact (angle_scale _ hm.le).symm

theorem norm_limit {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hsq : ∀ m, (↑(a m ^ 2) : ℂ) = ∫ t, integrand (d m) t ∂angle)
    (hr : Tendsto r atTop atTop)
    (hd : Tendsto (fun m ↦ d m / r m^2) atTop (𝓝 (pairing ξ ξ))) (hξ : rad ξ ≠ 0) :
    Tendsto (fun m ↦ √(r m) * a m) atTop (𝓝 (mass ξ)) := by
  have h := sq_limit hr hd (pairing_pos hξ)
  simp_rw [← hsq, Complex.real_smul, ← Complex.ofReal_mul] at h
  have h' := (Complex.continuous_re.continuousAt.tendsto.comp h).sqrt
  simp only [Function.comp_def, Complex.ofReal_re] at h'
  refine h'.congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop 0)] with m hm
  rw [Real.sqrt_mul hm, Real.sqrt_sq (ha m)]

end Laplace

/-! ### Horizontal overlap -/

open Spin (phase phase_add phase_zero phase_smul dot_phase)

private theorem phase_neg_phase (t : ℝ) (a : V 4) : phase (-t) (phase t a) = a := by
  rw [← phase_add, neg_add_cancel, phase_zero]

theorem phase_distance (t : ℝ) (a : V 4) :
    pairing (a - phase t a) (a - phase t a) = 2 * pairing a a * (1 - Real.cos t) := by
  have h : Horizontal a a := (horizontal_iff ..).mpr ⟨1, Matrix.isSymm_one, one_act _⟩
  rw [pairing_sub_left, pairing_sub_right, pairing_sub_right,
    pairing_comm (phase t a) a, pairing_pi, pairing_pi, pairing_pi, dot_phase, h.dot_phase]
  ring

theorem twist_coherent (a ξ : V 4) (t : ℝ) :
    Grav.twist t (Grav.coherent a ξ) =
      cis (4*t) • Grav.coherent (phase (-t) a) (phase (-t) ξ) := by
  funext z
  rw [Grav.twist, show cis t ^ 4 = cis (4*t) by simpa using (cis_nat_mul t 4).symm,
    Pi.smul_apply, smul_eq_mul, Grav.coherent, Grav.coherent,
    ← dot_phase (-t) (phase t z - a), ← dot_phase (-t) ξ]
  simp only [(lin_phase _).map_sub, phase_neg_phase, phase_smul]

private theorem skew_high {a : V 4} (h : Horizontal a ξ) (m n t : ℝ) :
    pairing (m • a) (phase t (n • ξ)) = pairing (n • ξ) (phase t (m • a)) := by
  rw [phase_smul, phase_smul, smul_pairing, smul_pairing, pairing_smul, pairing_smul,
    pairing_comm a, pairing_pi, pairing_pi, ← dot_phase (-t) (phase t ξ),
    phase_neg_phase, h.dot_phase, h.dot_phase, Real.cos_neg, mul_left_comm m n]

theorem ip_pieces [SchAPI] {f g : GravOsc} (hf : Rapid f) (hg : Rapid g) :
    ip2 (Grav.proj f) (Grav.proj g) = ∫ t, ip2 f (Grav.twist t g) ∂angle := by
  rw [Grav.ip2_proj_proj hf hg, Grav.ip2_proj hf hg,
    ← hf.rapObs_ip2.integral (Grav.rapInt_twist hg), funext (Grav.proj_apply_angle g)]

variable [SchAPI] [OscAPI]

/-- Projected norm for the given beam center. -/
def weight (a ξ : V 4) : ℝ := norm2 (Grav.proj (Grav.coherent a ξ))

private theorem weight_sq {a : V 4}
    (h : ∀ t, pairing a (phase t ξ) = pairing ξ (phase t a)) :
    (↑(weight a ξ ^ 2) : ℂ) =
      ∫ t, Laplace.integrand (pairing a a + pairing ξ ξ) t ∂angle := by
  have hr := Grav.rapid_coherent a ξ
  rw [weight, ← ip2_self, ip_pieces hr hr]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [twist_coherent, ip2_smul_right, Grav.coherent_eq, Grav.coherent_eq,
    ip2_disp_oscVac, Laplace.integrand, Complex.ofReal_exp]
  simp only [dispPair, h, sub_self, Complex.ofReal_zero, mul_zero, zero_div, add_zero,
    pairing_prod, Prod.fst_sub, Prod.snd_sub, phase_distance, Real.cos_neg]
  congr 2
  push_cast
  ring

theorem low_norm_asym {b : V 4} (h : rad b ≠ 0) :
    Tendsto (fun m : ℕ ↦ √(m:ℝ) * weight ((m:ℝ) • b) 0) atTop (𝓝 (mass b)) := by
  refine Laplace.norm_limit (fun _ ↦ norm2_nonneg _) (fun m ↦ weight_sq fun t ↦ ?_)
    tendsto_natCast_atTop_atTop ?_ h
  · rw [(lin_phase t).map_zero, pairing_zero, zero_pairing]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [smul_pairing, pairing_smul, pairing_zero, add_zero, ← mul_assoc, ← sq,
      mul_div_cancel_left₀ _ (by positivity)]

omit [SchAPI] [OscAPI] in
theorem tendsto_nat_over_pow (hp : 2 ≤ p) :
    Tendsto (fun m : ℕ ↦ (m:ℝ)/(m:ℝ)^p) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop (by omega : p-1 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  symm
  change _ = ((m:ℝ)^(p-1))⁻¹
  rw [pow_sub₀ _ (by positivity) (by omega), pow_one]
  simp [div_eq_mul_inv]

theorem high_norm_asym {a : V 4} (hp : 2 ≤ p) (hor : Horizontal a ξ) (h : rad ξ ≠ 0) :
    Tendsto (fun m : ℕ ↦ √((m:ℝ)^p) * weight ((m:ℝ) • a) ((m:ℝ)^p • ξ)) atTop
      (𝓝 (mass ξ)) := by
  refine Laplace.norm_limit (fun _ ↦ norm2_nonneg _) (fun _ ↦ weight_sq (skew_high hor _ _))
    ((tendsto_pow_atTop (by omega : p ≠ 0)).comp tendsto_natCast_atTop_atTop) ?_ h
  have h₁ := (((tendsto_nat_over_pow hp).pow 2).mul_const (pairing a a)).add_const (pairing ξ ξ)
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [smul_pairing, pairing_smul, smul_pairing, pairing_smul]
  field_simp

theorem state_coherent (a ξ : V 4) : Grav.State (coherent a ξ) :=
  (Grav.state_proj (Grav.rapid_coherent ..)).smul _

theorem state_high (a ξ : V 4) (p m : ℕ) : Grav.State (high a ξ p m) :=
  state_coherent ..

theorem state_low (b : V 4) (m : ℕ) : Grav.State (low b m) :=
  state_coherent ..

omit [SchAPI] [OscAPI] in
theorem norm2_coherent {a ξ : V 4} (h : 0 < weight a ξ) : norm2 (coherent a ξ) = 1 := by
  unfold coherent
  change norm2 ((weight a ξ)⁻¹ • _) = _
  rw [← Complex.coe_smul, norm2_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ h.ne'

/-- Position `m • a`, momentum `v m`, norm divisor shrinking like `m^(-p/2)`. -/
def Normalized (p : ℕ) (a : V 4) (v : ℕ → V 4) :=
  ∃ B : ℝ, 0 < B ∧
    Tendsto (fun m : ℕ ↦ √((m:ℝ)^p) * weight ((m:ℝ) • a) (v m)) atTop (𝓝 B)

theorem normalized_high {a : V 4} (hp : 2 ≤ p) (hor : Horizontal a ξ) (h : rad ξ ≠ 0) :
    Normalized p a (fun m ↦ (m:ℝ)^p • ξ) :=
  ⟨_, mass_pos h, high_norm_asym hp hor h⟩

theorem normalized_low {b : V 4} (h : rad b ≠ 0) :
    Normalized 1 b (fun _ ↦ 0) :=
  ⟨_, mass_pos h, by simpa only [pow_one] using low_norm_asym h⟩

section
omit [SchAPI] [OscAPI]
variable {a : V 4} {v : ℕ → V 4}

theorem Normalized.pos (h : Normalized p a v) : ∀ᶠ m : ℕ in atTop, 0 < weight ((m:ℝ) • a) (v m) := by
  obtain ⟨_,hB,h⟩ := h
  filter_upwards [h.eventually (lt_mem_nhds hB)] with m hm
  exact pos_of_mul_pos_right hm (by positivity)

theorem Normalized.norm (h : Normalized p a v) :
    ∀ᶠ m : ℕ in atTop, norm2 (coherent ((m:ℝ) • a) (v m)) = 1 :=
  h.pos.mono (fun _ ↦ norm2_coherent)

theorem Normalized.bound (h : Normalized p a v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      (weight ((m:ℝ) • a) (v m))⁻¹ ≤ C * √((m:ℝ)^p) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨_, inv_pos.mpr (half_pos hB), ?_⟩
  filter_upwards [h.eventually (le_mem_nhds (half_lt_self hB))] with m hm
  rw [inv_eq_one_div, div_le_iff₀
    (pos_of_mul_pos_right ((half_pos hB).trans_le hm) (by positivity)),
    mul_assoc, le_inv_mul_iff₀ (half_pos hB), mul_one]
  exact hm

theorem Normalized.poly (h : Normalized p a v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, (weight ((m:ℝ) • a) (v m))⁻¹ ≤ C * (m:ℝ)^p := by
  obtain ⟨C,hC,h⟩ := h.bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with m hm hm1
  have hp : 1 ≤ (m:ℝ)^p := one_le_pow₀ (by exact_mod_cast hm1)
  exact hm.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hp (by decide)⟩) hC.le)

end

theorem norm_high {a : V 4} (hp : 2 ≤ p) (hor : Horizontal a ξ) (h : rad ξ ≠ 0) :
    ∀ᶠ m in atTop, norm2 (high a ξ p m) = 1 :=
  (normalized_high hp hor h).norm

theorem norm_low {b : V 4} (h : rad b ≠ 0) :
    ∀ᶠ m in atTop, norm2 (low b m) = 1 :=
  (normalized_low h).norm

/-! ### Orthogonality for position separation -/

omit [SchAPI] in
private theorem ip_twist_bound (a b v w : V 4) (r t : ℝ)
    (h : 4 ≤ r * pairing (a-phase (-t) b) (a-phase (-t) b)) (hr : 0 ≤ r) :
    ‖ip2 (Grav.coherent (r • a) v) (Grav.twist t (Grav.coherent (r • b) w))‖ ≤
      Real.exp (-r) := by
  rw [twist_coherent, ip2_smul_right, norm_mul, norm_cis, one_mul, Grav.coherent_eq,
    Grav.coherent_eq, ip2_disp_oscVac, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_div,
    add_zero, pairing_prod, Prod.fst_sub, Prod.snd_sub, phase_smul, ← smul_sub, smul_pairing,
    pairing_smul]
  linarith only [mul_le_mul_of_nonneg_left h hr, pairing_nonneg (v - phase (-t) w)]

private theorem ip_off {a b : V 4} (h : ∀ t, a ≠ phase t b) :
    ∀ᶠ m : ℕ in atTop, ∀ v w : V 4,
      ‖ip2 (Grav.proj (Grav.coherent ((m:ℝ) • a) v))
        (Grav.proj (Grav.coherent ((m:ℝ) • b) w))‖ ≤ Real.exp (-↑m) := by
  let g (t : ℝ) := pairing (a - phase (-t) b) (a - phase (-t) b)
  have hg : Continuous g :=
    have hv : Continuous (fun t ↦ a - phase (-t) b) :=
      continuous_const.sub (continuous_phase.comp (continuous_id.neg.prodMk continuous_const))
    (pairingL.continuous.comp hv).clm_apply hv
  obtain ⟨t₀,_,hmin⟩ := (isCompact_Icc (a := -π) (b := π)).exists_isMinOn
    ⟨0,(neg_nonpos.mpr Real.pi_pos.le),Real.pi_pos.le⟩ hg.continuousOn
  have hpos : 0 < g t₀ := lt_of_le_of_ne' (pairing_nonneg _) fun he ↦
    h _ (sub_eq_zero.mp ((pairing_self_eq_zero _).mp he))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/g t₀))]
    with m hm v w
  rw [ip_pieces (Grav.rapid_coherent ..) (Grav.rapid_coherent ..)]
  refine (norm_integral_le_of_norm_le_const (ae_angle.mono fun t ht ↦
    ip_twist_bound _ _ _ _ _ _ (((div_le_iff₀ hpos).mp hm).trans
      (mul_le_mul_of_nonneg_left (hmin ht) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))).trans ?_
  simp

theorem Normalized.ip {q : ℕ} {a b : V 4} {v w : ℕ → V 4}
    (ha : Normalized p a v) (hb : Normalized q b w) (h : ∀ t, a ≠ phase t b) :
    Tendsto (fun m : ℕ ↦ ip2 (coherent ((m:ℝ) • a) (v m)) (coherent ((m:ℝ) • b) (w m)))
      atTop (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := ha.poly
  obtain ⟨B,hB,hb⟩ := hb.poly
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p+q)).comp
    tendsto_natCast_atTop_atTop).const_mul (A*B)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [ha, hb, ip_off h] with m ham hbm hm
  simp only [Function.comp_apply, pow_add, coherent]
  rw [← Complex.coe_smul, ← Complex.coe_smul _ (Grav.proj (Grav.coherent (_ • b) _)),
    ip2_smul_left, ip2_smul_right, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm2_nonneg _)),
    Real.norm_of_nonneg (inv_nonneg.mpr (norm2_nonneg _)), ← mul_assoc (_ * _), mul_mul_mul_comm A B]
  rw [mul_assoc (_ * _)]
  exact mul_le_mul ham (mul_le_mul hbm (hm ..) (norm_nonneg _) (by positivity))
    (mul_nonneg (inv_nonneg.mpr (norm2_nonneg _)) (norm_nonneg _)) (by positivity)

omit [SchAPI] [OscAPI] in
theorem mirror_not_phase (h : rad ξ ≠ 0) (t : ℝ) : mirror true ξ ≠ phase t ξ := by
  intro e
  have he := congrArg rad e
  rw [rad_mirror_true, rad_phase] at he
  exact h (by linarith only [he])

theorem ip_high {a : V 4} (hp : 2 ≤ p) (hor : Horizontal a ξ) (ha : rad a ≠ 0)
    (h : rad ξ ≠ 0) (s : Bool) :
    Tendsto (fun m ↦ ip2 (high (mirror s a) (mirror s ξ) p m) (high a ξ p m))
      atTop (𝓝 (if s then 0 else 1)) := by
  cases s
  · simp only [mirror_false, ip2_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [norm_high hp hor h] with m hm
    simp [hm]
  · exact (normalized_high hp (hor.mirror true) (rad_mirror_ne h true)).ip
      (normalized_high hp hor h) (mirror_not_phase ha)

theorem ip_low {b : V 4} (h : rad b ≠ 0) (s : Bool) :
    Tendsto (fun m ↦ ip2 (low (mirror s b) m) (low b m))
      atTop (𝓝 (if s then 0 else 1)) := by
  cases s
  · simp only [mirror_false, ip2_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [norm_low h] with m hm
    simp [hm]
  · exact (normalized_low (rad_mirror_ne h true)).ip (normalized_low h) (mirror_not_phase h)

/-! ### The probe pair -/

theorem rapid_probe (C : Pr) (ξ : V 4) (p m : ℕ) : Rapid (probe C ξ p m) :=
  rapid_tensor (state_high ..).rapid (state_low ..).rapid

theorem charged_probe (C : Pr) (ξ : V 4) (p m : ℕ) : Charged weights (probe C ξ p m) :=
  charged_tensor (state_high ..).chiral (state_low ..).chiral

theorem projectCh_probe (C : Pr) (ξ : V 4) (p m : ℕ) : projectCh (probe C ξ p m) = probe C ξ p m :=
  (charged_probe C ξ p m).projectAs_eq

theorem Spot.probe_norm (h : Spot p C ξ) : ∀ᶠ m in atTop, norm2 (probe C ξ p m) = 1 := by
  filter_upwards [norm_high h.hp h.hor h.radial, norm_low h.reg.snd] with m hm hm'
  rw [probe, norm_tensor, hm, hm', mul_one]

omit [SchAPI] [OscAPI] in
theorem mirror_not_phase' {a b : V 4} (h : tang a ≠ tang b) (s : Bool) (t : ℝ) :
    mirror s a ≠ phase t b := by
  intro e
  have he := congrArg tang e
  rw [tang_mirror, tang_phase] at he
  exact h he

open scoped CartVolume in
theorem Spot.probe_ip (h : Spot p C ξ) (s : Signs) :
    Tendsto (fun m ↦ ip2 (probe (flips s C) (mirror s.1 ξ) p m) (project (probe C ξ p m)))
      atTop (𝓝 (if s = noFlips then (2:ℂ)⁻¹ else 0)) := by
  simp_rw [project, projectCh_probe, symmetrize, ip2_smul_right,
    (rapid_probe ..).ip2_add_right (rapid_probe ..) (rapid_exchange (rapid_probe ..)),
    probe, exchange_tensor, ip2_tensor_tensor]
  have h' := h.flip s
  have hh := normalized_high h.hp h.hor h.radial
  have hh' := normalized_high h'.hp h'.hor h'.radial
  have hl := normalized_low h.reg.snd
  have hl' := normalized_low h'.reg.snd
  have e := hh'.ip hl (mirror_not_phase' h.reg.ne s.1)
  have e' := hl'.ip hh (mirror_not_phase' h.reg.ne.symm s.2)
  have h₁ := (ip_high h.hp h.hor h.reg.fst h.radial s.1).mul (ip_low h.reg.snd s.2)
  have hz : (2:ℂ)⁻¹ * ((if s.1 then 0 else 1) * (if s.2 then 0 else 1) + 0 * 0) =
      if s = noFlips then 2⁻¹ else 0 := by
    rcases s with ⟨_ | _, _ | _⟩ <;> simp [noFlips]
  rw [← hz]
  exact (h₁.add (e.mul e')).const_mul _

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
