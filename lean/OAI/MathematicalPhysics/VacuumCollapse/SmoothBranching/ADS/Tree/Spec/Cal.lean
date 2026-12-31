module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Packet.Proof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Principal asymptotics

Scale the angular variable by `S`, to `t ∈ [0, S * π/2]`, writing
`v = S sin(t/S)`. Let normalized input be a joint approximate
Casimir eigenvector with eigenvalues `(Sx)², (Sy)²` and relative
error `ε` (including a multiple of `1/S`).

Compare a radial matrix coefficient to the value at zero times
`J₀(tx)`. The difference `h` satisfies
`h'' + v'/v h' + x² h = O(ε)`.
Energy hence gives `h' = O(ε t)`, `h = O(ε t²)`. This suffices to
replace angular powers against the cubic pole. For the simple pole
we use integration by parts:
`x² h = -v (h'/v)' + O(ε)`.

Both numerator errors cost `O(ε)` against the simple pole (apart
from a total derivative contribution). We work above some tiny
`t = S⁻ᴺ`, at integral cost `O(ε log S)`; below this we ask only a
polynomial seminorm growth condition on the input.

After general two-scale estimates (`Asym`), `Cal` verifies hypotheses
by the packet calculus and concludes the required probe limits for both
compressed operators (`Cal.main`, `Cal.cone`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped FastComplex
open Spin

attribute [local irreducible] spn

namespace Asym
open scoped RealArith

open Set intervalIntegral Pack.Bessel

variable {S T x y t ε : ℝ} {F G : FibFn}

/-! ## ODE estimate -/

theorem energy {f g a : ℝ → ℂ} {b : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (g u) u)
    (dd : ∀ u, HasDerivAt g (a u) u) (h0 : f 0 = 0) (h1 : g 0 = 0)
    (ht : 0 ≤ t) (he : 0 ≤ ε)
    (heq : ∀ u ∈ Ioc 0 t, 0 ≤ b u ∧ ‖a u + b u • g u + x^2 • f u‖ ≤ ε) :
    ‖g t‖ ≤ 2*ε*t ∧ ‖f t‖ ≤ 2*ε*t^2 := by
  have cg : Continuous (fun u ↦ ‖g u‖) :=
    (continuous_iff_continuousAt.mpr (fun u ↦ (dd u).continuousAt)).norm
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) cg.continuousOn
  have bd : ‖g s‖ ≤ 2*ε*t := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, h1, norm_zero]
      positivity
    let E u := ‖g u‖ ^ 2 + x^2 * ‖f u‖^2
    let D u := 2 * inner ℝ (g u) (a u) + x^2 * (2 * inner ℝ (f u) (g u))
    have der (u) : HasDerivAt E (D u) u :=
      (dd u).norm_sq.add ((hd u).norm_sq.const_mul _)
    obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope E D h
      (fun u _ ↦ (der u).continuousAt.continuousWithinAt) (fun u _ ↦ der u)
    rw [show E 0 = 0 by simp [E, h0,h1], sub_zero, sub_zero] at eq
    have hut := hu.2.le.trans hs.2
    obtain ⟨hb,hb'⟩ := heq u ⟨hu.1,hut⟩
    have hi := (real_inner_le_norm (g u) _).trans
      (mul_le_mul (hm ⟨hu.1.le,hut⟩) hb' (norm_nonneg _) (norm_nonneg _))
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (f u)] at hi
    have db : E s / s ≤ 2 * ‖g s‖ * ε := by
      rw [← eq]
      unfold D
      rarith [hi, hb * sq_nonneg ‖g u‖]
    have z := ((div_le_iff₀ h).mp db).trans
      (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    unfold E at z
    by_contra! hc
    have hp := lt_of_le_of_lt (by positivity : 0 ≤ 2*ε*t) hc
    rarith [z, sq_nonneg x * sq_nonneg ‖f s‖, hp * hc]
  refine ⟨(hm (right_mem_Icc.mpr ht)).trans bd, ?_⟩
  have z := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ ↦ (hd u).hasDerivWithinAt)
    (fun u hu ↦ (hm (Ico_subset_Icc_self hu)).trans bd) t (right_mem_Icc.mpr ht)
  simpa [h0, sq, mul_assoc] using z

/-! ## Trigonometric bounds -/

def topAngle (S : ℝ) := S * (π/2)
def v (S t : ℝ) := S * Real.sin (t*S⁻¹)
def drift (S t : ℝ) := Real.cos (t*S⁻¹) * (v S t)⁻¹
def weight (S t : ℝ) := (max (1/2) (Real.sinc (t*S⁻¹)))⁻¹

theorem weight_cont (S) : Continuous (weight S) :=
  (continuous_const.max (Real.continuous_sinc.comp (continuous_id'.mul continuous_const))).inv₀
    (fun _ ↦ ne_of_gt (lt_max_of_lt_left (by norm_num)))

theorem weight_bound (S t) : 0 < weight S t ∧ weight S t ≤ 2 :=
  ⟨inv_pos.mpr (lt_max_of_lt_left (by norm_num)), by
    apply le_trans (b := (1/2 : ℝ)⁻¹) _ (by norm_num)
    exact inv_anti₀ (by norm_num) (le_max_left _ _)⟩

theorem deriv_v (h : 0 < S) (t) : HasDerivAt (v S) (Real.cos (t*S⁻¹)) t := by
  convert! ((hasDerivAt_id' t).mul_const S⁻¹).sin.const_mul S using 1
  field_simp

structure GoodTime (S t : ℝ) : Prop where
  scale : 0 < S
  pos : 0 < t
  le : t ≤ topAngle S

namespace GoodTime
variable (h : GoodTime S t)
include h

theorem arg : t*S⁻¹ ∈ Ioc 0 (π/2) :=
  ⟨mul_pos h.pos (inv_pos.mpr h.scale), by
    rw [← div_eq_mul_inv, div_le_iff₀ h.scale, mul_comm]
    exact h.le⟩

theorem arg_le : t*S⁻¹ ≤ 2 := by rarith [h.arg.2, Real.pi_le_four]

theorem arg' : t*S⁻¹ ∈ Ioo 0 π :=
  ⟨h.arg.1, by rarith [h.arg.2, Real.pi_pos]⟩

theorem sine : 0 < Real.sin (t*S⁻¹) :=
  Real.sin_pos_of_pos_of_lt_pi h.arg'.1 h.arg'.2

theorem cos_nonneg : 0 ≤ Real.cos (t*S⁻¹) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by rarith [h.arg.1, Real.pi_pos]) h.arg.2

theorem vp : 0 < v S t := mul_pos h.scale h.sine

theorem w_eq : weight S t = t * (v S t)⁻¹ := by
  unfold weight
  have r := Real.mul_le_sin h.arg.1.le h.arg.2
  rw [Real.sinc_of_ne_zero h.arg.1.ne', max_eq_right]
  · simp [v]; ring
  refine (le_div_iff₀ h.arg.1).mpr (le_trans (mul_le_mul_of_nonneg_right ?_ h.arg.1.le) r)
  rw [le_div_iff₀ Real.pi_pos]
  rarith [Real.pi_le_four]

theorem vw : v S t * weight S t = t := by
  rw [h.w_eq]; field_simp [h.vp.ne']

theorem w_err : 0 ≤ weight S t - 1 ∧ weight S t - 1 ≤ (t*S⁻¹)^2 := by
  have e : weight S t * Real.sin (t*S⁻¹) = t*S⁻¹ := by
    rw [h.w_eq, v]
    rw [mul_inv_rev]
    rarith [inv_mul_cancel₀ h.sine.ne' * (t*S⁻¹)]
  obtain ⟨p,b⟩ := weight_bound S t
  constructor
  · apply nonneg_of_mul_nonneg_left _ h.sine
    rarith [e, Real.sin_lt h.arg.1]
  · apply le_of_mul_le_mul_left _ h.arg.1
    rarith [Real.sin_ge_sub_cube h.arg.1.le * p, e, b * pow_pos h.arg.1 3, pow_pos h.arg.1 3]

theorem w_small : |weight S t - 1| ≤ 2*(t*S⁻¹) := by
  rw [abs_of_nonneg h.w_err.1]
  rarith [h.w_err.2, h.arg_le * h.arg.1]

theorem drift_nonneg : 0 ≤ drift S t := mul_nonneg h.cos_nonneg (inv_pos.mpr h.vp).le

omit h in
theorem drift_eq : drift S t = Real.cot (t*S⁻¹)*S⁻¹ := by
  simp [drift, v, Real.cot_eq_cos_div_sin]; ring

theorem drift_err : |drift S t - t⁻¹| ≤ 2*S⁻¹ := by
  apply le_of_mul_le_mul_right _ h.pos
  nth_rw 3 [← abs_of_pos h.pos]
  rw [← abs_mul, drift, sub_mul, mul_assoc,
    mul_comm (v S t)⁻¹, ← h.w_eq, inv_mul_cancel₀ h.pos.ne', abs_le]
  obtain ⟨p,_⟩ := weight_bound S t
  constructor
  · rarith [h.w_err.1 * h.cos_nonneg, Real.one_sub_sq_div_two_le_cos (x := t*S⁻¹),
      h.arg_le * h.arg.1, h.arg.1]
  · rarith [(abs_le.mp h.w_small).2, Real.cos_le_one (t*S⁻¹) * p]

theorem w_le : t * (v S t)⁻¹ ≤ 2 := h.w_eq ▸ (weight_bound S t).2

theorem invsq : |(v S t)⁻¹^2 - t⁻¹^2| ≤ 3*(S⁻¹)^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pos)
  rw [show ∀ a, |a| * t^2 = |a*t^2| from fun a : ℝ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]]
  rw [sub_mul, ← mul_pow, mul_comm (v S t)⁻¹, ← h.w_eq, ← mul_pow,
    inv_mul_cancel₀ h.pos.ne', one_pow]
  obtain ⟨p,b⟩ := weight_bound S t
  rw [abs_of_nonneg (by rarith [h.w_err.1 * p, h.w_err.1])]
  rarith [b * h.w_err.1, h.w_err.2]

end GoodTime

/-! ## Comparison notation -/

def Approx (c : ℝ) (z w : ℂ) := ‖z-w‖ ≤ c

namespace Approx
variable {a b : ℝ} {z w u r : ℂ}

theorem exact (z) : Approx 0 z z := by simp [Approx]

theorem enlarge (h : Approx a z w) (hb : a ≤ b) : Approx b z w := le_trans h hb

theorem rearr (h : Approx a z w) (e : u - r = z - w) : Approx a u r := by
  rw [Approx,e]; exact h

theorem symm (h : Approx a z w) : Approx a w z := by
  rw [Approx,norm_sub_rev]; exact h

theorem trans (h : Approx a z w) (k : Approx b w u) : Approx (a+b) z u :=
  (norm_sub_le_norm_sub_add_norm_sub z w u).trans (add_le_add h k)

theorem add (h : Approx a z w) (k : Approx b u r) : Approx (a+b) (z+u) (w+r) :=
  (h.rearr (u := z+u) (r := w+u) (by abel)).trans (k.rearr (by abel))

theorem sub (h : Approx a z w) (k : Approx b u r) : Approx (a+b) (z-u) (w-r) :=
  (h.add k.symm).rearr (by abel)

theorem scale (h : Approx a z w) (c : ℝ) (hc : 0 ≤ c := by positivity) :
    Approx (c*a) (c • z) (c • w) := by
  rw [Approx, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h hc

theorem contract (h : Approx a z w) {c : ℝ} (hc : |c| ≤ 1) :
    Approx a (c • z) (c • w) := by
  rw [Approx, ← smul_sub, norm_smul]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hc) h

theorem unit (h : ‖z‖ ≤ 1) (hab : |x-y| ≤ a) :
    Approx a (x • z) (y • z) := by
  rw [Approx, ← sub_smul, norm_smul]
  exact le_trans (mul_le_of_le_one_right (norm_nonneg _) h) hab

end Approx

/-! ## Quasimodes -/

structure Test (F : FibFn) : Prop where
  rapid : Rapid F
  weight : WeightZero F
  size : Spec.size F ≤ 1

def residual (d : Bool) (S x : ℝ) (F : FibFn) :=
  S⁻¹^2 • Cas d F - x^2 • F

structure Quasi (d : Bool) (S x ε : ℝ) (F : FibFn) : Prop extends Test F where
  scale : 1 ≤ S
  pos : 0 < x
  scale_err : S⁻¹ ≤ ε
  err' : x*S⁻¹ ≤ ε
  small : Spec.size (residual d S x F) ≤ ε

def wave (d : Bool) (S : ℝ) (F G : FibFn) (t : ℝ) :=
  ip G (A d (t*S⁻¹) F)

def diff (d : Bool) (S x : ℝ) (F G : FibFn) (t : ℝ) :=
  wave d S F G t - J (t*x) • ip G F

def flux (d : Bool) (S x : ℝ) (F G : FibFn) (t : ℝ) :=
  (v S t)⁻¹ • deriv (diff d S x F G) t

variable {d : Bool}

section
variable [SchAPI]

theorem Test.avg (g : Test G) (d t) : Test (A d t G) :=
  ⟨rapid_A _ _ g.rapid, g.weight.avg g.rapid d t, (size_A d t g.rapid).trans g.size⟩

theorem ip_le_size {G} (g : Rapid G) (s : Spec.size G ≤ 1) (f : Rapid F) :
    ‖ip G F‖ ≤ Spec.size F :=
  (ip_le g f).trans (mul_le_of_le_one_left (size_nonneg _) s)

theorem Test.le (g : Test G) (f : Test F) : ‖ip G F‖ ≤ 1 :=
  (ip_le_size g.rapid g.size f.rapid).trans f.size
end

structure Close (S x ε : ℝ) (h : ℝ → ℂ) : Prop where
  nonneg : 0 ≤ ε
  even u : h (-u) = h u
  zero : h 0 = 0
  d₁ u : HasDerivAt h (deriv h u) u
  d₂ u : HasDerivAt (deriv h) (deriv (deriv h) u) u
  eqn u : GoodTime S u →
    ‖deriv (deriv h) u + drift S u • deriv h u + x^2 • h u‖ ≤ 3*ε

namespace Close
variable {h : ℝ → ℂ}

theorem mk' (g a : ℝ → ℂ) (he : 0 ≤ ε) (heven : ∀ u, h (-u) = h u) (hz : h 0 = 0)
    (hd : ∀ u, HasDerivAt h (g u) u) (dd : ∀ u, HasDerivAt g (a u) u)
    (eqn : ∀ u, GoodTime S u → ‖a u + drift S u • g u + x^2 • h u‖ ≤ 3*ε) :
    Close S x ε h := by
  obtain rfl : deriv h = g := funext fun u ↦ (hd u).deriv
  obtain rfl : deriv (deriv h) = a := funext fun u ↦ (dd u).deriv
  exact ⟨he,heven,hz,hd,dd,eqn⟩

variable (c : Close S x ε h) (ht : GoodTime S t)
include c ht

theorem bound : ‖deriv h t‖ ≤ 6*ε*t ∧ ‖h t‖ ≤ 6*ε*t^2 := by
  have he := c.nonneg
  rw [show 6*ε = 2*(3*ε) by ring]
  refine energy (b := drift S) (x := x) c.d₁ c.d₂ c.zero (even_deriv_zero c.even)
    ht.pos.le (by positivity) fun u hu ↦ ?_
  have ht' : GoodTime S u := ⟨ht.scale,hu.1,hu.2.trans ht.le⟩
  exact ⟨ht'.drift_nonneg,c.eqn u ht'⟩

theorem bound' : ‖(v S t)⁻¹ • deriv h t‖ ≤ 12*ε := by
  have hv := inv_pos.mpr ht.vp
  rw [norm_smul, Real.norm_of_nonneg hv.le]
  rarith [(c.bound ht).1 * hv, ht.w_le * c.nonneg]

theorem eliminate : ∃ z, HasDerivAt (fun u ↦ (v S u)⁻¹ • deriv h u) z t ∧
    Approx (27*ε) (x^2 • h t) (-(v S t • z)) := by
  let w := drift S t • deriv h t
  refine ⟨(v S t)⁻¹ • (deriv (deriv h) t - w), ?_, ?_⟩
  · convert! ((deriv_v ht.scale t).inv ht.vp.ne').smul (c.d₂ t) using 1
    simp only [Pi.inv_apply, w, drift, div_eq_mul_inv, ← inv_pow]
    module
  · rw [smul_smul, mul_inv_cancel₀ ht.vp.ne', one_smul]
    have hw : ‖w‖ ≤ 12*ε := by
      rw [show w = Real.cos (t*S⁻¹) • _ from (smul_smul ..).symm, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (c.bound' ht)
    have hb := (norm_sub_le ..).trans
      (add_le_add (c.eqn t ht) ((norm_add_le ..).trans (add_le_add hw hw)))
    rw [show 27*ε = 3*ε + (12*ε + 12*ε) by ring, Approx]
    convert! hb using 2
    unfold w
    abel

end Close

namespace Quasi
variable (q : Quasi d S x ε F)
include q

theorem inv_pos : 0 < S⁻¹ := _root_.inv_pos.mpr (zero_lt_one.trans_le q.scale)

theorem nonneg : 0 ≤ ε := q.inv_pos.le.trans q.scale_err

theorem inv_sq : (S⁻¹)^2 ≤ ε :=
  by rarith [inv_le_one_of_one_le₀ q.scale * q.inv_pos, q.scale_err]

variable [SchAPI]

theorem cas (g : Rapid G) (s : Spec.size G ≤ 1) :
    Approx ε (S⁻¹^2 • ip G (Cas d F)) (x^2 • ip G F) := by
  have h := (obs_ip g).toRapObs
  have r := rapid_Cas d q.rapid
  rw [Approx, ← h.smul _ r, ← h.smul _ q.rapid,
    ← h.sub (r.smul _) (q.rapid.smul _)]
  exact (ip_le_size g s ((r.smul _).sub (q.rapid.smul _))).trans q.small

variable [Theory]

theorem close (g : Test G) : Close S x ε (diff d S x F G) := by
  let u r := ip G (A d r F)
  have hu : ContDiff ℝ ∞ u :=
    g.weight.ip_smooth q.weight g.rapid q.rapid d
  have line (t b : ℝ) : HasDerivAt (fun t ↦ t*b) b t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const b
  refine Close.mk' (fun t ↦ S⁻¹ • deriv u (t*S⁻¹) - (deriv J (t*x)*x) • ip G F)
    (fun t ↦ S⁻¹ • S⁻¹ • deriv (deriv u) (t*S⁻¹) - (deriv (deriv J) (t*x)*x*x) • ip G F)
    q.nonneg (by simp [diff, wave, A_neg, Theory.J_neg])
    (by simp [diff, wave, A_zero, Theory.J_zero])
    ?_ ?_ ?_
  · exact fun t ↦ (((hu.differentiable (by decide)) _).hasDerivAt.scomp t (line t S⁻¹)).sub
      (((Theory.differentiable_J _).hasDerivAt.comp t (line t x)).smul_const _)
  · have hs : Differentiable ℝ (deriv u) := (hu.deriv' (n := ∞)).differentiable (by decide)
    exact fun t ↦ (((hs _).hasDerivAt.scomp t (line t S⁻¹)).const_smul S⁻¹).sub
      ((((Theory.differentiable_deriv_J _).hasDerivAt.comp t (line t x)).mul_const x).smul_const _)
  intro t ht
  let p := arc (t*S⁻¹) 0
  have mer := g.weight.ip_meridian q.weight g.rapid q.rapid d (t*S⁻¹) 0
  have rad := g.weight.radial q.weight g.rapid q.rapid d ht.arg'
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← eq_sub_iff_add_eq] at rad
  have ca := q.cas (rapid_R d p⁻¹ g.rapid) ((size_R d p⁻¹ g.rapid).le.trans g.size)
  rw [ip_R, ip_R, inv_inv] at ca
  let b := deriv (deriv J) (t*x)*x*x + drift S t*(deriv J (t*x)*x) + x^2*J (t*x)
  have hb : ‖b • ip G F‖ ≤ 2*ε := by
    rw [norm_smul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (g.le q.toTest))
    have eb : b = (drift S t - t⁻¹) * deriv J (t*x)*x := by
      apply mul_left_cancel₀ ht.pos.ne'
      unfold b
      rarith [Theory.ode_J (t*x) * x, mul_inv_cancel₀ ht.pos.ne' * (deriv J (t*x)*x)]
    rw [Real.norm_eq_abs, eb, abs_mul, abs_mul, abs_of_pos q.pos]
    apply le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (Theory.abs_deriv_J _)).trans ht.drift_err) q.pos.le)
    rarith [q.err']
  rw [show 3*ε = ε + 2*ε by ring]
  convert! (norm_sub_le ..).trans (add_le_add (show ‖_‖ ≤ ε from ca.symm) hb) using 2
  simp only [diff, wave, u, b, p]
  rw [rad, mer, GoodTime.drift_eq]
  module

theorem wave_err (g : Test G) (ht : GoodTime S t) :
    Approx (6*ε*t^2) (ip G (A d (t*S⁻¹) F)) (J (t*x) • ip G F) :=
  ((q.close g).bound ht).2

omit [SchAPI] [Theory] in
theorem cubic {z w : ℂ} (ht : GoodTime S t) (h : Approx (12*ε*t^2) z w) (hz : ‖z‖ ≤ 1) :
    Approx (15*ε) ((v S t)⁻¹^2 • z) (t⁻¹^2 • w) := by
  refine ((Approx.unit hz ht.invsq).trans (h.scale (t⁻¹^2))).enlarge ?_
  rw [mul_comm (12*ε), ← mul_assoc (t⁻¹^2), ← mul_pow, inv_mul_cancel₀ ht.pos.ne']
  rarith [q.inv_sq]

theorem single (g : Test G) (ht : GoodTime S t) :
    Approx (15*ε) ((v S t)⁻¹^2 • ip G (A d (t*S⁻¹) F)) (t⁻¹^2 • J (t*x) • ip G F) := by
  refine q.cubic ht ((q.wave_err g ht).enlarge ?_) (g.le (q.toTest.avg ..))
  rarith [q.nonneg * sq_nonneg t]

theorem double (r : Quasi (!d) S y ε F) (g : Test G) (ht : GoodTime S t) :
    Approx (15*ε) ((v S t)⁻¹^2 • ip G (A d (t*S⁻¹) (A (!d) (t*S⁻¹) F)))
      (t⁻¹^2 • J (t*y) • J (t*x) • ip G F) := by
  have h := r.wave_err (g.avg d (t*S⁻¹)) ht
  rw [ip_A _ _ g.rapid (rapid_A _ _ q.rapid), ip_A _ _ g.rapid q.rapid] at h
  exact q.cubic ht ((h.trans ((q.wave_err g ht).contract (Theory.abs_J _))).enlarge (by rarith))
    (g.le ((q.toTest.avg _ _).avg ..))

def ratio (x y : ℝ) := y^2 / x^2

omit [SchAPI] [Theory] q in
theorem ratio_nonneg (x y) : 0 ≤ ratio x y := by unfold ratio; positivity

def fixSide (d : Bool) (S x y : ℝ) (F G : FibFn) (t : ℝ) :=
  ratio x y • flux d S x F G t

theorem cross (r : Quasi (!d) S y ε F) (g : Test G) (ht : GoodTime S t) :
    ∃ z, HasDerivAt (fixSide d S x y F G) z t ∧
    Approx (ε + ratio x y * (27*ε))
      (S⁻¹^2 • ip G (A d (t*S⁻¹) (Cas (!d) F)) + v S t • z)
      (y^2 • J (t*x) • ip G F) := by
  obtain ⟨z,hz,h⟩ := (q.close g).eliminate ht
  refine ⟨_,hz.const_smul (ratio x y), ?_⟩
  have g' := g.avg d (t*S⁻¹)
  have c := r.cas g'.rapid g'.size
  rw [ip_A _ _ g.rapid (rapid_Cas _ q.rapid), ip_A _ _ g.rapid q.rapid] at c
  have h' := h.scale _ (ratio_nonneg x y)
  rw [smul_smul, ratio, div_mul_cancel₀ _ (pow_ne_zero _ q.pos.ne')] at h'
  refine (c.add h').rearr ?_
  unfold diff wave ratio
  module

end Quasi

/-! ## Pointwise comparison of both integrands -/

def coneWave (x y t : ℝ) :=
  (2*(x^2+y^2) + 8*t⁻¹^2*(J (t*x)*J (t*y)-1))/t

def scaled (D : ℝ → FibOp) (S : ℝ) (F G : FibFn) (t : ℝ) :=
  S⁻¹^3 • ip G (D (t*S⁻¹) F)

def err (D : ℝ → FibOp) (f : ℝ → ℝ) (S : ℝ) (F G : FibFn) (t : ℝ) :=
  scaled D S F G t - (weight S t * f t) • ip G F

/-- Multiplicative constant, depending only on radii. -/
def cost (x y : ℝ) := 250 + 27*(Quasi.ratio x y + Quasi.ratio y x)

theorem cost_nonneg (x y) : 0 ≤ cost x y := by unfold cost Quasi.ratio; positivity

theorem GoodTime.factor (ht : GoodTime S t) (a : ℝ) (z : ℂ) :
    v S t • S⁻¹^3 • (a / Real.sin (t*S⁻¹)^3) • z =
      a • (v S t)⁻¹^2 • z := by
  have r : a / Real.sin (t*S⁻¹)^3 = a * (Real.sin (t*S⁻¹))⁻¹^3 := by
    rw [div_eq_mul_inv, inv_pow]
  rw [smul_smul (S⁻¹^3), r, mul_left_comm (S⁻¹^3), ← mul_pow, ← mul_inv,
    ← v, smul_smul, mul_left_comm, pow_succ', ← mul_assoc (v S t),
    mul_inv_cancel₀ ht.vp.ne', one_mul, smul_smul]

theorem GoodTime.square (ht : GoodTime S t) (z : ℂ) :
    (v S t)⁻¹^2 • (Real.sin (t*S⁻¹)^2 / 4) • z = (S⁻¹^2 / 4) • z := by
  rw [smul_smul, mul_div_assoc', ← mul_pow, v, mul_inv, mul_assoc,
    inv_mul_cancel₀ ht.sine.ne', mul_one]

structure Control (S C : ℝ) (e p : ℝ → ℂ) : Prop where
  small (t : ℝ) : GoodTime S t → ‖p t‖ ≤ C
  point (t : ℝ) : GoodTime S t → ∃ z, HasDerivAt p z t ∧ ‖v S t • (e t + z)‖ ≤ C

def fixMain (S x y : ℝ) (F G : FibFn) :=
  Quasi.fixSide false S x y F G + Quasi.fixSide true S y x F G

namespace Quasi
variable [SchAPI] [Theory]
variable (q : Quasi false S x ε F) (r : Quasi true S y ε F) (g : Test G)
include q r g

theorem cone_point :
    Control S (cost x y * ε) (err coneDensity (coneWave x y) S F G) (fun _ ↦ 0) where
  small _ _ := by rw [norm_zero]; exact mul_nonneg (cost_nonneg ..) q.nonneg
  point t ht := by
    refine ⟨_,hasDerivAt_const t 0, ?_⟩
    have h₁ := ((q.cas g.rapid g.size).add (r.cas g.rapid g.size)).scale 2
    have h₂ := ((q.double r g ht).sub (Approx.unit (g.le q.toTest) ht.invsq)).scale 8
    rw [add_zero, err, smul_sub, scaled, obs_cone_density (obs_ip g.rapid).toRapObs q.rapid,
      ht.factor, smul_smul (v S t), ← mul_assoc, ht.vw, coneWave, mul_div_cancel₀ _ ht.pos.ne']
    rw [smul_add ((v S t)⁻¹^2), ht.square]
    rw [← Approx]
    refine ((h₁.add h₂).enlarge ?_).rearr ?_
    · unfold cost
      rarith [q.inv_sq, q.nonneg, ratio_nonneg x y * q.nonneg, ratio_nonneg y x * q.nonneg]
    · simp only [Bool.not_false]
      module

omit q r in
theorem side (q : Quasi d S x ε F) (r : Quasi (!d) S y ε F) (ht : GoodTime S t) :
    ∃ z, HasDerivAt (fixSide d S x y F G) z t ∧
    Approx ((121+27*ratio x y)*ε)
      ((4:ℝ) • (v S t)⁻¹^2 •
        ip G (A d (t*S⁻¹) (remainderOp (!d) (t*S⁻¹) F)) + v S t • z)
      ((J (t*x) * (y^2 - 4*(1 - J (t*y))/t^2)) • ip G F) := by
  obtain ⟨z,dz,hz⟩ := q.cross r g ht
  have h := ((q.double r g ht).sub (q.single g ht)).scale 4
  refine ⟨_,dz,((hz.add h).enlarge (by rarith)).rearr ?_⟩
  have o := (obs_ip g.rapid).toRapObs.comp (op_A d (t*S⁻¹))
  have h₁ := rapid_A (!d) (t*S⁻¹) q.rapid
  have h₂ := rapid_Cas (!d) q.rapid
  rw [remainderOp, o.add (h₁.sub q.rapid) (h₂.smul _), o.sub h₁ q.rapid, o.smul _ h₂,
    smul_add ((v S t)⁻¹^2), ht.square, div_eq_mul_inv _ (t^2), ← inv_pow]
  module

theorem main_point :
    Control S (cost x y * ε) (err mainDensity (fWave x y) S F G) (fixMain S x y F G) where
  small t ht := by
    have ex : ‖flux false S x F G t‖ ≤ 12*ε := (q.close g).bound' ht
    have ey : ‖flux true S y F G t‖ ≤ 12*ε := (r.close g).bound' ht
    rw [fixMain, Pi.add_apply, fixSide, fixSide]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ratio_nonneg ..),
      Real.norm_of_nonneg (ratio_nonneg ..), cost]
    rarith [ex * ratio_nonneg x y, ey * ratio_nonneg y x, q.nonneg,
      q.nonneg * ratio_nonneg x y, q.nonneg * ratio_nonneg y x]
  point t ht := by
    obtain ⟨z,dz,hz⟩ := q.side g r ht
    obtain ⟨w,dw,hw⟩ := r.side g q ht
    refine ⟨_,dz.add dw, ?_⟩
    rw [err, sub_add_eq_add_sub, smul_sub, smul_add, scaled,
      obs_main_density (obs_ip g.rapid).toRapObs q.rapid,
      ht.factor, smul_smul (v S t), ← mul_assoc, ht.vw, fWave, mul_div_cancel₀ _ ht.pos.ne',
      ← Approx]
    refine ((hz.add hw).enlarge (by unfold cost; rarith [q.nonneg])).rearr ?_
    simp only [Bool.not_false, Bool.not_true, smul_add, add_smul]
    abel

end Quasi

/-! ## Integrating the comparison -/

variable {a b C : ℝ}

theorem primitive_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} (hab : a ≤ b) (B : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt B (g t) t)
    (h : ∀ t ∈ uIcc a b, ‖f t‖ ≤ g t) :
    ‖∫ t in a..b, f t‖ ≤ B b - B a := by
  rw [← integral_eq_sub_of_hasDerivAt hd hg]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (.of_forall fun t ht ↦ h t (mem_uIcc_of_le ht.1.le ht.2)) hg

theorem corrected {e p : ℝ → ℂ} {g : ℝ → ℝ} (hab : a ≤ b) (B : ℝ → ℝ)
    (he : IntervalIntegrable e volume a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt B (g t) t)
    (h : ∀ t ∈ uIcc a b, ∃ z, HasDerivAt p z t ∧ ‖e t + z‖ ≤ g t) :
    ‖∫ t in a..b, e t‖ ≤ B b - B a + ‖p b - p a‖ := by
  have h' (t) (ht : t ∈ uIcc a b) :
      DifferentiableAt ℝ p t ∧ ‖e t + deriv p t‖ ≤ g t := by
    obtain ⟨z,d,b⟩ := h t ht
    exact ⟨d.differentiableAt, d.deriv.symm ▸ b⟩
  have hi : IntervalIntegrable (e + deriv p) volume a b :=
    hg.mono_fun' (he.def'.integrable.aestronglyMeasurable.add
      (measurable_deriv p).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ (h' t (uIoc_subset_uIcc ht)).2)
  have hp : IntervalIntegrable (deriv p) volume a b := by
    simpa using hi.sub he
  conv_lhs => rw [← add_sub_cancel_right e (deriv p)]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub hi hp, integral_deriv_eq_sub (fun t ht ↦ (h' t ht).1) hp]
  refine (norm_sub_le ..).trans (add_le_add_left ?_ _)
  exact primitive_bound hab B hg hd fun t ht ↦ (h' t ht).2

theorem Control.integral {e p : ℝ → ℂ} (h : Control S C e p)
    (ha : GoodTime S a)
    (he : IntervalIntegrable e volume 0 (topAngle S)) {M : ℝ}
    (crude : ∀ t ∈ Ioc 0 a, ‖e t‖ ≤ M) :
    ‖∫ t in (0:ℝ)..topAngle S, e t‖ ≤
      M*a + (2*C * (Real.log (topAngle S) - Real.log a) + 2*C) := by
  have hm := mem_uIcc_of_le ha.pos.le ha.le
  have hea := he.mono_set (uIcc_subset_uIcc left_mem_uIcc hm)
  have heb := he.mono_set (uIcc_subset_uIcc hm right_mem_uIcc)
  rw [← integral_add_adjacent_intervals hea heb]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (by rwa [uIoc_of_le ha.pos.le] : ∀ t ∈ uIoc 0 a, ‖e t‖ ≤ M)
    simpa [abs_of_pos ha.pos] using h'
  have good (t) (ht : t ∈ uIcc a (topAngle S)) : GoodTime S t := by
    rw [uIcc_of_le ha.le] at ht
    exact ⟨ha.scale, ha.pos.trans_le ht.1, ht.2⟩
  rw [mul_sub]
  have ne t ht := (good t ht).pos.ne'
  have endpt : ‖p (topAngle S) - p a‖ ≤ 2*C := by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (h.small _ (good _ right_mem_uIcc)) (h.small _ ha))
  apply le_trans _ (add_le_add le_rfl endpt)
  refine corrected ha.le (fun t ↦ 2*C * Real.log t) heb ?_
    (fun t ht ↦ (Real.hasDerivAt_log (ne t ht)).const_mul _) ?_
  · exact (continuousOn_const.mul (continuousOn_id.inv₀ ne)).intervalIntegrable
  intro t ht
  have g := good t ht
  obtain ⟨z,d,b⟩ := h.point t g
  refine ⟨z,d, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg g.vp.le] at b
  rw [← div_eq_mul_inv, le_div_iff₀ g.pos]
  have w := weight_bound S t
  have c := (norm_nonneg _).trans (h.small t g)
  rarith [b * w.1, g.vw * ‖e t + z‖, w.2 * c]

def plane (f : ℝ → ℝ) (S : ℝ) :=
  ∫ t in (0:ℝ)..topAngle S, weight S t * f t

def opVal (D : ℝ → FibOp) (S : ℝ) (F G : FibFn) :=
  S⁻¹^2 • ∫ t in (0:ℝ)..π/2, ip G (D t F)

def order := Module.finrank ℝ Pr + 1 + 8

theorem top_one (h : 1 ≤ S) : 1 ≤ topAngle S :=
  one_le_mul_of_one_le_of_one_le h Real.one_le_pi_div_two

variable {D : ℝ → FibOp} {f : ℝ → ℝ}

section
variable [SchAPI] (vD : Vanish 1 8 D)
include vD

theorem integrate_scaled (hf : Continuous f) (hS : 0 < S) (hF : Rapid F) (hG : Rapid G) :
    IntervalIntegrable (err D f S F G) volume 0 (topAngle S) ∧
    (∫ t in (0:ℝ)..topAngle S, err D f S F G t) =
      opVal D S F G - plane f S • ip G F := by
  have ii : IntervalIntegrable (fun t ↦ ip G (D t F)) volume 0 (π/2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      ((obs_ip hG).integrable (vD.integral hF))
  have i₁ : IntervalIntegrable (scaled D S F G) volume 0 (topAngle S) := by
    have h := ii.comp_mul_right (c := S⁻¹)
    rw [zero_div, div_inv_eq_mul, mul_comm] at h
    exact h.smul (S⁻¹^3)
  have i₂ : IntervalIntegrable (fun t ↦ (weight S t * f t) • ip G F) volume 0 (topAngle S) :=
    (((weight_cont S).mul hf).smul continuous_const).intervalIntegrable _ _
  refine ⟨i₁.sub i₂, ?_⟩
  simp only [err]
  rw [intervalIntegral.integral_sub i₁ i₂, intervalIntegral.integral_smul_const]
  apply congrArg (· - _)
  unfold scaled opVal
  rw [intervalIntegral.integral_smul,
    integral_comp_mul_right (fun t ↦ ip G (D t F)) (inv_ne_zero hS.ne'),
    topAngle, zero_mul, mul_comm S, mul_assoc, mul_inv_cancel₀ hS.ne', mul_one, smul_smul]
  congr 1
  field_simp

end

theorem local_bound (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ S, ∀ t ∈ Icc (0:ℝ) 1, |weight S t * f t| ≤ C := by
  obtain ⟨c,hc⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨2*|c|, by positivity, fun S t ht ↦ ?_⟩
  obtain ⟨p,b⟩ := weight_bound S t
  rw [abs_mul, abs_of_pos p]
  exact mul_le_mul b ((hc t ht).trans (le_abs_self _)) (abs_nonneg _) (by norm_num)

theorem crude [SchAPI] (vD : Vanish 1 8 D) (hf : Continuous f) :
    ∃ B, ∀ ⦃S F G M⦄, 1 ≤ S → Test F → Test G → 1 ≤ M → spn order F ≤ M →
      ∀ t ∈ Ioc (0:ℝ) 1, ‖err D f S F G t‖ ≤ B*M := by
  obtain ⟨c,p,hc⟩ := size_est
  obtain ⟨b,hb⟩ := vD.uniform (Module.finrank ℝ Pr + 1)
  obtain ⟨a,p',ha⟩ := local_bound hf
  refine ⟨c * |b| + a, ?_⟩
  intro S F G M hS hF hG hM hm t ht
  have good : GoodTime S t :=
    ⟨zero_lt_one.trans_le hS, ht.1, ht.2.trans (top_one hS)⟩
  rw [err, scaled, add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · have i := (inv_pos.mpr good.scale).le
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg i _)]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ i (inv_le_one_of_one_le₀ hS)))
    have r := (vD.op (t*S⁻¹)).rapid hF.rapid
    rw [mul_assoc]
    exact (ip_le_size hG.rapid hG.size r).trans ((hc r).trans
      (mul_le_mul_of_nonneg_left
        ((hb (Ioc_subset_Icc_self good.arg) hF.rapid).trans
          (mul_le_mul (le_abs_self _) hm (spn_nonneg ..) (abs_nonneg _))) p.le))
  · rw [norm_smul]
    exact mul_le_mul (ha S t (Ioc_subset_Icc_self ht)) ((hG.le hF).trans hM) (norm_nonneg _) p'

/-! ## Passing to the limit -/

structure Family (x y : ℝ) (s e : ℕ → ℝ) (u w : ℕ → FibFn) (α : ℂ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  scale : Tendsto s atTop atTop
  small : Tendsto e atTop (𝓝 0)
  small_log : Tendsto (fun i ↦ e i * Real.log (s i)) atTop (𝓝 0)
  states : ∀ᶠ i in atTop, Quasi false (s i) x (e i) (u i) ∧
    Quasi true (s i) y (e i) (u i) ∧ Test (w i)
  poly : ∃ n : ℕ, ∀ᶠ i in atTop, spn order (u i) ≤ s i ^ n
  inner : Tendsto (fun i ↦ ip (w i) (u i)) atTop (𝓝 α)

variable {s e : ℕ → ℝ} {u w : ℕ → FibFn} {α : ℂ}

theorem Family.compare [SchAPI] (h : Family x y s e u w α)
    (vD : Vanish 1 8 D) (hf : Continuous f)
    (hp : ∀ {S ε F G}, Quasi false S x ε F → Quasi true S y ε F → Test G →
      ∃ p, Control S (cost x y * ε) (err D f S F G) p) :
    Tendsto (fun i ↦ opVal D (s i) (u i) (w i) - plane f (s i) • ip (w i) (u i))
      atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := h.poly
  obtain ⟨B,hB⟩ := crude vD hf
  have t := ((tendsto_inv_atTop_zero.comp h.scale).const_mul B).add
    (((h.small_log.const_mul (1+((n+1:ℕ):ℝ) : ℝ)).add
      (h.small.const_mul (Real.log (π/2) + 1))).const_mul (2 * cost x y))
  simp only [mul_zero, add_zero, comp_def] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [h.states, hn] with i ⟨q,r,g⟩ hm
  have ps := zero_lt_one.trans_le q.scale
  let a := (s i ^ (n+1))⁻¹
  have ba : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ q.scale)
  obtain ⟨_,hc⟩ := hp q r g
  obtain ⟨ii,eq⟩ := integrate_scaled vD hf ps q.rapid g.rapid
  rw [← eq]
  apply le_trans (hc.integral (a := a) ⟨ps, by unfold a; positivity,
    ba.trans (top_one q.scale)⟩ ii (fun t ht ↦
      hB q.scale q.toTest g (one_le_pow₀ q.scale) hm t ⟨ht.1, ht.2.trans ba⟩))
  have ea : B * (s i)^n * a = B * (s i)⁻¹ := by
    rw [show a = _ from (congrArg Inv.inv (pow_succ (s i) n)),
      mul_inv, ← mul_assoc, mul_assoc B, mul_inv_cancel₀ (pow_ne_zero _ ps.ne'), mul_one]
  rw [ea]
  unfold topAngle a
  rw [Real.log_mul ps.ne' (by positivity), Real.log_inv, Real.log_pow]
  exact le_of_eq (by ring)

theorem weight_limit (t : ℝ) :
    Tendsto (weight · t) atTop (𝓝 1) := by
  have h := (Real.continuous_sinc.tendsto _).comp (tendsto_inv_atTop_zero.const_mul t)
  simp only [mul_zero, Real.sinc_zero] at h
  have h' := (tendsto_const_nhds (x := (1/2:ℝ))).max h
  rw [max_eq_right (by norm_num : (1/2:ℝ) ≤ 1)] at h'
  simpa only [weight, inv_one, comp_def] using h'.inv₀ one_ne_zero

theorem plane_limit (hf : Continuous f) (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (plane f) atTop (𝓝 (∫ t in Ioi 0, f t)) := by
  let g S := (Iic (topAngle S)).indicator (fun t ↦ weight S t * f t)
  have l : Tendsto (fun S ↦ ∫ t in Ioi 0, g S t) atTop (𝓝 (∫ t in Ioi 0, f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi.norm.const_mul 2) ?_
    · exact .of_forall fun S ↦
        ((weight_cont S).mul hf).aestronglyMeasurable.indicator measurableSet_Iic
    · refine .of_forall fun S ↦ .of_forall fun t ↦ ?_
      apply le_trans (norm_indicator_le_norm_self _ _)
      rw [norm_mul, Real.norm_of_nonneg (weight_bound S t).1.le]
      exact mul_le_mul_of_nonneg_right (weight_bound _ _).2 (norm_nonneg _)
    · refine .of_forall fun t ↦ ?_
      have ht : Tendsto topAngle atTop atTop :=
        tendsto_id.atTop_mul_const (by positivity)
      have h := (weight_limit t).mul_const (f t)
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [ht.eventually (eventually_ge_atTop t)] with S hs
      exact (indicator_of_mem (mem_Iic.mpr hs) (fun t ↦ weight S t * f t)).symm
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with S hs
  unfold g plane
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    integral_of_le (zero_le_one.trans (top_one hs))]

/-- A simple pole tail gives a logarithmic limit. -/
theorem plane_log_bound (hf : Continuous f) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (ht : ∀ t, 1 ≤ t → |f t - a*t⁻¹| ≤ C*(t⁻¹)^2) :
    ∃ B, ∀ S, 1 ≤ S → |plane f S - a*Real.log S| ≤ B := by
  obtain ⟨c,_,hc⟩ := local_bound hf
  refine ⟨c + (2*C + (π/2)*2*a) + |a*Real.log (π/2)|, ?_⟩
  intro S hS
  have ps := zero_lt_one.trans_le hS
  have R := top_one hS
  have good (t) (h : t ∈ uIcc 1 (topAngle S)) : GoodTime S t := by
    rw [uIcc_of_le R] at h
    exact ⟨ps, zero_lt_one.trans_le h.1, h.2⟩
  have ne t h := (good t h).pos.ne'
  let g t := weight S t * f t
  have ig (a b) : IntervalIntegrable g volume a b :=
    ((weight_cont S).mul hf).intervalIntegrable _ _
  have ci : ContinuousOn (·⁻¹) (uIcc 1 (topAngle S)) :=
    continuousOn_id.inv₀ ne
  have b₀ : ‖∫ t in (0:ℝ)..1, g t‖ ≤ c := by
    have bb (t) (h : t ∈ uIoc 0 1) : ‖g t‖ ≤ c := by
      rw [uIoc_of_le zero_le_one] at h
      exact hc _ _ (Ioc_subset_Icc_self h)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const bb
  have b₁ : ‖∫ t in 1..topAngle S, g t - a*t⁻¹‖ ≤ 2*C + (π/2)*2*a := by
    refine (primitive_bound R (fun t ↦ -2*C*t⁻¹ + t*(2*S⁻¹*a))
      (g := fun t ↦ 2*C*(t⁻¹)^2 + 2*S⁻¹*a) ?_ ?_ ?_).trans ?_
    · exact ((continuousOn_const.mul (ci.pow 2)).add continuousOn_const).intervalIntegrable
    · intro t h
      convert! (((hasDerivAt_id' t).inv (ne t h)).const_mul (-2*C)).add
        ((hasDerivAt_id' t).mul_const (2*S⁻¹*a)) using 1
      rw [div_eq_mul_inv, ← inv_pow]
      ring
    · intro t h
      have d := good t h
      rw [uIcc_of_le R] at h
      rw [show g t - a*t⁻¹ = weight S t*(f t - a*t⁻¹)+(weight S t - 1)*(a*t⁻¹) by unfold g; ring]
      refine (norm_add_le ..).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (weight_bound S t).1.le, mul_assoc (2:ℝ)]
        exact mul_le_mul (weight_bound _ _).2 (ht _ h.1) (norm_nonneg _) (by norm_num)
      · have n := mul_nonneg ha (inv_pos.mpr d.pos).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n]
        rarith [d.w_small * n, mul_inv_cancel₀ d.pos.ne' * (S⁻¹*a)]
    · have n := inv_pos.mpr (zero_lt_one.trans_le R)
      unfold topAngle at n ⊢
      rw [inv_one]
      rarith [hC * n, inv_pos.mpr ps * ha, mul_inv_cancel₀ ps.ne' * (π*a)]
  rw [intervalIntegral.integral_sub (g := fun t ↦ a*t⁻¹) (ig _ _)
      (continuousOn_const.mul ci).intervalIntegrable,
    intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt (fun t h ↦ Real.hasDerivAt_log (ne t h)) ci.intervalIntegrable,
    Real.log_one, sub_zero, show Real.log (topAngle S) = _ from Real.log_mul ps.ne'
      (by positivity : π/2 ≠ 0)] at b₁
  change |(∫ t in (0:ℝ)..topAngle S, g t) - _| ≤ _
  rw [← integral_add_adjacent_intervals (ig 0 1) (ig ..)]
  obtain ⟨l,r⟩ := abs_le.mp b₀
  obtain ⟨l',r'⟩ := abs_le.mp b₁
  exact abs_le.mpr ⟨by rarith [l,l', neg_le_abs (a*Real.log (π/2))],
    by rarith [r,r', le_abs_self (a*Real.log (π/2))]⟩

variable [Theory]

theorem cone_cont (x y) : Continuous (coneWave x y) := by
  have e (t) : coneWave x y t =
      8*hWave x t + 8*J (t*x)*hWave y t - 2*y^2*lWave x t := by
    rcases eq_or_ne t 0 with rfl|h
    · simp [coneWave, hWave, lWave]
    unfold coneWave hWave lWave
    generalize J (t*x) = j, J (t*y) = k
    field_simp
    ring
  have ch (x) : Continuous (hWave x) :=
    by simpa only [Function.comp_def, Function.uncurry, id_eq] using
      Theory.continuous_hWave.comp ((continuous_const (y := x)).prodMk continuous_id)
  have cl : Continuous (lWave x) :=
    by simpa only [Function.comp_def, Function.uncurry, id_eq] using
      Theory.continuous_lWave.comp ((continuous_const (y := x)).prodMk continuous_id)
  have cj : Continuous (fun t ↦ J (t*x)) :=
    Theory.differentiable_J.continuous.comp (continuous_id.mul continuous_const)
  rw [funext e]
  exact ((continuous_const.mul (ch x)).add ((continuous_const.mul cj).mul (ch y))).sub
    (continuous_const.mul cl)

theorem cone_limit (x y) :
    Tendsto (fun S ↦ (Real.log S)⁻¹ * plane (coneWave x y) S)
      atTop (𝓝 (2*(x^2+y^2))) := by
  have tail (t) (ht : 1 ≤ t) :
      |coneWave x y t - 2*(x^2+y^2)*t⁻¹| ≤ 16*(t⁻¹)^2 := by
    have j : |J (t*x)*J (t*y)-1| ≤ 2 := by
      apply le_trans (abs_sub _ _)
      rw [abs_mul, abs_one]
      rarith [Theory.abs_J (t*x) * abs_nonneg (J (t*y)), Theory.abs_J (t*y)]
    have i := inv_pos.mpr (zero_lt_one.trans_le ht)
    rw [coneWave, div_eq_mul_inv, add_mul, add_sub_cancel_left, abs_mul, abs_of_pos i,
      abs_mul, abs_of_nonneg (show 0 ≤ 8*t⁻¹^2 by positivity)]
    rarith [j * pow_pos i 3, inv_le_one_of_one_le₀ ht * sq_nonneg t⁻¹]
  obtain ⟨B,hB⟩ := plane_log_bound (cone_cont x y) (by norm_num) (by positivity) tail
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := B)).div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with S hS
  have p := Real.log_pos hS
  rw [le_div_iff₀ p, Real.norm_eq_abs]
  convert! hB S hS.le using 1
  conv_lhs => rhs; rw [← abs_of_pos p]
  rw [← abs_mul, sub_mul, mul_right_comm, inv_mul_cancel₀ p.ne', one_mul]

/-! ## Conclusions -/

variable [SchAPI]

theorem Family.main (h : Family x y s e u w α) :
    Tendsto (fun i ↦ (s i)⁻¹^2 • ip (w i) (Main (u i)))
      atTop (𝓝 (Pack.Bessel.f x y • α)) := by
  have c := Theory.continuous_fWave x y
  have lim := plane_limit c (Theory.integrable_fWave h.xpos h.ypos)
  have cp := h.compare Vanish.main c (fun q r g ↦ ⟨_, q.main_point r g⟩)
  have l := cp.add ((lim.comp h.scale).smul h.inner)
  rw [zero_add, ← Theory.f_eq h.xpos h.ypos] at l
  refine l.congr' ?_
  filter_upwards [h.states] with i hi
  rw [obs_main (obs_ip hi.2.2.rapid).toRapObs hi.1.rapid]
  exact sub_add_cancel ..

theorem Family.cone (h : Family x y s e u w α) :
    Tendsto (fun i ↦ (Real.log (s i))⁻¹ • (s i)⁻¹^2 • ip (w i) (Cone (u i)))
      atTop (𝓝 ((2*(x^2+y^2)) • α)) := by
  have cp := h.compare Vanish.cone (cone_cont x y) (fun q r g ↦ ⟨_, q.cone_point r g⟩)
  have l₁ := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h.scale)).smul cp
  have l := l₁.add (((cone_limit x y).comp h.scale).smul h.inner)
  rw [zero_smul, zero_add] at l
  refine l.congr' ?_
  filter_upwards [h.states] with i hi
  simp only [comp_apply, ← smul_smul]
  rw [← smul_add, sub_add_cancel, obs_cone (obs_ip hi.2.2.rapid).toRapObs hi.1.rapid]
  rfl

end Asym

open Matrix

namespace Cal

/-! ## Casimir and the packets

The Casimir is equivariant under both tori, since recovered from `A`.
Acting on an unprojected packet it has the expected principal symbol,
with residual a vector of zero-amplitude packets. After projection,
each coordinate still comes from its residual via a charge projection
(possibly with other charges, due to fiber weight). Thus all coordinates
of the residual are small in L².
-/

open Packet

def slot (i : Fi) : Charges :=
  let k : ℤ := 4-i.2.val
  (k, if i.1 then -k else k)

theorem coord_turn (i F d t) :
    coord i (R d (turn t) F) = twist (slot i) (legAngles d t) (coord i F) := by
  have e : block d (turn t) i.1 =
      diagonal (fun n ↦ character (slot (i.1,n)) (legAngles d t)) := by
    rw [block, S3.spin, qmat_turn, sym_diagonal]
    split
    · next h =>
        rw [← diagonal_one]
        refine congrArg diagonal (funext fun n ↦ ?_)
        rw [character,h,← cis_zero]
        congr 1
        cases d <;> simp [legAngles, slot]
        ring
    · next h =>
        refine congrArg diagonal (funext fun n ↦ ?_)
        rw [arr2_0,arr2_1, ← cis_nat_mul, ← cis_nat_mul, ← cis_add, character]
        congr 1
        rw [Nat.cast_sub (by have := n.isLt; omega), show i.1 = (!d) by grind]
        cases d <;> simp [legAngles, slot] <;> ring
  funext C
  rw [coord, R, rot_turn, rep, mulVec, dotProduct, blocks_sum, e]
  simp [diagonal_apply, twist, coord]

variable {F : FibFn} {f : PairFn}

section
variable [SchAPI]

theorem turn_Cas (hF : Rapid F) (d d' t) :
    R d' (turn t) (Cas d F) = Cas d (R d' (turn t) F) := by
  funext C
  have h := cas_eq ((rapObs_eval C).comp (op_R d' (turn t))) d hF
  simp only [R_turn_A _ _ _ _ hF] at h
  exact h.trans (cas_eq (rapObs_eval C) d (rapid_R d' _ hF)).symm

open Asym (residual)

theorem turn_residual (hF : Rapid F) (d S x k t) :
    residual d S x (R k (turn t) F) = R k (turn t) (residual d S x F) := by
  have h := op_R k (turn t)
  have r := rapid_Cas d hF
  rw [Asym.residual, Asym.residual, h.sub (r.smul _) (hF.smul _), h.smul _ r, h.smul _ hF,
    turn_Cas hF]

theorem residual_project (hf : Rapid f) (i d S x) :
    coord i (residual d S x (spike noFlips (projectCh f))) =
      projectAs (slot i) (coord i (residual d S x (spike noFlips f))) := by
  funext C
  have ho : RapOp (residual d S x) :=
    ((tame_Cas d).toRapOp.op_smul _).op_sub (rapOp_id.op_smul _)
  have hi := ((((rapObs_eval C).comp (tame_coord i).toRapOp).comp ho).comp
    (tame_spike noFlips).toRapOp).integral (rapInt_twist weights hf)
  refine hi.trans (integral_congr_ae (.of_forall fun t ↦ ?_))
  obtain ⟨a,b,rfl⟩ := exists_slotAngles noFlips t
  have r := rapid_spike hf noFlips
  dsimp only
  rw [twist_add, twist_add, ← R_turn_spike, ← R_turn_spike,
    turn_residual (rapid_R _ _ r), turn_residual r, coord_turn, coord_turn]
  rfl

end

def radius (C : Pr) (ξ : V 4) (d : Bool) :=
  if d then ry C ξ else rx C ξ

def measureGen (C : Pr) (ξ : V 4) (d : Bool) (r : ℝ) :=
  pairing ξ (field d r C).1

theorem radius_sq (C ξ d) :
    radius C ξ d ^ 2 = measureGen C ξ d 0 ^ 2 + measureGen C ξ d (π/2) ^ 2 := by
  let w := star (asSpin ξ) ⬝ᵥ asSpin (mirror d C.2)
  have g r : measureGen C ξ d r = (-conj (1/2*cis r) * w).re := by
    rw [measureGen, pairing_pi, ← re_dot_asSpin, field, rotRaw]
    change (star (asSpin ξ) ⬝ᵥ asSpin (mix _ _).1).re = _
    rw [mix_fst, tip, qmat_quat, mat2_00, mat2_10, zero_smul, zero_add,
      dotProduct_smul, smul_eq_mul]
    rfl
  have e : radius C ξ d = ‖w‖/2 := by
    cases d
    · rfl
    · unfold w
      rw [show mirror true C.2 = Spin.flip C.2 by rfl, asSpin_flip,
        Matrix.star_dotProduct, star_star, norm_star, dotProduct_comm]
      rfl
  rw [e, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    g, g, cis_zero, cis_pi_div_two]
  simp
  ring

variable {C : Pr} {ξ : V 4} {p : ℕ} {L : ℕ → ℝ} {fseq : ℕ → PairFn}

section
theorem coord_gen (hF : Rapid F) (d r i D) :
    coord i (gen d r F) D =
      (∑ k, spinField d r i k * coord k F D) +
      fderiv ℝ (coord i F) D (field d r D) := by
  let P : Fib →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have h := (P.hasFDerivAt.comp D (hF.differentiable D).hasFDerivAt).fderiv
  rw [coord, gen_eq d r hF, show coord i F = P ∘ F from rfl, h]
  rfl

variable [SchAPI] [PacketAPI]
variable {u : ℕ → FibFn} {a : Fib}

theorem raw_gen (hp : 2 ≤ p)
    (h : ∀ i, Raw p C ξ L (fun m ↦ coord i (u m)) (a i)) (d r i) :
    Raw p C ξ L (fun m ↦ coord i ((probeScale p m)⁻¹ • gen d r (u m)))
      (Complex.I * measureGen C ξ d r * a i) := by
  have h₁ := (Raw.sum (s := Finset.univ) (fun k _ ↦ (h k).smul (spinField d r i k))).down
  have h₂ := (h i).diff hp (lin_field d r).temp
  rw [measureGen, ← zero_add (_ * a i)]
  refine (h₁.add h₂).congr ?_
  filter_upwards [eventually_all.mpr (fun i ↦ (h i).rapid)] with m hm
  have ru : Rapid (u m) := rapid_pi_iff.mpr hm
  funext D
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [← smul_add, ← coord_gen ru]
  rfl

theorem raw_second (hp : 2 ≤ p)
    (h : ∀ i, Raw p C ξ L (fun m ↦ coord i (u m)) (a i)) (d r i) :
    Raw p C ξ L (fun m ↦ coord i ((probeScale p m)⁻¹^2 • genSq d r (u m)))
      (-((measureGen C ξ d r : ℂ)^2 * a i)) := by
  rw [show ∀ z : ℂ, -(z^2 * a i) = Complex.I*z*(Complex.I*z*a i) from fun z ↦ by
    linear_combination -z^2 * a i * Complex.I_sq]
  refine (raw_gen hp (a := fun i ↦ _ * a i) (raw_gen hp h d r) d r i).congr ?_
  filter_upwards [eventually_all.mpr (fun i ↦ (h i).rapid)] with m hm
  rw [(tame_gen d r).smul _ (rapid_gen d r (show Rapid (u m) from rapid_pi_iff.mpr hm)),
    smul_smul, sq]
  rfl

theorem raw_residual (hp : 2 ≤ p)
    (h : ∀ i, Raw p C ξ L (fun m ↦ coord i (u m)) (a i)) (d i) :
    Raw p C ξ L (fun m ↦ coord i (Asym.residual d (probeScale p m) (radius C ξ d) (u m))) 0 := by
  have hb := ((raw_second hp h d 0 i).add (raw_second hp h d (π/2) i)).neg.sub
    ((h i).smul ↑(radius C ξ d ^ 2))
  simp only [Complex.coe_smul] at hb
  convert! hb using 1
  · funext m
    rw [Asym.residual, Cas, smul_neg, smul_add]
    rfl
  · rw [radius_sq]
    push_cast
    ring

theorem residual_size (h : Raw p C ξ L fseq 1) (hs : Scale p C ξ L) (d) :
    ∃ A, ∀ᶠ m : ℕ in atTop, (m:ℝ) *
      size (Asym.residual d (probeScale p m) (radius C ξ d)
        (spike noFlips (projectCh (fseq m)))) ≤ A := by
  let a : Fib := Pi.single (corner noFlips) 1
  have hs' (i) : Raw p C ξ L (fun m ↦ coord i (spike noFlips (fseq m))) (a i) := by
    rw [← mul_one (a i)]
    refine (h.smul (a i)).congr (.of_forall fun m ↦ ?_)
    funext D
    change a i * fseq m D = (Pi.single (corner noFlips) (fseq m D) : Fib) i
    simp [a, Pi.single_apply]
  choose b hb using fun i ↦ (raw_residual hs.hp hs' d i).projected_zero hs (slot i)
  refine ⟨∑ i, b i, ?_⟩
  filter_upwards [eventually_all.mpr hb,h.rapid] with m hm r
  refine (mul_le_mul_of_nonneg_left (size_le _) (Nat.cast_nonneg m)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [residual_project r]
  exact hm i

end

/-! ## Calibration of compressed operators -/

def beam (C : Pr) (ξ : V 4) (p m : ℕ) := dilate m (probe C ξ p m)
def input (C : Pr) (ξ : V 4) (p m : ℕ) := spike noFlips (beam C ξ p m)
def output (C : Pr) (ξ : V 4) (p : ℕ) (s : Signs) (m : ℕ) :=
  liftPair (beam (flips s C) (mirror s.1 ξ) p m)
def alpha (s : Signs) : ℂ := if s = noFlips then 1/4 else 0

theorem scalar_end (s) (r : ℝ) :
    4 * (r • alpha s) = if s = noFlips then (r:ℂ) else 0 := by
  rw [alpha, Complex.real_smul]
  split <;> ring

theorem error_log (k : ℝ) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ k/(m:ℝ) * Real.log (probeScale p m)) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using (h.const_mul (k*((p+1:ℕ):ℝ))).congr' (f₂ :=
    fun m : ℕ ↦ k/(m:ℝ) * Real.log (probeScale p m)) (.of_forall fun m ↦ by
      simp only [Function.comp_apply, id_eq, probeScale, Real.log_pow]; ring)

theorem scale_lb (p : ℕ) {m : ℕ} (h : 1 ≤ m) : (m:ℝ) ≤ probeScale p m := by
  rw [probeScale, pow_succ]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast h))

variable [SchAPI] [OscAPI]

theorem rapid_beam (C ξ p m) : Rapid (beam C ξ p m) :=
  rapid_dilate _ (rapid_probe ..)

theorem beam_norm (h : Spot p C ξ) : ∀ᶠ m in atTop, norm2 (beam C ξ p m) = 1 := by
  filter_upwards [eventually_gt_atTop 0,h.probe_norm] with m hm n
  rw [beam, norm2_dilate (by positivity), n]

theorem input_test (h : Spot p C ξ) : ∀ᶠ m in atTop, Asym.Test (input C ξ p m) :=
  (beam_norm h).mono fun m hm ↦
    ⟨rapid_spike (rapid_beam ..) _, weight_spike (fun t ↦ by
      rw [beam, twist_dilate, charged_probe _ _ _ _ t]) _,
      ((size_spike (rapid_beam ..) _).trans hm).le⟩

theorem output_test (h : Spot p C ξ) (s) :
    ∀ᶠ m in atTop, Asym.Test (output C ξ p s m) :=
  (beam_norm (h.flip s)).mono fun _ hm ↦
    ⟨rapid_lift (rapid_beam ..), (invariant_lift (rapid_beam ..)).weight,
      (size_lift (rapid_beam ..)).trans hm.le⟩

theorem inner_limit (h : Spot p C ξ) (s) :
    Tendsto (fun m ↦ ip (output C ξ p s m) (input C ξ p m)) atTop (𝓝 (alpha s)) := by
  rw [show alpha s = (if s = noFlips then 2⁻¹ else 0)/2 by rw [alpha]; split <;> norm_num]
  refine ((h.probe_ip s).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hg := rapid_beam (flips s C) (mirror s.1 ξ) p m
  have hf := rapid_beam C ξ p m
  have E := (fixed_ip (rapid_lift hg) (invariant_lift hg)).lift_spike hf
  rw [ip_lift hg hf, Complex.real_smul, Complex.ofReal_ofNat] at E
  rw [input, output, div_eq_iff (by norm_num), mul_comm, ← E,
    beam, beam, project_dilate, ip2_dilate (by positivity)]

theorem eval (C ξ p s) {m : ℕ} (hm : 0 < m) {T} (h : Admissible T) :
    2 * probeEval (quartic (compress T)) C ξ s p m =
      4 * ip (output C ξ p s m) (T (input C ξ p m)) := by
  change 2 * form (compress T) (probe C ξ p m)
    (probe (flips s C) (mirror s.1 ξ) p m) = _
  rw [← h.pair.form_dilate (by positivity : (m:ℝ) ≠ 0) (rapid_probe ..)]
  change 2 * form (compress T) (beam C ξ p m) (beam (flips s C) (mirror s.1 ξ) p m) = _
  rw [h.form_spike (rapid_beam ..) (rapid_beam ..), Complex.real_smul,
    Complex.ofReal_ofNat, input, output]
  ring

variable [PacketAPI]

omit [OscAPI] in
theorem poly (h : Spot p C ξ) (k : ℕ) :
    ∃ n : ℕ, ∀ᶠ m in atTop, spn k (input C ξ p m) ≤ probeScale p m ^ n := by
  obtain ⟨L,u,hs,hu,proj⟩ := h.probe_raw
  obtain ⟨b,bp,hb⟩ := ((tame_spike noFlips).comp tame_projectCh).tame k
  obtain ⟨a,n,hn⟩ := Packet.Proof.cost hu hs k
  refine ⟨n+1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, proj, hu.rapid, hn,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b*a))] with m hm eq r s ab
  rw [input, beam, ← eq]
  calc
    _ ≤ b * (a * (m:ℝ)^n) := (hb r).trans (mul_le_mul_of_nonneg_left s bp.le)
    _ ≤ (m:ℝ)^(n+1) := by
      rw [pow_succ', ← mul_assoc]
      gcongr
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (scale_lb _ hm) _

theorem quasi (h : Spot p C ξ) (d) (pos : 0 < radius C ξ d) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ m : ℕ in atTop,
      Asym.Quasi d (probeScale p m) (radius C ξ d) (A/m) (input C ξ p m) := by
  obtain ⟨L,u,hs,hu,proj⟩ := h.probe_raw
  obtain ⟨B,hB⟩ := residual_size hu hs d
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (radius C ξ d),
    eventually_ge_atTop B] with A a1 ar ab
  filter_upwards [input_test h, eventually_ge_atTop 1, proj, hB] with m t hm eq b
  have m1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp := zero_lt_one.trans_le m1
  have ms := scale_lb p hm
  have mi := inv_anti₀ mp ms
  refine ⟨t, m1.trans ms, pos, mi.trans ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) a1
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left mi pos.le |>.trans
      (mul_le_mul_of_nonneg_right ar (by positivity))
  · rw [input, beam, ← eq, le_div_iff₀ mp, mul_comm]
    exact b.trans ab

theorem family (hp : 2 ≤ p) (h : ProbeOK C ξ) (s) :
    ∃ e, Asym.Family (rx C ξ) (ry C ξ) (probeScale p) e
      (input C ξ p) (output C ξ p s) (alpha s) := by
  have t := spot hp h
  obtain ⟨A,h₁,h₂⟩ := ((quasi t false h.xpos).and (quasi t true h.ypos)).exists
  exact ⟨_, h.xpos, h.ypos, probeScale_tendsto _, tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop, error_log A p, h₁.and (h₂.and (output_test t s)),
    poly t _, inner_limit t s⟩

variable [Pack.Bessel.Theory]

theorem main : IsCalibratedAll (quartic mainOp) 1 := by
  intro C ξ h s p hp
  obtain ⟨e,f⟩ := family hp h s
  rw [ProbeLimit, one_mul, ← scalar_end]
  refine (f.main.const_mul (4:ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [mainOp, eval _ _ _ _ hm admissible_main, Complex.real_smul]
  push_cast
  rw [inv_pow]
  ring

theorem cone : HasLogGrowth (quartic coneOp) := by
  intro C ξ h s p hp
  obtain ⟨e,f⟩ := family hp h s
  rw [← scalar_end]
  refine (f.cone.const_mul (4:ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [coneOp, eval _ _ _ _ hm admissible_cone, smul_smul, Complex.real_smul]
  push_cast
  rw [inv_pow]
  ring

end Cal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec
