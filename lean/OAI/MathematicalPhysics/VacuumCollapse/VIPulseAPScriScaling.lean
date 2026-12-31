module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriStability
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Short
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Scalings for short pulses

We check weight covariance under a time stretch, including a zero
stretch factor. And we check that in the rescaled variables, for
weak amplitude the mass is given by a fixed energy integral up to
an overall factor, while the third Weyl charge has higher-order
change.
 -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace BlackHoleFormation.Pulse.AP.Scri
open scoped Reg

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open scoped Topology

/-! ### Charges -/

ap_rules bill_stretch [ℝ, Bill] : Bill.stretch where k z := by
  unfold Bill.stretch
  ap_reg

ap_rules sky_stretch [ℝ, ℝ, Sky] : Sky.stretch where k z := by
  unfold Sky.stretch
  ap_reg

lemma Bill.stretch_mass (r : ℝ) (b : Bill) : (b.stretch r).mass = r^2 * b.mass := rfl
lemma Bill.stretch_third (r : ℝ) (b : Bill) : (b.stretch r).third = r * b.third := rfl
lemma Bill.stretch_fourth (r : ℝ) (b : Bill) : (b.stretch r).fourth = b.fourth := rfl

lemma Bill.stretch_one (b : Bill) : b.stretch 1 = b := by
  rw [Bill.stretch, one_pow, one_mul, Complex.ofReal_one, one_mul]

lemma Bill.stretch_mul (r r' : ℝ) (b : Bill) :
    b.stretch (r*r') = (b.stretch r').stretch r := by
  simp only [Bill.stretch, mul_pow, Complex.ofReal_mul, mul_assoc, Bill.mass, Bill.third, Bill.fourth]

open Scri.Extensions

lemma Cash.stretch {b} (h : Cash b) (r) : Cash (fun u => (b u).stretch r) where
  cd hu := contDiffAt_const.bill_stretch (h.cd hu)
  mass := h.mass.comp (r^2 * ·)
  third := h.third.const_mul _
  fourth := h.fourth

/-! ### Time stretch -/

namespace Trace

structure Warp where
  r : ℝ
  offset : ℝ

namespace Warp
variable (w : Warp)

def time (v : ℝ) : ℝ := w.offset + w.r^2 * v

def atSky (p : Sky) : Sky := p.stretch w.r w.offset

def pull {F : Type*} (f : Sky → F) : Sky → F := fun p => f (w.atSky p)

def bend (L : Tilt) : Tilt := fun v => L (w.time v)

def bill (c : Sky → Bill) (p : Sky) : Bill := (c (w.atSky p)).stretch w.r

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma dv (f : Sky → F) (p : Sky) : dvS (w.pull f) p = w.r^2 • dvS f (w.atSky p) := by
  let g (v : ℝ) := f (v,p.2)
  change deriv (fun v => g (w.offset + w.r^2 * v)) p.1 = _
  rw [deriv_comp_mul_left (w.r^2) (fun t => g (w.offset + t)), deriv_comp_const_add]
  rfl

lemma hauling (k a : ℝ) (b : Q → F) (f : Sky → F) (p : Sky) :
    haul a (fun u => k • b u) ((k * w.r^2) • w.pull f) p =
      k • haul (w.time a) b f (w.atSky p) := by
  simp only [haul, pull, atSky, Sky.stretch, time, Pi.smul_apply, intervalIntegral.integral_smul]
  rw [mul_smul, smul_add, intervalIntegral.smul_integral_comp_add_mul (fun t => f (t,p.2))]

end

lemma dz_pull (f : Beam) : dz (w.pull f) = w.pull (dz f) := rfl

lemma dzBar_pull (f : Beam) : dzBar (w.pull f) = w.pull (dzBar f) := rfl

variable (e : ℝ) (L : Tilt) (S : Beam)

lemma tilt_bend (p : Sky) : tilt (w.bend L) p = tilt L (w.atSky p) := rfl

lemma dot_pull : dot (w.bend L) (w.pull S) = w.r^2 • w.pull (dot L S) := by
  funext p
  rw [Pi.smul_apply, dot, dv, tilt_bend, smul_div_assoc]
  rfl

lemma dot2_pull (p : Sky) :
    dot (w.bend L) (dot (w.bend L) (w.pull S)) p = w.r^4 • dot L (dot L S) (w.atSky p) := by
  rw [dot_pull, dot_smul, dot_pull, Pi.smul_apply, smul_smul, ← pow_add]
  rfl

lemma flux_pull : flux (w.bend L) (w.pull S) = (w.r^2 * w.r^2) • w.pull (flux L S) := by
  funext p
  simp only [flux, tilt_bend, dot_pull, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.normSq_ofReal, smul_eq_mul]
  rw [mul_left_comm]
  rfl

lemma kick_bend (p : Sky) :
    kick (w.r*e) (w.bend L) p = w.r * kick e L (w.atSky p) := by
  rw [kick, Complex.ofReal_mul, mul_assoc, mul_div_assoc]
  rfl

lemma weyl0_pull (p : Sky) :
    weyl0 (w.bend L) (w.pull S) p = (w.r:ℂ)^4 * weyl0 L S (w.atSky p) := by
  rw [weyl0, dot2_pull, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
  rfl

lemma weyl1_pull :
    weyl1 (w.r*e) (w.bend L) (w.pull S) = w.r^3 • w.pull (weyl1 e L S) := by
  funext p
  rw [weyl1, dot_pull, dz_smul, dz_pull, Pi.smul_apply]
  simp only [pull, weyl1, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul]
  ring

lemma weyl2_pull (p : Sky) (m : ℝ) :
    weyl2 (w.r*e) (w.bend L) (w.pull S) p (w.r^2 * m) =
      (w.r:ℂ)^2 * weyl2 e L S (w.atSky p) m := by
  rw [weyl2, weyl2, dz_pull, dz_pull, dot_pull, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  simp only [pull, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

lemma two_pull (c : Sky → Bill) :
    two (w.r*e) (w.bend L) (w.pull S) (w.bill c) = w.r^2 • w.pull (two e L S c) := by
  funext p
  rw [two, bill, Bill.stretch_mass, weyl2_pull, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_pow]
  rfl

lemma source_pull (j : ℕ) (k : ℝ) (a b : Beam) :
    source (w.r*e) (w.bend L) (w.pull S) j ((w.r*k) • w.pull a) (k • w.pull b) =
      (w.r*k) • w.pull (source e L S j a b) := by
  funext p
  rw [source, tilt_bend, kick_bend, dzBar_smul, dzBar_pull]
  simp only [Pi.smul_apply, pull, source, Complex.real_smul, Complex.ofReal_mul]
  ring

lemma fee3_pull (c : Sky → Bill) :
    fee3 (w.r*e) (w.bend L) (w.pull S) (w.bill c) = (w.r*w.r^2) • w.pull (fee3 e L S c) := by
  rw [fee3, weyl1_pull, two_pull, pow_succ' w.r 2, source_pull]
  rfl

lemma fee4_pull (c : Sky → Bill) :
    fee4 (w.r*e) (w.bend L) (w.pull S) (w.bill c) = w.r^2 • w.pull (fee4 e L S c) := by
  have h : (fun q => (w.bill c q).third) = w.r • w.pull (fun q => (c q).third) := rfl
  rw [fee4, two_pull, h, pow_two, source_pull]
  rfl

lemma funded_pull {a : ℝ} {b : Q → Bill} {c : Sky → Bill} {p : Sky}
    (h : Funded e L S (w.time a) b c (w.atSky p)) :
    Funded (w.r*e) (w.bend L) (w.pull S) a (fun u => (b u).stretch w.r) (w.bill c) p := by
  constructor
  · rw [bill, Bill.stretch_mass, h.mass, flux_pull]
    exact (w.hauling _ a (fun u => (b u).mass) _ p).symm
  · rw [bill, Bill.stretch_third, h.third, fee3_pull]
    exact (w.hauling _ a (fun u => (b u).third) _ p).symm
  · rw [bill, Bill.stretch_fourth, h.fourth, fee4_pull]
    have h4 := w.hauling 1 a (fun u => (b u).fourth) (fee4 e L S c) p
    simp only [one_mul, one_smul] at h4
    exact h4.symm

lemma pay_pull (a : ℝ) (b : Q → Bill) (p : Sky) :
    pay (w.r*e) (w.bend L) (w.pull S) a (fun u => (b u).stretch w.r) p =
      w.bill (pay e L S (w.time a) b) p :=
  (eq_pay_of_funded isOpen_univ (mem_univ _) fun _ _ _ =>
    w.funded_pull e L S (funded_pay ..)).symm

private lemma b_weight (r : ℂ) (i : Fin 4) :
    (-basis 1) i = r ^ (Stretch.wt i - 1) * (-basis 1) i := by
  fin_cases i <;> simp [Stretch.wt, basis]

private lemma c_weight (r x y : ℂ) (i : Fin 4) :
    quad 0 (r^2 * x) (r^2 * y) 0 i = r ^ (Stretch.wt i + 1) * quad 0 x y 0 i := by
  fin_cases i <;> simp [Stretch.wt]

private lemma t_weight (r x y : ℂ) (i : Fin 4) :
    quad (r * x) 0 y 0 i = r ^ (Stretch.wt i - 1) * quad x 0 y 0 i := by
  fin_cases i <;> simp [Stretch.wt]

private lemma q_weight (r x y z : ℂ) (i : Fin 4) :
    quad (r^2 * x) (r * y) (r * z) 0 i = r ^ Stretch.wt i * quad x y z 0 i := by
  fin_cases i <;> simp [Stretch.wt]

private lemma ext_state {s s' : State}
    (a : ∀ i, s.a i = s'.a i) (b : ∀ i, s.b i = s'.b i)
    (c : ∀ i, s.c i = s'.c i) (t : ∀ i, s.t i = s'.t i)
    (q : ∀ i, s.q i = s'.q i) (ψ : ∀ j, j < 5 → s.ψ j = s'.ψ j) :
    s = s' :=
  State.ext_ψ
    (Conn.ext (funext a) (funext b) (funext c) (funext t) (funext q)) ψ

lemma emit_pull (p : Sky) (b : Bill) :
    emit (w.r*e) (w.bend L) (w.pull S) p (b.stretch w.r) =
      (emit e L S (w.atSky p) b).stretch w.r := by
  apply ext_state
  · intro i
    rw [State.stretch_a, emit_a, emit_a, Pi.zero_apply, mul_zero]
  · intro i
    rw [State.stretch_b, emit_b, emit_b]
    exact b_weight w.r i
  · intro i
    rw [State.stretch_c, emit_c, emit_c, dot_pull, Pi.smul_apply, Complex.real_smul,
      map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow,
      mul_div_assoc, pull]
    exact c_weight w.r _ _ i
  · intro i
    rw [State.stretch_t, emit_t, emit_t, Complex.ofReal_mul, mul_assoc]
    exact t_weight w.r _ _ i
  · intro i
    rw [State.stretch_q, emit_q, emit_q, tilt_bend, dz_pull, Complex.ofReal_mul, mul_pow]
    simp only [mul_assoc]
    exact q_weight w.r _ _ _ i
  · intro j hj
    rw [State.stretch_ψ]
    interval_cases j
    · rw [emit_ψ0, emit_ψ0, weyl0_pull]
    · rw [emit_ψ1, emit_ψ1, weyl1_pull, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]; rfl
    · rw [emit_ψ2, emit_ψ2, Bill.stretch_mass, weyl2_pull]
    · rw [show 4-3=1 from rfl, pow_one]; rfl
    · rw [Nat.sub_self, pow_zero, one_mul]; rfl

end Warp

/-- Covariance of the integrals under stretch and time translation. -/
lemma stretch_pay (r v₀ e L S a b) (p : Sky) :
    pay (r*e) (fun v => L (v₀ + r^2 * v)) (fun q => S (q.stretch r v₀))
      a (fun u => (b u).stretch r) p =
      (pay e L S (v₀ + r^2 * a) b (p.stretch r v₀)).stretch r :=
  (Warp.mk r v₀).pay_pull e L S a b p

/-- Covariance of the pointwise prescription under stretch and time
translation. This works even as the angular scale passes through zero. -/
lemma stretch_emit (r v₀ e) {L L' : Tilt} {S S' : Beam} {p : Sky} (b : Bill)
    (hL : L' =ᶠ[𝓝 p.1] (fun v => L (v₀ + r^2 * v)))
    (hS : S' =ᶠ[𝓝 p] (fun q => S (q.stretch r v₀))) :
    emit (r*e) L' S' p (b.stretch r) = (emit e L S (p.stretch r v₀) b).stretch r := by
  rw [emit_congr _ hL hS]
  exact (Warp.mk r v₀).emit_pull e L S p b

end Trace

/-! ### Weak amplitude and energy -/

lemma flux_smul (e : ℝ) (L : Tilt) (H : Beam) (p : Sky) :
    flux L (e • H) p = e^2 * flux L H p := by
  rw [flux, flux, dot_smul, Complex.real_smul, map_mul, Complex.normSq_ofReal,
    mul_left_comm, pow_two]

lemma energy_smul (e : ℝ) (L : Tilt) (H : Beam) (u : Q) :
    energy L (e • H) u = e^2 * energy L H u := by
  simp only [energy, flux_smul, intervalIntegral.integral_const_mul]

namespace Trace
namespace Weak
open AP.Extensions
variable (L : Tilt) (H : Beam) (b : Q → Bill)

def out (e : ℝ) : Sky → Bill :=
  pay e L (e • H) 0 (fun u => (b u).stretch e)

def oneW (e : ℝ) : Beam := weyl1 e L (e • H)

def twoW (e : ℝ) : Beam := two e L (e • H) (out L H b e)

def rate (e : ℝ) : Beam := fee3 e L (e • H) (out L H b e)

lemma mass (e : ℝ) (p : Sky) :
    (out L H b e p).mass =
      e^2 * ((b p.2).mass + ∫ v in 0..p.1, flux L H (v,p.2)) := by
  simp only [out, pay_mass, haul, Bill.stretch_mass, flux_smul,
    intervalIntegral.integral_const_mul, mul_add]

def A (e : ℝ) : ℂ := (1 + (e:ℂ))/2
def B (e : ℝ) : ℂ := ((e:ℂ) - 1)/2

/-- Interpolate an expression of the form `e² * (x + e*y)` from
its values at `1` and `-1`. -/
def mix (e : ℝ) (f g : Beam) : Beam :=
  fun p => (e:ℂ)^2 * (A e * f p - B e * g p)

/-- The two inputs to the equation for charge three are of this form. -/
def Poly (f : ℝ → Beam) : Prop :=
  ∀ p, ∃ x y : ℂ, ∀ e : ℝ, f e p = (e:ℂ)^2 * (x + e * y)

lemma Poly.eq {f : ℝ → Beam} (h : Poly f) (e : ℝ) :
    f e = mix e (f 1) (f (-1)) := by
  funext p
  obtain ⟨x,y,hp⟩ := h p
  simp only [mix, hp, Complex.ofReal_one, Complex.ofReal_neg, A, B]
  ring

lemma onePoly : Poly (oneW L H) := by
  intro p
  refine ⟨conj (dz (dot L H) p), 0, fun e => ?_⟩
  have hd : dot L (e • H) = e • dot L H := funext (dot_smul L e H)
  rw [oneW, weyl1, hd, dz_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_zero, add_zero, pow_two, mul_assoc]

lemma twoPoly : Poly (twoW L H b) := by
  intro p
  let m := (b p.2).mass + ∫ v in 0..p.1, flux L H (v,p.2)
  refine ⟨m - H p * conj (dot L H p), conj (dz (dz H) p), fun e => ?_⟩
  have hz : dz (e • H) = e • dz H := funext (dz_smul e H)
  have hm : (out L H b e p).mass = e^2 * m := mass ..
  rw [twoW, two, weyl2, hm, Complex.ofReal_mul, Complex.ofReal_pow, hz, dz_smul,
    Pi.smul_apply, dot_smul]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

lemma source_sub (j : ℕ) {p : Sky} (f f' : Beam) {g g' : Beam}
    (hg : DifferentiableAt ℝ g p) (hg' : DifferentiableAt ℝ g' p) :
    source 1 L H j (fun q => f q - f' q) (fun q => g q - g' q) p =
      source 1 L H j f g p - source 1 L H j f' g' p := by
  rw [source, source, source, dzBar_sub hg hg']
  ring

lemma source_mul (j : ℕ) (p : Sky) (s : ℂ) (f g : Beam) :
    source 1 L H j (fun q => s * f q) (fun q => s * g q) p = s * source 1 L H j f g p := by
  rw [source, source, dzBar_const_mul]
  ring

lemma source_mix (e : ℝ) (j : ℕ) {p : Sky} (f f' : Beam) {g g' : Beam}
    (hg : DifferentiableAt ℝ g p) (hg' : DifferentiableAt ℝ g' p) :
    source 1 L H j (mix e f f') (mix e g g') p =
      mix e (source 1 L H j f g) (source 1 L H j f' g') p := by
  unfold mix
  rw [source_mul, source_sub L H j _ _ (hg.const_mul _) (hg'.const_mul _),
    source_mul, source_mul]

lemma rate_eq (e : ℝ) (p : Sky) :
    rate L H b e p = e * source 1 L H 2 (oneW L H e) (twoW L H b e) p := by
  change source e L (e • H) 2 (oneW L H e) (twoW L H b e) p = _
  rw [source, source, Pi.smul_apply, Complex.real_smul,
    kick, kick, Complex.ofReal_one]
  ring

variable {L H b} {p : Sky}
    (h : Live L H (uIcc 0 p.1)) (hb : Cash b) (hu : p.2 ≠ 0)
include h hb hu

lemma cdTwo (e : ℝ) : ContDiffAt ℝ ∞ (twoW L H b e) p :=
  (((h.smul e).cd_broadcast e (hb.stretch e) hu).state_ψ 2 : _)

lemma rate_interp (e : ℝ) :
    rate L H b e p = (e:ℂ)^3 *
      (A e * rate L H b 1 p + B e * rate L H b (-1) p) := by
  have d (r) := (cdTwo h hb hu r).differentiableAt (by decide)
  rw [rate_eq, rate_eq, rate_eq, (onePoly L H).eq e, (twoPoly L H b).eq e,
    source_mix L H e 2 _ _ (d _) (d _), Complex.ofReal_one, Complex.ofReal_neg,
    Complex.ofReal_one, mix]
  ring

def total (L : Tilt) (H : Beam) (b : Q → Bill) (e : ℝ) (p : Sky) : ℂ :=
  ∫ v in 0..p.1, rate L H b e (v,p.2)

lemma rate_cont (e : ℝ) :
    ContinuousOn (fun v => rate L H b e (v,p.2)) (uIcc 0 p.1) := by
  intro v hv
  have hc : ContDiffAt ℝ ∞ (rate L H b e) (v,p.2) :=
    ((h.mono (uIcc_subset_uIcc_left hv)).smul e).cd_fee3 e (hb.stretch e) hu
  exact (hc.continuousAt.comp (f := fun v => (v,p.2))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

lemma total_interp (e : ℝ) :
    total L H b e p = (e:ℂ)^3 *
      (A e * total L H b 1 p + B e * total L H b (-1) p) := by
  have hi (r) (c : ℂ) := ((rate_cont h hb hu r).const_mul c).intervalIntegrable
    (μ := MeasureTheory.volume)
  unfold total
  rw [← intervalIntegral.integral_const_mul (A e), ← intervalIntegral.integral_const_mul (B e),
    ← intervalIntegral.integral_add (hi ..) (hi ..), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun v hv =>
    rate_interp (p := (v,p.2)) (h.mono (uIcc_subset_uIcc_left hv)) hb hu e)

omit h hb hu in
lemma shortThird_eq (e : ℝ) :
    shortThird e L H b p =
      A e * total L H b 1 p + B e * total L H b (-1) p := by
  have pos : out L H b 1 = pay 1 L H 0 b := by
    simp only [out, one_smul, Bill.stretch_one]
  have neg : out L H b (-1) = pay (-1) L (-H) 0 (fun u => (b u).stretch (-1)) := by
    rw [out, neg_one_smul]
  have hval (r) : (out L H b r p).third =
      r * (b p.2).third + total L H b r p := rfl
  dsimp only [shortThird]
  rw [← pos, ← neg, hval, hval, A, B, Complex.ofReal_neg, Complex.ofReal_one]
  ring

lemma short (e : ℝ) :
    (out L H b e p).third = e * (b p.2).third + (e:ℂ)^3 * shortThird e L H b p := by
  rw [shortThird_eq, ← total_interp h hb hu]
  rfl

end Weak
end Trace

/-! ### Stability of the normalized change -/

namespace Ingoing
open SmoothBranching
variable {k : ℕ∞ω} {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter ι} {z : P}
  {e : ι → P → ℝ} {e₀ : P → ℝ}
  {L : ι → P → Tilt} {L₀ : P → Tilt}
  {S : ι → P → Beam} {S₀ : P → Beam}
  {b : ι → P → Q → Bill} {b₀ : P → Q → Bill} {p : Sky}
  (h : Ingoing k l z e e₀ L L₀ S S₀ 0 b b₀ p)

include h

private lemma positive :
    Ingoing k l z (fun _ _ => 1) (fun _ => 1) L L₀ S S₀ 0 b b₀ p :=
  ⟨h.order, h.frame, tendsCAt_fixed, h.coeff, h.init⟩

private lemma negative :
    Ingoing k l z (fun _ _ => -1) (fun _ => -1) L L₀
      (fun i y => -(S i y)) (fun y => -(S₀ y)) 0
      (fun i y u => (b i y u).stretch (-1)) (fun y u => (b₀ y u).stretch (-1)) p where
  order := h.order
  frame := h.frame
  scale := tendsCAt_fixed
  coeff v hv := ⟨(h.coeff v hv).1, (h.coeff v hv).2.1, (h.coeff v hv).2.2.neg⟩
  init := tendsCAt_fixed.bill_stretch h.init

lemma tShortThird :
    TendsCAt k l
      (fun i x => shortThird (e i x.1) (L i x.1) (S i x.1) (b i x.1) x.2)
      (fun x => shortThird (e₀ x.1) (L₀ x.1) (S₀ x.1) (b₀ x.1) x.2) (z,p) := by
  have pos := h.positive.tPay.bill_third
  have neg := h.negative.tPay.bill_third
  have te := (h.scale.of_le le_self_add).fst' (y := p) |>.ap_ofReal
  have init := ((tendsCAt_fst (p := (z,p))).prodMk tendsCAt_snd.snd).andThen
    (h.init.of_le le_self_add).bill_third
  have one := tendsCAt_fixed (x := (z,p)) (n := k) (l := l) (c := (1 : ℂ))
  exact (((Reg.tends_div_const (one.add te) 2).mul pos).add
    ((Reg.tends_div_const (te.sub one) 2).mul neg)).sub init

end Ingoing

end BlackHoleFormation.Pulse.AP.Scri

end
end

end OAI.MathematicalPhysics.VacuumCollapse
