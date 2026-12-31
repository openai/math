module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Path
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spherical transport and stress

Gas half of the display principle. We work with the smooth quotient
`Pulse.gas`. For the transport identity we apply the `Path.Step` calculus;
for the stress formula, the polar integral of `Sphere.Play`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar Render.Gas Sphere.Path MeasureTheory Real

/-! ## From the smooth quotient to smooth brightness -/

variable {p : Pulse} {t : ℝ × ℝ} {Z : ℝ}

namespace Pulse.Support

theorem f_div (h : p.Support Z t) (w : V 2) :
    p.f t (rad w) / (rad w)^2 = p.gas (t,w ⬝ᵥ w) := by
  rcases (rad_nonneg w).eq_or_lt with e|e
  · rw [← rad_sq, ← e]
    simp [h.vacuum]
  · rw [Pulse.f, ite_eq_left e, mul_div_cancel_left₀ _ (pow_ne_zero _ e.ne'), rad_sq]

theorem f_large (h : p.Support Z t) {z} (hz : √Z < z) : p.f t z = 0 := by
  have q := lt_of_le_of_lt (sqrt_nonneg Z) hz
  rw [Pulse.f, ite_eq_left q]
  apply mul_eq_zero_of_right
  by_contra hf
  exact hz.not_ge ((le_sqrt q.le (le_trans (sq_nonneg _) (h _ hf).2.le)).mpr (h _ hf).2.le)

theorem arc {A q σ B} (h : p.Support Z t) (a : ArcRoot A q σ B (p.f t))
    {c : ℝ} (hc : 0 < c) (w) :
    B (c • momentum A q σ w) = p.gas (t,w ⬝ᵥ w) / c^2 / √π := by
  rw [a.arc hc, ← h.f_div, mul_pow, _root_.mul_comm (c^2), ← div_div]

end Pulse.Support

theorem SmoothRay.pulse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {G A q σ k} {B : E → V 3 → ℝ} {n : ℕ∞ω} {p : E → Pulse} {t : E → ℝ × ℝ}
    (h : SmoothRay n G A q σ k x)
    (arc : ∀ᶠ y in 𝓝 x, ArcRoot (A y) (q y) σ (B y) ((p y).f (t y)))
    (support : ∀ᶠ y in 𝓝 x, (p y).Support Z (t y))
    (cd : ∀ u, ContDiffAt ℝ n (fun v => (p v.1).gas (t v.1, v.2)) (x, u)) :
    ContDiffAt ℝ n (fun y => B y (k y)) x := by
  refine h.arc arc (support.mono fun _ hs _ => hs.f_large) ?_
  intro w dw
  exact ((cd _).comp x (f := fun y => (y,w y ⬝ᵥ w y)) (contDiffAt_id.prodMk
    (dw.dotProduct dw))).congr_of_eventuallyEq (support.mono fun _ hs => hs.f_div _)

/-! ## Witness of display -/

namespace Display

variable (n : ℕ) (P : Panel) (p : Pulse) (G : Met) (Ω : V 4 → ℝ) (B : V 4 → V 3 → ℝ)
    (t : ℝ × ℝ) (g : SO) (σ : ℝ) (F : V 4 → ℝ)

/-- Display with the factor and sign specified. -/
structure Screen : Prop where
  order : 2 ≤ n
  regular : P.RegularAt (n+1 : ℕ) t g
  radial : p.BaseRegular n t
  cdFactor : ContDiffAt ℝ n F (center4 t)
  chart :
    ∀ᶠ z in 𝓝 (center4 t),
      Ω (P.map g z) = F z * p.R (head2 z) ∧
      View (G (P.map g z)) (field P g z) (p.q (head2 z)) (F z ^ 2) σ ∧
      ArcRoot (field P g z) (p.q (head2 z)) σ (B (P.map g z)) (p.f (head2 z))

variable {n P p G Ω B t g σ F}

theorem screen (d : Display n P p G Ω B t g) :
    ∃ σ F, Screen n P p G Ω B t g σ F := by
  obtain ⟨σ, F, df, c⟩ := d.chart
  exact ⟨σ,F,d.order,d.regular,d.radial,df,c⟩

namespace Screen
open Sphere.Extensions

variable (d : Screen n P p G Ω B t g σ F)
include d

theorem view : View (G (P.atFrame t g)) (P.frame t g) (p.q t) (F (center4 t)^2) σ := by
  simpa [field_center] using d.chart.self_of_nhds.2.1

theorem arc : ArcRoot (P.frame t g) (p.q t) σ (B (P.atFrame t g)) (p.f t) := by
  simpa [field_center] using d.chart.self_of_nhds.2.2

theorem scale : Ω (P.atFrame t g) = F (center4 t) * p.R t := by
  simpa using d.chart.self_of_nhds.1

theorem zero : Ω (P.atFrame t g) = 0 ↔ p.R t = 0 := by
  rw [d.scale, mul_eq_zero, or_iff_right (sq_pos_iff.mp d.view.pos)]

theorem reg : P.RegularAt ((n : ℕ∞ω)+1) t g := by simpa using d.regular

theorem two : 2 ≤ (n : ℕ∞ω) := by exact_mod_cast d.order

theorem one : 1 ≤ (n : ℕ∞ω) := le_trans (by decide) d.two

theorem diffeo : DiffeoAt n (P.map g) (center4 t) :=
  (d.reg.of_le le_self_add).diffeo (lt_of_lt_of_le zero_lt_one d.one).ne'

theorem cq : ContDiffAt ℝ n (fun z => p.q (head2 z)) (center4 t) :=
  ContDiffAt.comp (g := p.q) _ (by simpa using d.radial.cd_q)
    (contDiff_head2.contDiffAt (x := center4 t))

theorem metric : ContDiffAt ℝ n G (P.atFrame t g) := by
  apply (d.reg.read_iff _).mpr
  have m := (d.cdFactor.pow 2).smul (contDiff_baseMat.contDiffAt.comp _ d.cq)
  exact m.congr_of_eventuallyEq (d.chart.mono fun _ c => c.2.1.eqn)

theorem conformal : ContDiffAt ℝ n Ω (P.atFrame t g) := by
  rw [← P.map_center4, d.diffeo.smooth_iff le_rfl]
  have r : ContDiffAt ℝ n p.R (head2 (center4 t)) := by simpa using d.radial.cd_R
  exact (d.cdFactor.mul (r.comp _ contDiff_head2.contDiffAt)).congr_of_eventuallyEq
    (d.chart.mono fun _ c => c.1)

theorem surface : Surface P g p.q G σ t where
  regular := d.reg.of_le (d.two.trans le_self_add)
  cd_q := d.radial.cd_q.of_le d.one
  metric := d.metric.of_le d.one
  chart := d.chart.mono fun _ c => ⟨_, c.2.1⟩

/-! ## Smoothness on the null shell, vanishing around pole -/

theorem shell {k} (hk : k ≠ 0) :
    ContDiffAt ℝ n (Function.uncurry B) (P.atFrame t g, k) ∧
    (arcC (G (P.atFrame t g)) (P.frame t g) σ k = 0 →
      Function.uncurry B =ᶠ[𝓝 (P.atFrame t g, k)] 0) := by
  obtain ⟨f,df,hf,hg⟩ := d.diffeo.inverse
  have eq := hf.self_of_nhds
  rw [P.map_center4] at df hg eq
  let o := (P.atFrame t g,k)
  let A (v : V 4 × V 3) := field P g (f v.1)
  let T (v : V 4 × V 3) := head2 (f v.1)
  have eo : f o.1 = center4 t := eq
  have et : T o = t := by unfold T; rw [eo, head2_center4]
  have dz : ContDiffAt ℝ n (fun v => f v.1) o :=
    df.comp o (f := Prod.fst) contDiffAt_fst
  have dt : ContDiffAt ℝ n T o := dz.head2
  have ca := dz.continuousAt.tendsto
  have rv : ∀ᶠ v in 𝓝 o,
      (∃ r, View (G v.1) (A v) (p.q (T v)) r σ) ∧
      ArcRoot (A v) (p.q (T v)) σ (B v.1) (p.f (T v)) := by
    change Tendsto _ _ (𝓝 (f o.1)) at ca
    rw [eo] at ca
    filter_upwards [ca.eventually d.chart,
      (continuous_fst.tendsto o).eventually hg] with v c g
    rw [g] at c
    exact ⟨⟨_, c.2.1⟩, c.2.2⟩
  have ray : SmoothRay n (G ∘ Prod.fst) A (p.q ∘ T) σ Prod.snd o := by
    refine ⟨d.metric.comp o contDiffAt_fst, ?_, ?_, contDiffAt_snd, hk, rv.mono fun _ => And.left⟩
    · have a : ContDiffAt ℝ n (field P g) (f o.1) := by rw [eo]; exact cd_field d.reg
      exact a.comp o (f := fun v => f v.1) dz
    · have q : ContinuousAt p.q (T o) := by rw [et]; exact d.radial.cd_q.continuousAt
      exact q.comp dt.continuousAt
  obtain ⟨Z,s⟩ := d.radial.support
  have sup : ∀ᶠ v in 𝓝 o, p.Support Z (T v) :=
    dt.continuousAt.eventually (by rw [et]; exact s)
  constructor
  · refine ray.pulse (p := fun _ => p) (t := T) (B := fun v => B v.1)
      (rv.mono fun _ => And.right) sup ?_
    intro u
    have g : ContDiffAt ℝ n p.gas (T o,u) := by rw [et]; exact d.radial.cd_gas _
    exact g.comp (o,u) (f := fun v => (T v.1,v.2))
      ((dt.comp (o,u) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)
  · intro h
    have e : A o = P.frame t g := by unfold A; rw [eo, field_center]
    exact ray.vanish (B := fun v => B v.1) (by rw [e]; exact h)
      ((rv.and sup).mono fun _ hv => hv.1.2.vanishing fun _ => hv.2.f_large)

theorem rate (law : p.Law 0 t) {T : ℝ → ℝ × ℝ} {f : ℝ → V 2} {a : ℝ → ℝ}
    (e : T 0 = t)
    (dt : HasDerivAt T (1, p.q t + (f 0 ⬝ᵥ f 0)/2) 0)
    (df : HasDerivAt f (-p.k t • f 0) 0)
    (da : HasDerivAt a (p.k t * a 0) 0)
    (hn : 0 < a 0) :
    HasDerivAt (fun s => p.gas (T s, f s ⬝ᵥ f s) / (a s)^2) 0 0 := by
  have u : HasDerivAt (fun s => f s ⬝ᵥ f s) (-2*p.k t*(f 0 ⬝ᵥ f 0)) 0 := by
    convert df.dotProduct df using 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have g : DifferentiableAt ℝ p.gas (T 0, f 0 ⬝ᵥ f 0) := by
    rw [e]
    exact ((d.radial.cd_gas _).of_le d.one).differentiableAt_one
  have h := pathDiff₂ (d := fun s => f s ⬝ᵥ f s) g dt u
  rw [e, law.transport] at h
  convert! h.div (da.pow 2) (pow_ne_zero _ hn.ne') using 1
  simp only [e, Pi.pow_apply]
  ring

theorem transport_arc (law : p.Law 0 t) (w : V 2) {c : ℝ} (hc : 0 < c) :
    liouville G B (P.atFrame t g) (c • momentum (P.frame t g) (p.q t) σ w) = 0 := by
  let z s := center4 t + (s : ℝ) • arcVel (p.q t) w
  let f s := w + (s : ℝ) • (-p.k t • w)
  let a (s : ℝ) := c + s • (p.k t * c)
  have z0 : z 0 = center4 t := by simp [z]
  have t0 : head2 (z 0) = t := by rw [z0, head2_center4]
  have f0 : f 0 = w := by simp [f]
  have a0 : a 0 = c := by simp [a]
  have step : Step p.q z f a 1 0 := by
    refine ⟨by rw [z0, tail2_center4], by rwa [a0], ?_, ?_, ?_⟩
    · rw [t0, f0, one_smul]
      exact Path.line _ _
    · rw [t0, law.dy_q, one_mul, f0]
      exact Path.line _ _
    · rw [t0, law.dy_q, one_mul, neg_neg, a0]
      exact Path.line _ _
  -- Compute derivative two ways.
  let T s := head2 (z s)
  let X s := P.map g (z s)
  let m s := a s • momentum (field P g (z s)) (p.q (T s)) σ (f s)
  have drift : Drift G X m ((P.frame t g *ᵥ arcVel (p.q t) w) 0) 0 := by
    simpa only [one_mul,f0] using! step.drift d.surface z0
  have x0 : X 0 = P.atFrame t g := by simp [X,z0]
  have m0 : m 0 = c • momentum (P.frame t g) (p.q t) σ w := by
    simp [m, T, a0, z0, field_center, f0]
  have l := drift.gas (B := B) (by
    rw [x0]
    exact ((d.shell drift.ne).1.of_le d.one).differentiableAt_one)
  rw [x0,m0] at l
  apply (mul_eq_zero.mp (l.unique ?_)).resolve_left
    (right_ne_zero_of_mul (d.view.arc_pos w).ne')
  have dt := step.dz.head2
  rw [arcVel, t0, one_smul, head2_pack4] at dt
  have df := step.dw
  rw [t0, law.dy_q, one_mul] at df
  have da := step.dc
  rw [t0, law.dy_q, one_mul, neg_neg] at da
  have r := (d.rate law (T := T) t0 dt df da step.pos).div_const √π
  rw [zero_div] at r
  apply r.congr_of_eventuallyEq
  obtain ⟨Z,hZ⟩ := d.radial.support
  have ht : Tendsto T (𝓝 0) (𝓝 t) := by rw [← t0]; exact dt.continuousAt
  have hz : Tendsto z (𝓝 0) (𝓝 (center4 t)) := by rw [← z0]; exact step.dz.continuousAt
  filter_upwards [hz.eventually d.chart, ht.eventually hZ,
    da.continuousAt.eventually (lt_mem_nhds step.pos)] with s h hs ha
  exact hs.arc h.2.2 ha _

theorem transport (law : p.Law 0 t) {k} (hk : k ≠ 0) :
    liouville G B (P.atFrame t g) k = 0 := by
  rcases d.view.rays hk with ⟨c,hc,w,rfl⟩|⟨c,hc,rfl⟩
  · exact d.transport_arc law w hc
  · rw [liouville, ((d.shell hk).2 (d.view.c_pole hc.le)).fderiv_eq]
    simp

theorem facts : Facts n P p G Ω B t g where
  metric := d.metric
  sliced := d.view.sliced
  factor := d.conformal
  factor_zero := d.zero
  gas _ hk := (d.shell hk).1
  homo := d.arc.homo d.view
  transport law _ hk := d.transport law hk

end Screen
end Display

/-! ## Radial stress -/

namespace Pulse

/-- Stress in the panel from three moments. -/
def sourceMat (q D C U : ℝ) :=
  blocks (2*q^2*D - 2*q*C + U/2) (-2*q*D+C) (-2*q*D+C) (2*D) (C • 1)

def rawSource (p : Pulse) (t) := sourceMat (p.q t) (p.μ 0 t) (p.μ 1 t) (p.μ 2 t)

def source (p : Pulse) (t) := (p.R t)^2 • p.rawSource t

namespace Average

variable (q : ℝ)

theorem bil_sourceMat (D C U s y : ℝ) (v : V 2) (s' y') (v') :
    bil (sourceMat q D C U) (pack4 s y v) (pack4 s' y' v') =
      2 * D * (q*s-y) * (q*s'-y') + U/2 * s*s' +
      C * (v ⬝ᵥ v' - s * (q*s'-y') - s' * (q*s-y)) := by
  rw [sourceMat, bil_blocks, smul_bil, bil, one_mulVec]
  ring

theorem scale (r D C U : ℝ) :
    r • sourceMat q D C U = sourceMat q (r*D) (r*C) (r*U) := by
  apply bil_ext
  intro v v'
  induction v using pack4_cases with | _ =>
  induction v' using pack4_cases with | _ =>
  rw [smul_bil, bil_sourceMat, bil_sourceMat]
  ring

theorem split (D C U : ℝ) :
    sourceMat q D C U = D • sourceMat q 1 0 0 + C • sourceMat q 0 1 0 +
      U • sourceMat q 0 0 1 := by
  apply bil_ext
  intro v v'
  induction v using pack4_cases with | _ =>
  induction v' using pack4_cases with | _ =>
  rw [add_bil, add_bil, smul_bil, smul_bil, smul_bil, bil_sourceMat, bil_sourceMat,
    bil_sourceMat, bil_sourceMat]
  ring

section
open scoped RealArith

variable (z : ℝ)

def square (θ : ℝ) : Mat 4 4 :=
  vecMulVec (arcCov q (polarW θ z)) (arcCov q (polarW θ z))

theorem antipode (θ) : polarW (θ + π) z = -polarW θ z := by
  ext i; fin_cases i
  · change polarW _ _ 0 = -polarW θ z 0
    rw [polarW_zero_slot, polarW_zero_slot, cos_add_pi, neg_mul]
  · change polarW _ _ 1 = -polarW θ z 1
    rw [polarW_one_slot, polarW_one_slot, sin_add_pi, neg_mul]

theorem pair (θ s y : ℝ) (v : V 2) (s' y' : ℝ) (v' : V 2) :
    bil (square q z θ + square q z (θ+π)) (pack4 s y v) (pack4 s' y' v') =
      2 * ((q-z^2/2)*s-y) * ((q-z^2/2)*s'-y') +
      2 * (polarW θ z ⬝ᵥ v) * (polarW θ z ⬝ᵥ v') := by
  simp only [add_bil, square, bil_vecMulVec, arcCov, dot_pack4, dot_polarW]
  rw [antipode, neg_dotProduct, neg_dotProduct]
  ring

theorem quarter (θ) (u v : V 2) :
    (polarW θ z ⬝ᵥ u) * (polarW θ z ⬝ᵥ v) +
    (polarW (θ+π/2) z ⬝ᵥ u) * (polarW (θ+π/2) z ⬝ᵥ v) =
      z^2 * (u ⬝ᵥ v) := by
  conv_rhs => rw [← one_mul (z^2), ← sin_sq_add_cos_sq θ]
  simp only [dotProduct, Fin.sum_univ_two, polarW_zero_slot, polarW_one_slot,
    sin_add_pi_div_two, cos_add_pi_div_two]
  ring

theorem four (θ) :
    square q z θ + square q z (θ+π) +
      (square q z (θ+π/2) + square q z (θ+(π/2+π))) =
    (2:ℝ) • sourceMat q 1 (z^2) (z^4) := by
  apply bil_ext
  intro v v'
  induction v using pack4_cases with | _ _ _ u =>
  induction v' using pack4_cases with | _ _ _ u' =>
  rw [← add_assoc θ, add_bil, pair, pair, smul_bil, bil_sourceMat]
  rarith [quarter z θ u u']

theorem continuous : Continuous (square q z) := by
  have c : ContDiff ℝ 0 (fun θ => polarW θ z) := by
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · change ContDiff ℝ 0 (fun θ => polarW θ z 0)
      simp only [polarW_zero_slot]
      exact contDiff_cos.mul contDiff_const
    · change ContDiff ℝ 0 (fun θ => polarW θ z 1)
      simp only [polarW_one_slot]
      exact contDiff_sin.mul contDiff_const
  apply continuous_iff_continuousAt.mpr
  intro θ
  have d := cd_arcCov (contDiffAt_const (c := q)) (c.contDiffAt (x := θ))
  exact (cd_vecMulVec d d).continuousAt

theorem translate (a) : (∫ θ in -π..π, square q z (θ+a)) = ∫ θ in -π..π, square q z θ := by
  have hp : Function.Periodic (square q z) (π+π) := by
    intro θ
    rw [← add_assoc, square, antipode, antipode, neg_neg]
    rfl
  have e := hp.intervalIntegral_add_eq (-π+a) (-π)
  rw [show -π+a+(π+π) = π+a by ring, neg_add_cancel_left] at e
  rw [intervalIntegral.integral_comp_add_right, e]

theorem integral : ∫ θ in Ioc (-π) π, square q z θ =
    π • sourceMat q 1 (z^2) (z^4) := by
  have h := intervalIntegral.integral_congr (μ := volume) (a := -π) (b := π) (fun θ _ => four q z θ)
  have c := continuous q z
  have i (a : ℝ) : IntervalIntegrable (fun θ => square q z (θ+a)) volume (-π) π :=
    (c.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have i0 := c.intervalIntegrable (μ := volume) (-π) π
  rw [intervalIntegral.integral_add (i0.add (i _)) ((i _).add (i _)),
    intervalIntegral.integral_add i0 (i _), intervalIntegral.integral_add (i _) (i _),
    translate, translate, translate, intervalIntegral.integral_const] at h
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  apply smul_right_injective _ (show (2:ℝ)*2 ≠ 0 by norm_num)
  dsimp
  rw [smul_smul _ π, mul_smul, two_smul, two_smul, h, smul_smul]
  congr 1
  ring

end

def weight (p : Pulse) (t : ℝ × ℝ) (i : ℕ) (z : ℝ) :=
  z * p.gas (t,z^2)^2 * (z^2)^i

variable {n : ℕ} (hp : p.BaseRegular n t)
include hp

theorem integrable_weight (i) : IntegrableOn (weight p t i) (Ioi 0) := by
  have c : Continuous (fun z => p.gas (t,z^2)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hp.cd_gas _).continuousAt.comp (f := fun z => (t,z^2))
        (continuousAt_const.prodMk (continuousAt_id.pow _))
  have d : Continuous (weight p t i) :=
    (continuous_id.mul (c.pow _)).mul ((continuous_id.pow 2).pow i)
  apply (d.integrable_of_hasCompactSupport ?_).integrableOn
  obtain ⟨Z,s⟩ := hp.support
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-√Z) (√Z)) isCompact_Icc ?_
  intro z hz
  have hn : p.gas (t,z^2) ≠ 0 := by
    intro e
    exact hz (by simp [weight, e])
  exact abs_le.mp ((sqrt_sq_eq_abs z).symm.le.trans
    (sqrt_le_sqrt (s.self_of_nhds _ hn).2.le))

theorem integral_weight (i) : ∫ z in Ioi 0, weight p t i z = p.μ i t := by
  rw [hp.μ_eq, Radial.moment]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) => ?_
  rw [weight, Pulse.f, ite_eq_left hz, zpow_sub₀ hz.ne', _root_.zpow_mul, zpow_natCast, zpow_ofNat]
  field_simp

theorem integral_sourceMat :
    ∫ z in Ioi 0, sourceMat q (weight p t 0 z) (weight p t 1 z) (weight p t 2 z) =
      sourceMat q (p.μ 0 t) (p.μ 1 t) (p.μ 2 t) := by
  conv_lhs => arg 2; ext; rw [split]
  have i (k) (M : Mat 4 4) := (integrable_weight hp k).smul_const M
  rw [integral_add, integral_add (i _ _) (i _ _),
    integral_smul_const, integral_smul_const, integral_smul_const, integral_weight hp,
    integral_weight hp, integral_weight hp, ← split]
  · exact (i _ _).add (i _ _)
  · exact i _ _

theorem polar {A σ B} (hb : ArcRoot A q σ B (p.f t)) (z : ℝ) :
    ∫ θ in Ioc (-π) π, polarKernel A q σ (B^2) θ z =
      sourceMat q (weight p t 0 z) (weight p t 1 z) (weight p t 2 z) := by
  obtain ⟨_,s⟩ := hp.support
  have e θ : polarKernel A q σ (B^2) θ z =
      (z * p.gas (t,z^2)^2 / π) • square q z θ := by
    rw [polarKernel, arcKernel, Pi.pow_apply, hb.value, s.self_of_nhds.f_div,
      dot_polarW, div_pow, sq_sqrt pi_pos.le, smul_smul, ← mul_div_assoc, square]
  simp_rw [e]
  rw [integral_smul, integral, smul_smul, div_mul_cancel₀ _ pi_ne_zero, scale]
  simp [weight, ← pow_mul]

end Average

variable {n : ℕ}

theorem source_eq : p.source t = sourceMat (p.q t) (p.D t) (p.C t) (p.U t) :=
  Average.scale ..

theorem cd_sourceMat {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : ℝ × ℝ × ℝ × ℝ => sourceMat x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have q := contDiff_fst (𝕜 := ℝ) (n := k) (E := ℝ) (F := ℝ × ℝ × ℝ)
  have d := contDiff_snd (𝕜 := ℝ) (n := k) (E := ℝ) (F := ℝ × ℝ × ℝ)
  have a := (((contDiff_const (c := (2:ℝ))).mul (q.pow 2)).mul d.fst)
  have b := ((contDiff_const (c := (2:ℝ))).mul q).mul d.snd.fst
  have e := (((contDiff_const (c := (-2:ℝ))).mul q).mul d.fst).add d.snd.fst
  exact contDiff_blocks ((a.sub b).add (d.snd.snd.div_const 2)) e e
    (contDiff_const.mul d.fst) (d.snd.fst.smul contDiff_const)

theorem BaseRegular.cd_rawSource (hp : p.BaseRegular n t) :
    ContDiffAt ℝ n p.rawSource t :=
  cd_sourceMat.contDiffAt.comp t (f := fun s => (p.q s,p.μ 0 s,p.μ 1 s,p.μ 2 s)) (hp.cd_q.prodMk
    ((hp.cd_μ 0).prodMk ((hp.cd_μ 1).prodMk (hp.cd_μ 2))))

end Pulse

/-! ## Displayed stress -/

theorem homo_squared {B : V 3 → ℝ} (h : Homo (-2) B) : Homo (-4) (B^2) := by
  intro c p hc hp
  rw [Pi.pow_apply, Pi.pow_apply, h hc hp, mul_pow]
  rw [show (-4:ℤ) = -2 * 2 by decide, _root_.zpow_mul, zpow_ofNat]

theorem View.expose {G : Met} {Ω : V 4 → ℝ} {x A q σ} {f R : ℝ}
    (v : View (G x) A q (f^2) σ) (e : Ω x = f * R) (hr : R ≠ 0) :
    View (exposed G Ω x) A q (R^2)⁻¹ σ := by
  unfold exposed
  rw [e]
  have hf := sq_pos_iff.mp v.pos
  have h := v.smul (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero hf hr)))
  have a : (f*R)⁻¹^2 * f^2 = (R^2)⁻¹ := by field_simp
  rwa [a] at h

namespace Display.Screen

variable {n : ℕ} {P : Panel} {G : Met} {Ω : V 4 → ℝ} {B : V 4 → V 3 → ℝ}
    {g : SO} {σ : ℝ} {F : V 4 → ℝ}
variable (d : Screen n P p G Ω B t g σ F) (hr : p.R t ≠ 0)
include d

theorem continuous {k} (hk : k ≠ 0) :
    ContinuousAt (B (P.atFrame t g)^2) k :=
  ((d.facts.gas k hk).continuousAt.comp (f := fun k => (P.atFrame t g,k))
    (continuousAt_const.prodMk continuousAt_id)).pow 2

include hr

theorem expose :
    View (exposed G Ω (P.atFrame t g)) (P.frame t g) (p.q t) ((p.R t)^2)⁻¹ σ :=
  d.view.expose d.scale hr

theorem tensor_eq :
    pull (tensor (exposed G Ω (P.atFrame t g)) (B (P.atFrame t g)^2)) (P.frame t g) =
      p.source t := by
  have h := polar_facts (d.expose hr) (homo_squared d.facts.homo) (fun _ => d.continuous)
  rw [h.tensor_polar', inv_inv]
  simp_rw [Pulse.Average.polar _ d.radial d.arc]
  rw [Pulse.Average.integral_sourceMat _ d.radial]
  rfl

theorem tensor_bright {z} (hz : p.f t z ≠ 0) :
    tensor (exposed G Ω (P.atFrame t g)) (B (P.atFrame t g)^2) ≠ 0 := by
  have zpos : 0 < z := by
    by_contra hn
    exact hz (ite_eq_right hn)
  refine tensor_ne (d.expose hr).sliced (fun _ => d.continuous) (fun _ _ => sq_nonneg _)
    (homo_squared d.facts.homo) (d.view.momentum_ne (ax z)) ?_
  rw [Pi.pow_apply, d.arc.value_ax zpos.le]
  exact pow_ne_zero _ (div_ne_zero (div_ne_zero hz (pow_ne_zero _ zpos.ne')) (by positivity))

end Display.Screen

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
