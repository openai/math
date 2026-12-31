module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Winding
public import OAI.MathematicalPhysics.NewtonianGravity.Junctions

import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Dilation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Leaving Lagrange, approaching Euler

The winding argument (§J.3), using the compact evolution and the two
observables from `GlobalSpec` and topology from `Winding`.

* `departure`: an analytic departure loop on the Lagrange unstable
  manifold, winding once. We use monotonicity of the rescaled radial
  velocity v (and invariance of the angle coordinate in case of equality).
* `sign`: key lemma to switch to a new sign test near Euler that detects
  its stable hypersurface (after recutting to fixed radius). For this
  test we show the expected sign on collinear points with v at least its
  Euler value. Uses monotonicity again, to exclude the stable surface.
* `detector`: the new test works as desired near gate points in the
  invariant core, by `sign` and properties in `GlobalSpec`.
* `through`: by winding and compactness we find the desired crossing of
  this test after a finite evolution.
* `connect`: conclude, getting odd-order connection as in the paper.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler Filter Real
open scoped Topology ContDiff FastNormed FastBox

namespace Gate
open Global Set

variable {o L E : PFrame} {t : ℝ}

lemma obs_zero (o : PFrame) (ρ z) : obs o ρ z 0 = o.slice .future ρ 0 (0, z) := by
  rw [obs, azimuth_zero, Triple.mapR_one]

/-! ## Monotonicity criterion

On half-infinite dwells here, v is nondecreasing, with angle coordinate
unchanged in case of equality, even comparing with the limit.
-/

def Rises (x y : ℝ × ℂ) : Prop :=
  x.1 ≤ y.1 ∧ (x.1 = y.1 → x.2 = y.2)

lemma Rises.trans {x y z} (h : Rises x y) (k : Rises y z) : Rises x z := by
  refine ⟨h.1.trans k.1, fun e => ?_⟩
  have a := h.1.antisymm (k.1.trans_eq e.symm)
  exact (h.2 a).trans (k.2 (a.symm.trans e))

lemma rises_limit {u : ℕ → ℝ × ℂ} {p}
    (t : Tendsto u atTop (𝓝 p)) (step : ∀ n, Rises (u n) (u (n + 1))) :
    Rises (u 0) p := by
  have m : Monotone (fun n => (u n).1) := monotone_nat_of_le_succ fun n => (step n).1
  have h n : (u n).1 ≤ p.1 :=
    ge_of_tendsto t.fst_nhds <| (eventually_ge_atTop n).mono fun _ g => m g
  refine ⟨h _, fun e => ?_⟩
  have c n := le_antisymm (m (Nat.zero_le n)) ((h n).trans_eq e.symm)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds t.snd_nhds (.of_forall fun n => ?_)
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans ((step n).2 ((c n).symm.trans (c _)))

lemma rises_from {u : ℕ → ℝ × ℂ} {p}
    (t : Tendsto u atTop (𝓝 p)) (step : ∀ n, Rises (u (n + 1)) (u n)) :
    Rises p (u 0) := by
  have neg (x y : ℝ × ℂ) : Rises (-x) (-y) ↔ Rises y x := by
    simp only [Rises, Prod.fst_neg, Prod.snd_neg, neg_le_neg_iff, neg_inj]
    rw [eq_comm (a := x.1), eq_comm (a := x.2)]
  exact (neg ..).mp (rises_limit t.neg (fun n => (neg ..).mpr (step n)))

def score (o : PFrame) (g : ℂ → ℂ) (z : W) := (vr o z, g z.w)

structure Law (o : PFrame) (g : ℂ → ℂ) : Prop where
  cont : ContinuousAt g 0
  step {a z} (ha : 0 < a) (h : o.StepAt .future a 0 0 z) :
    Rises (score o g z) (score o g (o.step .future a 0 0 z))

lemma law (G : Witness L E) {g} (hm : o.m = E.m) (hc : AnalyticAt ℝ g 0)
    (obs' : ∀ {ρ z}, o.On ρ 0 0 z → ∀ θ,
      G.v (obs o ρ z θ) = vr o z ∧ G.g (obs o ρ z θ) = g z.w) :
    Law o g := by
  refine ⟨hc.continuousAt, fun {a z} ha h => ?_⟩
  have h0 := zero_lt_one' ℝ
  have he := (zero_mul ((1 : ℝ) ^ 2)).symm
  have hj := (zero_div (1 : ℝ)).symm
  have left := obs' (h.source h0 he hj) 0
  have right := obs' (h.target h0 he hj) 0
  rw [obs_zero] at left right
  have hop := h.hop h0 he hj
  rw [hm] at hop
  have k := G.hop hop (mul_pos (pow_pos h0 _) (h.elapsed_pos ha))
  rw [left.1, right.1, left.2, right.2] at k
  exact k

namespace Law

variable {g} (k : Law o g) {S U : Type} [FastBox S] [FastBox U] {c : W ≃L[ℝ] S × U}
  (d : Linger o t c)

include k

lemma sol_limit {z} (hz : ‖z‖ < d.r) {a : ℕ → ℕ∞ × ℕ∞}
    (ha : Tendsto a atTop (𝓝 (⊤, ⊤))) :
    Tendsto (fun n => score o g (shape c (d.sol (a n) z))) atTop (𝓝 (o.b, g 0)) := by
  have h := (shape c).continuous.continuousAt.tendsto.comp (d.converges hz ha)
  rw [d.corner hz, map_zero] at h
  exact ((vr_tendsto d.good).comp h).prodMk_nhds
    (k.cont.tendsto.comp (W.wL.continuous.continuousAt.tendsto.comp h))

lemma moves {z} (hz : ‖z‖ < d.r) (he : z.2.1 = 0) (hj : z.1.1 = 0) :
    Rises (score o g (shape c z)) (score o g (shape c (advance o .future t c z))) := by
  have h := d.reg hz
  rw [he, hj] at h
  rw [advance, shape_seed, he, hj]
  exact k.step d.t_pos h

lemma stable {s : S} (hs : ‖s‖ < d.r) :
    Rises (score o g (d.stable (0, s))) (o.b, g 0) := by
  have hz : ‖(((0, s), 0) : Seed S U)‖ < d.r :=
    pair_lt (pair_lt d.zero_lt hs) d.zero_lt
  refine rises_limit (k.sol_limit d hz (ENat.tendsto_natCast_nhds_top.prodMk_nhds
    tendsto_const_nhds)) (fun n => ?_)
  rw [← d.left_step hz]
  exact k.moves d (d.bound hz ..) (d.energy_top hz _) ((d.spin hz n _).trans (mul_zero _))

lemma unstable {s : U} (hs : ‖s‖ < d.r) :
    Rises (o.b, g 0) (score o g (d.unstable (0, s))) := by
  have hz : ‖((0, 0, s) : Seed S U)‖ < d.r :=
    pair_lt d.zero_lt (pair_lt d.zero_lt hs)
  refine rises_from (k.sol_limit d hz (tendsto_const_nhds.prodMk_nhds
    ENat.tendsto_natCast_nhds_top)) (fun n => ?_)
  conv => rhs; rw [← d.right_step hz]
  exact k.moves d (d.bound hz ..) ((d.energy hz _ _).trans (mul_zero _)) (d.spin_top hz _)

end Law

/-! ## Departure -/

section
variable (G : Witness L E) (d : LDwell L t)

/-- Surface leaving the Lagrange shape; shape coordinates at energy and spin zero. -/
def lift (p : Pair) : W := d.unstable (0, p)

lemma analytic_lift {p} (h : ‖p‖ < d.r) : AnalyticAt ℝ (lift d) p :=
  (d.analytic_unstable (pair_lt d.zero_lt h)).comp (f := fun x => (0, x))
    (analyticAt_const.prod analyticAt_id)

lemma lift_on {p} (h : ‖p‖ < d.r) {ρ} (hρ : 0 < ρ) : L.On ρ 0 0 (lift d p) :=
  d.unstable_on (pair_lt d.zero_lt h) hρ (zero_mul _).symm

lemma plane (hl : L.Lagrange) (s : Pair) :
    (fderiv ℝ (lift d) 0 s).w = ⟨s.2, s.1⟩ := by
  have h := (d.analytic_unstable (u := (0, 0)) d.zero_lt).differentiableAt.hasFDerivAt.comp
    (f := fun x => (0, x)) 0
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..))
  change HasFDerivAt (lift d) _ 0 at h
  rw [h.fderiv]
  change (fderiv ℝ d.unstable 0 (0, s)).w = _
  have a : (-1 : ℝ) / 8 < 0 := by norm_num
  rw [d.unstable_tangent, lchart_inv, Hom.saddle_symm_apply _ d.good.b_pos (a.trans hl.k₂_pos),
    Hom.saddle_symm_apply _ d.good.b_pos (a.trans hl.k₁_pos)]
  exact Complex.ext (add_zero s.2) (add_zero s.1)

/-- g gives coordinates on this departing surface (here: analytic section). -/
lemma coords (hl : L.Lagrange) :
    ∃ p : ℂ → Pair, p 0 = 0 ∧ AnalyticAt ℝ p 0 ∧
    ∀ᶠ z in 𝓝 0, G.gL (lift d (p z)).w = z := by
  let f := G.gL ∘ W.wL ∘ lift d
  have h := analytic_lift d d.zero_lt
  have l0 : lift d 0 = 0 := d.unstable_zero
  have z0 : (W.wL ∘ lift d) 0 = 0 := by rw [Function.comp_apply, l0, map_zero]
  have f0 : f 0 = 0 := (congrArg G.gL z0).trans G.gL_zero
  have g := z0.symm ▸ G.analytic_gL
  have hf : AnalyticAt ℝ f 0 := g.comp ((W.wL.analyticAt _).comp h)
  have hi : Function.Bijective (fderiv ℝ f 0) := by
    have hf' := g.differentiableAt.hasFDerivAt.comp 0
      (W.wL.hasFDerivAt.comp 0 h.differentiableAt.hasFDerivAt)
    unfold f
    rw [hf'.fderiv, z0]
    refine G.iso_gL.comp (f := fun s => (fderiv ℝ (lift d) 0 s).w) ?_
    simp_rw [plane d hl]
    exact ⟨fun _ _ e => Prod.ext (congrArg Complex.im e) (congrArg Complex.re e),
      fun z => ⟨(z.im, z.re), rfl⟩⟩
  have s := (AnalyticAt.cAt (n := ω) hf).exists_inverse (by simp)
    ⟨(LinearEquiv.ofBijective _ hi).toContinuousLinearEquiv, rfl⟩
  rw [f0] at s
  obtain ⟨p, hp, ha, hg, -⟩ := s
  exact ⟨p, hp, ha.contDiffAt.analyticAt, hg⟩

/-- One analytic departure loop (angle parametrizing the winding test).
Its states have rescaled radial velocity uniformly greater than the Lagrange
level in the sense `b_L < c ≤ v`. -/
lemma departure (hl : L.Lagrange) (hm : L.m = E.m)
    {P : W → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∃ c > L.b, ∃ r > (0 : ℝ), ∃ p : ℝ → Pair, ∀ a,
      AnalyticAt ℝ p a ∧ ‖p a‖ < d.r ∧ P (lift d (p a)) ∧
      c ≤ vr L (lift d (p a)) ∧ G.gL (lift d (p a)).w = r * Complex.exp (a * Complex.I) := by
  obtain ⟨q, q0, qa, qg⟩ := coords G d hl
  have tq := qa.continuousAt.tendsto
  rw [q0] at tq
  have tl := (analytic_lift d d.zero_lt).continuousAt.tendsto
  have l0 : lift d 0 = 0 := d.unstable_zero
  rw [l0] at tl
  obtain ⟨r, hr, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (qa.eventually_analyticAt.and ((tq.eventually (near_lt d.zero_lt)).and
      (((tl.comp tq).eventually hp).and qg)))
  let S := Metric.sphere (0 : ℂ) r
  have h z (hz : z ∈ S) := @H z (Metric.mem_sphere.mp hz).le
  have cont : ContinuousOn (vr L ∘ lift d ∘ q) S := by
    intro z hz
    obtain ⟨a, b, -⟩ := h z hz
    exact ((cont_vr d.good (lift_on d b zero_lt_one)).comp (f := lift d ∘ q)
      ((analytic_lift d b).comp a).continuousAt).continuousWithinAt
  have lt z (hz : z ∈ S) : L.b < vr L (lift d (q z)) := by
    obtain ⟨-, b, -, g⟩ := h z hz
    have l := (law G hm G.analytic_gL G.atL).unstable d b
    refine l.1.lt_of_ne (fun e => ?_)
    have eq := (l.2 e).trans g
    exact (dist_pos.mp ((Metric.mem_sphere.mp hz).symm ▸ hr)) (eq.symm.trans G.gL_zero)
  obtain ⟨c, hc, hc'⟩ := (isCompact_sphere _ _).exists_forall_le' cont lt
  let u (a : ℝ) := r * Complex.exp (a * Complex.I)
  refine ⟨c, hc, r, hr, q ∘ u, fun a => ?_⟩
  have ha : u a ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [u]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg hr.le]
  have ua : AnalyticAt ℝ u a :=
    analyticAt_const.mul (analyticAt_cexp.restrictScalars.comp
      ((Complex.ofRealCLM.analyticAt _).mul analyticAt_const))
  obtain ⟨an, b, p, g⟩ := h _ ha
  exact ⟨an.comp ua, b, p, hc' _ ha, g⟩

end

/-! ## The sign test at Euler -/

/-- Test after recut by log increment `p.1`. -/
def test (e : EDwell E t) (p : ℝ × W) := gap e (E.step .future p.1 0 0 p.2)

variable (G : Witness L E) (e : EDwell E t)

lemma gap_nil : gap e 0 = 0 := by
  rw [gap, map_zero, map_zero]
  change _ - grow E (e.stable 0) = 0
  rw [e.stable_zero, map_zero, sub_self]

lemma step_near (r : RadialSpec) (he : E.Good) (a : ℝ) :
    ∀ᶠ p : ℝ × W in 𝓝 (a, 0), E.StepAt .future p.1 0 0 p.2 :=
  ((continuous_fst.prodMk (continuous_const.prodMk
    (continuous_const.prodMk continuous_snd))).tendsto (a, 0)).eventually (r.regular he .future a)

lemma step_origin (r : RadialSpec) (he : E.Good) (a : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × W => E.step .future p.1 0 0 p.2) (a, 0) :=
  (r.at_zero he .future a).analytic.comp (x := (a, (0 : W))) (f := fun p => (p.1, 0, 0, p.2))
    (analyticAt_fst.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_snd)))

lemma test_origin (r : RadialSpec) (a : ℝ) : AnalyticAt ℝ (test e) (a, 0) := by
  refine (gap_analytic e ?_).comp (step_origin r e.good a)
  rw [(r.at_zero e.good .future a).step_zero, map_zero]
  exact e.zero_lt

lemma hd_origin (r : RadialSpec) : hdmd (test e) (0, 0) = grow E := by
  have h := (test_origin e r 0).differentiableAt.hasFDerivAt.comp 0
    (ContinuousLinearMap.inr ℝ ℝ W).hasFDerivAt
  rw [hdmd_zero]
  refine h.unique ((gap_tangent e).congr_of_eventuallyEq ?_)
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto 0).eventually
    (step_near r e.good 0)] with z hz
  exact congrArg (gap e) (hz.zero_step rfl)

/-- Increasing in both longitudinal coordinates at zero.
This uses k₁ > 1 (Euler). -/
lemma grow_sign (he : E.Good) (hk : 1 < E.k₁) :
    0 < grow E (0, 1, 0) ∧ 0 < grow E (0, 0, 1) := by
  have hμ : 3 / 2 < Hom.μ E.k₁ := lt_sqrt_of_sq_lt (by linear_combination 2 * hk)
  have hp : 0 < Hom.μ E.k₁ := lt_trans (by norm_num) hμ
  have hb := he.b_pos
  have g x y :
      grow E (0, x, y) = (x + (y / (E.b / 2) - 3 / 2 * x) / Hom.μ E.k₁) / 2 := by
    have hk' : (-1 : ℝ) / 8 < E.k₁ := lt_trans (by norm_num) hk
    change (echart E .future _).2 = _
    rw [echart_apply, Hom.saddle_apply _ hb hk']
    rfl
  rw [g, g, zero_div, mul_one, zero_sub, zero_add, mul_zero, sub_zero]
  refine ⟨half_pos ?_, by positivity⟩
  rw [neg_div, ← sub_eq_add_neg, sub_pos]
  exact (div_lt_one hp).mpr hμ

/-- Test sign from derivative, when longitudinal positions and velocities
(cut coordinates) agree in sign and transverse coordinates vanish. -/
lemma aligned (r : RadialSpec) (hk : 1 < E.k₁) :
    ∀ᶠ p in 𝓝 (0 : ℝ × W), p.2.1 = 0 →
      let x := p.2.2.1
      x ≠ 0 → 0 ≤ x * p.2.2.2 → 0 < x * test e p := by
  have c := (test_origin e r 0).contDiffAt (n := 1)
  have q := (ContDiffAt.hdmd (m := 0) c (by simp)).continuousAt
  have pos z (hz : 0 < grow E z) : ∀ᶠ p in 𝓝 (0 : ℝ × W), 0 < hdmd (test e) p z :=
    (q.clm_apply continuousAt_const).eventually (lt_mem_nhds (by dsimp only; rwa [hd_origin e r]))
  obtain ⟨a, b⟩ := grow_sign e.good hk
  filter_upwards [pos _ a, pos _ b, (ContDiffAt.eventually_hdmd_apply c) one_ne_zero]
    with ⟨t, z⟩ ha hb eq hz _ hx hg
  have nil : test e (t, 0) = 0 := by
    rw [test, (r.at_zero e.good .future t).step_zero, gap_nil]
  rw [nil, sub_zero] at eq
  let D := hdmd (test e) (t, z)
  have sum : D z = z.2.1 * D (0, 1, 0) + z.2.2 * D (0, 0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul z.2.2, ← map_smul, ← map_smul, ← map_add]
    congr 1
    change z.1 = 0 at hz
    exact Prod.ext (by simp [hz]) (Prod.ext (by simp) (by simp))
  change 0 < z.2.1 * _
  rw [← eq, sum, mul_add, ← mul_assoc, ← mul_assoc]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_self_pos.mpr hx) ha) (mul_nonneg hg hb.le)

lemma vr_real (o : PFrame) (x y : ℝ) :
    vr o (0, x, y) =
      (√(2 * (Triple.Split.A.U o.m (o.push (1, x))) - y ^ 2) + x * y) /
        √(√(1 + x ^ 2)) := by
  have hw : W.w (0, x, y) = x := rfl
  have hp : W.p (0, x, y) = y := rfl
  rw [vr, factor, PFrame.vel, PFrame.rad, PFrame.spin, hw, hp, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, sub_self,
    zero_pow two_ne_zero, sub_zero, add_zero, Complex.norm_real, Complex.norm_real,
    norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
  rfl

lemma safer (o : PFrame) {x y a : ℝ} (hxy : x * y ≤ 0) (ha : a ∈ Icc (0 : ℝ) 1) :
    vr o (0, x, y) ≤ vr o (0, x, a * y) := by
  rw [vr_real, vr_real]
  refine div_le_div_of_nonneg_right (add_le_add (sqrt_le_sqrt (sub_le_sub_left ?_ _)) ?_)
    (sqrt_nonneg _)
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha.1 ha.2)
  · rw [mul_left_comm]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right ha.2 hxy)

/-- Away from gate direction, a zero of the test is incompatible with already
having v at least its Euler value. -/
lemma exclude (r : RadialSpec) :
    ∀ᶠ p in 𝓝 (0 : ℝ × W), 0 < p.1 → E.b ≤ vr E p.2 →
      (G.gE p.2.w).im ≠ 0 → test e p ≠ 0 := by
  have k := law G rfl G.analytic_gE G.atE
  have h := ((decay E).continuous.continuousAt.comp
    (step_origin r e.good 0).continuousAt).tendsto
  rw [Function.comp_apply, (r.at_zero e.good .future 0).step_zero, map_zero] at h
  filter_upwards [step_near r e.good 0, h.eventually (near_lt e.zero_lt)]
    with p hp hs hpos hv hg hz
  rw [Function.comp_apply] at hs
  have b := k.stable e hs
  rw [gap_zero e hs hz] at b
  have rise := (k.step hpos hp).trans b
  have eq : G.gE p.2.w = G.gE 0 := rise.2 (rise.1.antisymm hv)
  obtain ⟨a, -, ha⟩ := G.sign_gE.self_of_nhds
  rw [Complex.ofReal_zero, mul_zero] at ha
  exact hg ((congrArg Complex.im eq).trans ha)

/-- Sign on collinear points with v ≥ b. If the shape and velocity coordinates
disagree in sign, interpolate to zero velocity coordinate. This keeps v ≥ b, so
a zero of the test is impossible by monotonicity. -/
lemma sign (r : RadialSpec) (hk : 1 < E.k₁) :
    ∀ᶠ p in 𝓝 (0 : ℝ × W), 0 < p.1 → E.b ≤ vr E p.2 → p.2.1 = 0 →
      (G.gE p.2.w).im ≠ 0 → 0 < (G.gE p.2.w).im * test e p := by
  obtain ⟨ε, he, H⟩ := Metric.eventually_nhds_iff.mp
    ((aligned e r hk).and ((exclude G e r).and (test_origin e r 0).eventually_analyticAt))
  filter_upwards [near_lt (show ‖(0 : ℝ × W)‖ < ε from norm_zero.trans_lt he),
    (continuous_snd.snd.fst.tendsto (0 : ℝ × W)).eventually G.sign_gE]
    with ⟨a, b, x, y⟩ hb g ha hv h0 hg
  change b = 0 at h0
  subst b
  obtain ⟨c, hc, eq⟩ := g
  change (G.gE x).im = c * x at eq
  change (G.gE x).im ≠ 0 at hg
  have hx : x ≠ 0 := right_ne_zero_of_mul (eq ▸ hg)
  change 0 < (G.gE x).im * _
  rw [eq, mul_assoc]
  refine mul_pos hc ?_
  rcases le_total 0 (x * y) with h | h
  · exact (H ((dist_zero_right _).trans_lt hb)).1 rfl hx h
  let p (s : ℝ) : ℝ × W := (a, 0, x, s * y)
  have bound {s} (hs : s ∈ Icc 0 1) : dist (p s) 0 < ε := by
    rw [dist_zero_right]
    have hy : ‖s * y‖ ≤ ‖y‖ := by
      rw [norm_mul, norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg y) hs.2
    exact lt_of_le_of_lt (max_le_max le_rfl
      (max_le_max le_rfl (max_le_max le_rfl hy))) hb
  have pos : 0 < x * test e (p 0) :=
    (H (bound (left_mem_Icc.mpr zero_le_one))).1 rfl hx
      (show 0 ≤ x * (0 * y) by rw [zero_mul, mul_zero])
  have cont : ContinuousOn (fun s => x * test e (p s)) (Icc 0 1) := by
    have cp : Continuous p := continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.mul continuous_const)))
    intro s hs
    exact (continuousAt_const.mul ((H (bound hs)).2.2.continuousAt.comp
      (f := p) cp.continuousAt)).continuousWithinAt
  rw [← show p 1 = (a, 0, x, y) from by dsimp only [p]; rw [one_mul]]
  by_contra! hn
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc' zero_le_one cont ⟨hn, pos.le⟩
  exact (H (bound hs)).2.1 ha (hv.trans (safer E h hs)) hg
    ((mul_eq_zero.mp eq).resolve_left hx)

/-! ## Reading gate points

Through the gate we want the recut sign test to be defined directly on
regularized phase space. Read off raw (variable cutting radius) data at
a point there, before taking a step to a fixed radius.
-/

open Triple

abbrev State := RPt 2

def cis (θ : ℝ) := Complex.exp (θ * Complex.I)

-- Position/velocity in frame; and after rotating first position positive
def Qf (o : PFrame) (x : State) := o.pull (x.read none).1
def Vf (o : PFrame) (x : State) := o.pull (x.read none).2

def aim (o : PFrame) (x : State) : ℂ := ‖(Qf o x).1‖ / (Qf o x).1
def Qr (o : PFrame) (x : State) := aim o x • Qf o x
def Vr (o : PFrame) (x : State) := aim o x • Vf o x

def radius (o : PFrame) (x : State) := √‖(Qf o x).1‖
def raw (o : PFrame) (x : State) : W :=
  W.pack ((radius o x ^ 2)⁻¹ • (Qr o x).2) (radius o x • (Vr o x).2)

/-- Open conditions for representing phase point by a cut. -/
structure Reads (o : PFrame) (x : State) : Prop where
  ord : x.Ordinary
  nz : (Qf o x).1 ≠ 0
  vp : 0 < (Vr o x).1.re

namespace Reads
variable {x : State} (h : Reads o x)
include h

lemma pos : 0 < radius o x := sqrt_pos_of_pos (norm_pos_iff.mpr h.nz)

lemma norm_aim : ‖aim o x‖ = 1 := by
  rw [aim, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h.nz)]

lemma readC : ContinuousAt (RegPoint.read none) x :=
  (RegPoint.analyticAt_read h.ord).continuousAt

lemma QfC : ContinuousAt (Qf o) x := o.pull.continuous.continuousAt.comp h.readC.fst

lemma ac : ContinuousAt (aim o) x :=
  (Complex.continuous_ofReal.continuousAt.comp h.QfC.fst.norm).div h.QfC.fst h.nz

lemma VrC : ContinuousAt (Vr o) x :=
  h.ac.smul (o.pull.continuous.continuousAt.comp h.readC.snd)

lemma rc : ContinuousAt (radius o) x := h.QfC.fst.norm.sqrt

lemma rawC : ContinuousAt (raw o) x :=
  W.equiv.symm.continuous.continuousAt.comp
    ((((h.rc.pow 2).inv₀ (pow_ne_zero _ h.pos.ne')).smul (h.ac.smul h.QfC).snd).prodMk
      (h.rc.smul h.VrC.snd))

lemma near : ∀ᶠ y in 𝓝 x, Reads o y := by
  filter_upwards [RegPoint.isOpen_ordinary.mem_nhds h.ord,
    h.QfC.fst.eventually (eventually_ne_nhds h.nz),
    (Complex.continuous_re.continuousAt.comp h.VrC.fst).eventually (lt_mem_nhds h.vp)]
    with y a b c using ⟨a, b, c⟩

lemma yaw : ∃ θ : State → ℝ, ∀ᶠ y in 𝓝 x, ContinuousAt θ y ∧ cis (-θ y) = aim o y := by
  let z := aim o x
  let f y := aim o y / z
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (h.norm_aim.symm ▸ one_ne_zero)
  have hs : f x ∈ Complex.slitPlane :=
    (show f x = 1 from div_self hz).symm ▸ Complex.one_mem_slitPlane
  have hc : ContinuousAt f x := h.ac.div_const _
  have arg w (hw : ‖w‖ = 1) : cis (Complex.arg w) = w := by
    simpa only [cis, hw, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w
  refine ⟨fun y => -((f y).arg + z.arg), ?_⟩
  filter_upwards [h.near, hc.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with y hy hs
  have yc : ContinuousAt f y := hy.ac.div_const _
  refine ⟨(((Complex.continuousAt_arg hs).comp yc).add continuousAt_const).neg, ?_⟩
  have n : ‖f y‖ = 1 := by dsimp only [f]; rw [norm_div, hy.norm_aim, h.norm_aim, div_one]
  rw [neg_neg, cis, Complex.ofReal_add, add_mul, Complex.exp_add, ← cis, ← cis,
    arg _ n, arg z h.norm_aim]
  exact div_mul_cancel₀ _ hz

lemma position : Qr o x = radius o x ^ 2 • (1, (raw o x).w) := by
  refine Prod.ext ?_ ?_
  · change ‖(Qf o x).1‖ / (Qf o x).1 * (Qf o x).1 = radius o x ^ 2 • 1
    rw [div_mul_cancel₀ _ h.nz, radius, sq_sqrt (norm_nonneg _), Complex.real_smul, mul_one]
  · exact (smul_inv_smul₀ (pow_ne_zero 2 h.pos.ne') _).symm

end Reads

lemma Qf_map (o : PFrame) (θ : ℝ) (x) :
    Qf o (mapR (azimuth 2 θ) x) = cis θ • Qf o x := by
  rw [Qf, read_mapR]
  exact o.pull_azimuth θ _

lemma Vf_map (o : PFrame) (θ : ℝ) (x) :
    Vf o (mapR (azimuth 2 θ) x) = cis θ • Vf o x := by
  rw [Vf, read_mapR]
  exact o.pull_azimuth θ _

lemma undo (θ : ℝ) (x : State) :
    mapR (azimuth 2 θ) (mapR (azimuth 2 (-θ)) x) = x := by
  rw [mapR_mapR]
  change mapR (azimuth 2 θ * azimuth 2 (-θ)) x = _
  rw [← azimuth_add (Or.inl rfl), add_neg_cancel, azimuth_zero, mapR_one]

/-- Recovering the point from the cut representation. -/
lemma Reads.recognize {x : State} (h : Reads o x) (ho : o.Good) (hx : (sys o.m 2).Good 0 x)
    (hj : regJ x = 0) {θ} (ht : cis (-θ) = aim o x) :
    o.On (radius o x) 0 0 (raw o x) ∧ obs o (radius o x) (raw o x) θ = x := by
  have m := ho.central.pos
  have val := sys_valid m 2
  let y := mapR (azimuth 2 (-θ)) x
  have a : y.Ordinary := (ordinary_mapR _).mpr h.ord
  have b : (sys o.m 2).Good 0 y :=
    (good_mapR m (isRot_azimuth (Or.inl rfl) _).norm_map).mpr hx
  have pos : Qf o y = Qr o x := by unfold y; rw [Qf_map, ht]; rfl
  have vel : Vf o y = Vr o x := by unfold y; rw [Vf_map, ht]; rfl
  have ang : Triple.J (y.read none) = 0 := by
    rw [← regJ_eq m b a]
    rw [regJ_mapR, hj, map_zero]
  have ang0 : Triple.J (y.read none) 0 = 0 := by rw [ang]; rfl
  have good : (sys o.m 2).Good 0 (Split.A.ord o.m (y.read none)) := by
    rwa [Split.ord_A m, b.ofOrd_read val a]
  obtain ⟨dom, en⟩ := (Split.A.good_ord m).mp good
  obtain ⟨on, eq⟩ := ho.hit (s := .future) h.pos dom en
    ang0 (pos.trans h.position)
    ((congrArg Prod.snd vel).trans (inv_smul_smul₀ h.pos.ne' _).symm)
    (show 0 < (Vf o y).1.re from vel.symm ▸ h.vp)
  refine ⟨on, ?_⟩
  rw [obs, PFrame.slice, eq, b.ofOrd_read val a]
  exact undo θ x

lemma read_origin (ho : o.Good) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    let x := obs o ρ 0 θ
    Reads o x ∧ radius o x = ρ ∧ raw o x = 0 := by
  intro x
  have on := ho.on_zero hρ
  have hq : Qf o x = cis θ • (ρ ^ 2 • ((1, 0) : ℂ × ℂ)) := by
    unfold x obs
    rw [Qf_map, Qf, ho.read _ on, ho.central.unitary.pull_cut_fst, W.w_zero]
  have hv : Vf o x = cis θ • (ρ⁻¹ • ((o.b, 0) : ℂ × ℂ)) := by
    unfold x obs
    rw [Vf_map, Vf, ho.read _ on, ho.central.unitary.pull_cut_snd, W.p_zero,
      zero_mul, zero_div, vel_zero]
  have fst : (Qf o x).1 = cis θ * ↑(ρ ^ 2 : ℝ) := by
    rw [hq, Prod.smul_fst, Prod.smul_fst, Complex.real_smul, mul_one]
    rfl
  have hn : ‖(Qf o x).1‖ = ρ ^ 2 := by
    rw [fst, cis, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, norm_of_nonneg (sq_nonneg _)]
  have nz := norm_ne_zero_iff.mp (hn.trans_ne (pow_ne_zero 2 hρ.ne'))
  have c : aim o x * cis θ = 1 := by
    rw [aim, hn, div_mul_eq_mul_div, mul_comm, ← fst, div_self nz]
  have q0 : Qr o x = ρ ^ 2 • (1, 0) := by rw [Qr, hq, smul_smul, c, one_smul]
  have v0 : Vr o x = ρ⁻¹ • ((o.b, 0) : ℂ × ℂ) := by rw [Vr, hv, smul_smul, c, one_smul]
  have vp : 0 < (Vr o x).1.re := by
    rw [v0, Prod.smul_fst, Complex.smul_re, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr hρ) ho.b_pos
  refine ⟨⟨(ordinary_mapR _).mpr (ho.ordinary _ on), nz, vp⟩, ?_, ?_⟩
  · rw [radius, hn, sqrt_sq hρ.le]
  · rw [raw, q0, v0, Prod.smul_snd, Prod.smul_snd,
      smul_zero, smul_zero, smul_zero, smul_zero, W.pack_zero]

/-! ### Noncollinearity -/

def area (q : Q 2) := wedge q.1 q.2

lemma area_zero {q : Q 2} (h : mapQ (flipAxis 2 1) q = q) : area q = 0 := by
  have zero (x : V 2) (e : flipAxis 2 1 x = x) : x 1 = 0 := by
    apply neg_eq_self.mp
    calc
      _ = flipAxis 2 1 x 1 := by rw [flipAxis_apply_apply, ite_eq_left (by rfl)]
      _ = _ := by rw [e]
  have z : area q 0 = 0 := by
    rw [area, wedge_two, zero q.2 (congrArg Prod.snd h), zero q.1 (congrArg Prod.fst h),
      mul_zero, zero_mul, sub_self]
  rw [biv_two_eq (area q), z, zero_smul]

lemma area_rot (q : Q 2) (θ) : area (mapQ (azimuth 2 θ) q) = area q := by
  change wedge (azimuth 2 θ q.1) (azimuth 2 θ q.2) = _
  rw [← wedgeMap_wedge, (isRot_azimuth (Or.inl rfl) _).wedgeMap_two]
  rfl

/-- Tracing back along a passage from a collinear end. -/
lemma traced {m : M} (hm : m.Pos) {x y : State} {δ}
    (h : Hop m 0 x y δ) (hy : mapR (flipAxis 2 1) y = y) :
    area (x.read none).1 = 0 := by
  have k := (h.symm hm (Or.inl rfl)).pass
  have m := (pass_map_iff hm (isOrth_flipAxis 2 1)).mpr k
  rw [hy] at m
  have e := congrArg (RegPoint.read none) (m.unique k hm)
  rw [read_mapR, read_mapR] at e
  rw [← area_rot _ (-δ).2]
  exact area_zero (congrArg Prod.fst e)

lemma area_departure (hl : L.Lagrange) : ∀ᶠ z : W in 𝓝 0, ∀ {ρ}, L.On ρ 0 0 z →
    area ((L.slice .future ρ 0 (0, z)).read none).1 ≠ 0 := by
  have f : area (L.push (1, W.w 0)) ≠ 0 := by
    change area L.full ≠ 0
    rw [L.full_eq, area, cartQ_apply]
    intro h
    apply hl.noncol
    rw [← wedge_cart, h]
    rfl
  have c : Continuous (fun z : W => area (L.push (1, z.w))) :=
    ((wedge.continuous.comp continuous_fst).clm_apply continuous_snd).comp
      (L.push.continuous.comp (continuous_const.prodMk W.wL.continuous))
  filter_upwards [(c.tendsto 0).eventually (eventually_ne_nhds f)] with z f ρ on
  rw [hl.good.read _ on]
  have hp := pow_ne_zero 2 on.pos.ne'
  change area (ρ ^ 2 • L.push (1, z.w)) ≠ 0
  rw [area, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul,
    smul_apply]
  exact smul_ne_zero hp (smul_ne_zero hp f)

/-! ## Recutting to a fixed radius -/

def span (E : PFrame) (R : ℝ) (x : State) := log (R / radius E x)
def target (E : PFrame) (R : ℝ) (x : State) :=
  E.step .future (span E R x) 0 0 (raw E x)

/-- Good region for the recut, with a coherent positive passage to the
fixed cut (using a local choice of yaw). -/
def Ready (R : ℝ) (P : W → Prop) (K : Set State) (x : State) : Prop :=
  ∃ δ : State → Pair, ∀ᶠ y in 𝓝[K] x,
    G.v y < E.b + 1 ∧
    ContinuousAt (target E R) y ∧
    P (target E R y) ∧ AnalyticAt ℝ (gap e) (target E R y) ∧
    E.On R 0 0 (target E R y) ∧ ContinuousAt δ y ∧ 0 < (δ y).1 ∧
    Hop E.m 0 y (E.slice .future R 0 (0, target E R y)) (δ y)

variable {R ρ c a : ℝ} {P : W → Prop} {D : Set W} {K : Set State} {f : State → State}
  (S : Global.System L E G.v G.g D ρ c K f)

lemma Reads.spanC {x} (h : Reads E x) (hR : 0 < R) : ContinuousAt (span E R) x :=
  (continuousAt_const.div h.rc h.pos.ne').log (div_pos hR h.pos).ne'

lemma recut_origin (he : E.Good) (hρ : 0 < ρ) (hra : R = ρ * exp a) {θ x}
    (hx : x = obs E ρ 0 θ) :
    Reads E x ∧ Tendsto (fun y => (span E R y, raw E y)) (𝓝 x) (𝓝 (a, 0)) := by
  obtain ⟨h, p, q⟩ := hx.symm ▸ read_origin he hρ θ
  have hr := hra.symm ▸ mul_pos hρ (exp_pos a)
  have t := (h.spanC hr).tendsto.prodMk_nhds h.rawC.tendsto
  have z : span E R x = a := by
    rw [span, hra, p, mul_div_cancel_left₀ _ hρ.ne', log_exp]
  rw [z, q] at t
  exact ⟨h, t⟩

include S in
lemma ready (r : RadialSpec) (hp : ∀ᶠ z in 𝓝 0, P z) (hρ : 0 < ρ) (ha : 0 < a)
    (hra : R = ρ * exp a) {x θ} (hx : x = obs E ρ 0 θ) (hk : x ∈ K) :
    Ready G e R P K x := by
  have hR := hra.symm ▸ mul_pos hρ (exp_pos a)
  obtain ⟨h, t⟩ := recut_origin e.good hρ hra hx
  have tz : Tendsto (target E R) (𝓝 x) (𝓝 0) :=
    (r.at_zero e.good .future a).step_zero ▸
      ((step_origin r e.good a).continuousAt.tendsto.comp t :)
  have v0 : G.v x < E.b + 1 := by
    rw [hx, (G.atE (e.good.on_zero hρ) θ).1, vr_zero]
    exact lt_add_one _
  have g0 : AnalyticAt ℝ (gap e) 0 := gap_analytic e (by rw [map_zero]; exact e.zero_lt)
  obtain ⟨w, hw⟩ := h.yaw
  let u y := E.fee .future (span E R y) 0 0 (raw E y)
  refine ⟨fun y => (radius E y ^ 3 * (u y).1, (u y).2 + w y), ?_⟩
  have near := nhdsWithin_le_nhds (a := x) (s := K)
  filter_upwards [near hw, near h.near,
    near (tz.eventually (hp.and g0.eventually_analyticAt)),
    near (t.eventually (step_near r e.good a)),
    near (t.fst_nhds.eventually (lt_mem_nhds ha)),
    (S.continuous_v x hk).eventually (gt_mem_nhds v0),
    self_mem_nhdsWithin] with y yw hy yz k pos v yk
  obtain ⟨-, eq⟩ := hy.recognize e.good (S.good yk) (S.regJ yk) yw.2
  have er : radius E y * exp (span E R y) = R := by
    rw [span, exp_log (div_pos hR hy.pos), mul_div_cancel₀ R hy.pos.ne']
  have ct : ContinuousAt (fun z => (span E R z, (0 : ℝ), (0 : ℝ), raw E z)) y :=
    (hy.spanC hR).prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk hy.rawC))
  have cu : ContinuousAt u y := (k.fee_analytic.continuousAt.tendsto.comp ct.tendsto :)
  refine ⟨v, (k.analytic.continuousAt.tendsto.comp ct.tendsto :), yz.1, yz.2, ?_,
    ((hy.rc.pow 3).mul cu.fst).prodMk (cu.snd.add yw.1),
    mul_pos (pow_pos hy.pos _) (k.elapsed_pos pos), ?_⟩
  · have g := k.target hy.pos (zero_mul _).symm (zero_div _).symm
    rwa [er] at g
  · have g := (k.hop hy.pos (zero_mul _).symm (zero_div _).symm).rotate_left
      e.good.central.pos (Or.inl rfl) (w y)
    rwa [er, ← obs, eq] at g

lemma ready_near {x} (h : Ready G e R P K x) :
    ∀ᶠ y in 𝓝[K] x, Ready G e R P K y ∧ ContinuousWithinAt (gap e ∘ target E R) K y := by
  obtain ⟨δ, k⟩ := h
  filter_upwards [k, eventually_eventually_nhdsWithin.mpr k] with y h k
  exact ⟨⟨δ, k⟩, (h.2.2.2.1.continuousAt.comp h.2.1).continuousWithinAt⟩

lemma signs {x y : ℝ} (h : x ≠ 0 → 0 < x * y) :
    (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  constructor
  · intro hx
    exact pos_of_mul_pos_right (h hx.ne') hx.le
  · intro hx
    exact lt_of_not_ge (fun hy => (h hx.ne).not_ge
      (mul_nonpos_of_nonpos_of_nonneg hx.le hy))

include S in
/-- The gate test detecting an Euler connection. -/
lemma detector (r : RadialSpec) (hk : 1 < E.k₁)
    (hp : ∀ᶠ z in 𝓝 0, P z) (hρ : 0 < ρ) :
    ∃ R > 0, GateTest K f G.g (Ready G e R P K) (gap e ∘ target E R) := by
  have t : Tendsto (fun a : ℝ => (a, (0 : W))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and
    (t.eventually (eventually_eventually_nhds.mpr (sign G e r hk)))).exists
  refine ⟨_, mul_pos hρ (exp_pos a), fun x hx hg => ?_⟩
  obtain ⟨θ, x0⟩ := S.gate hx hg
  change 0 < a at ha
  refine ⟨ready_near G e (ready G e S r hp hρ ha rfl x0 (tailCore_subset hx)), ?_⟩
  obtain ⟨u, v⟩ := recut_origin e.good hρ (a := a) rfl x0
  obtain ⟨w, hw⟩ := u.yaw
  rw [eventually_nhdsWithin_iff]
  filter_upwards [v.eventually h, v.snd_nhds.eventually S.near_gate,
    u.near, hw, v.fst_nhds.eventually (lt_mem_nhds ha)] with y test m b yw pos hy
  have k := tailCore_subset hy
  obtain ⟨on, eq⟩ := b.recognize e.good (S.good k) (S.regJ k) yw.2
  obtain ⟨vel, line⟩ := m on _ (eq.symm ▸ hy)
  have g := (G.atE on (w y)).2
  rw [eq] at g
  rw [g]
  exact signs (test pos vel line)

/-! ## Making the connection -/

lemma odd {f g : ℝ → ℝ} {x : ℝ} (ha : AnalyticAt ℝ f x)
    (hg : Crosses g x) (eq : g =ᶠ[𝓝 x] f) : OddZero f x := by
  have hn : ¬∀ᶠ t in 𝓝 x, f t = 0 := by
    intro h
    obtain ⟨t, n, e, z⟩ := (hg.2.1.and_eventually (eq.and h)).exists
    exact n.ne (e.trans z)
  obtain ⟨d, q, hq, hz, h⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  refine ⟨d, Nat.not_even_iff_odd.mp (fun he => ?_), q, hz, ((AnalyticAt.cAt hq).and h)⟩
  have eq := eq.trans h
  rcases lt_or_gt_of_ne hz with lt | gt
  · have l := eq.and (hq.continuousAt.eventually (gt_mem_nhds lt))
    obtain ⟨t, p, xt, e, n⟩ := (hg.2.2.and (eventually_mem_nhdsWithin.and
      (l.filter_mono nhdsWithin_le_nhds))).exists
    exact p.not_gt (e.trans_lt (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr xt) _) n))
  · obtain ⟨t, n, e, p⟩ := (hg.2.1.and_eventually
      (eq.and (hq.continuousAt.eventually (lt_mem_nhds gt)))).exists
    exact n.not_ge (e.symm ▸ mul_nonneg (he.pow_nonneg _) p.le)

include S in
/-- Follow a departure loop, winding through the gate, then recut.
Absorb all exact dilations in the starting radius. -/
lemma through (r : RadialSpec) (hk : 1 < E.k₁) (hρ : 0 < ρ)
    (hl : L.Good) (hm : L.m = E.m)
    (hp : ∀ᶠ z in 𝓝 0, P z)
    {b : ℝ} {w : ℝ → W} (hb : 0 < b) (cw : Continuous w)
    (hw : ∀ s, L.On 1 0 0 (w s) ∧ w s ∈ D ∧ c ≤ vr L (w s) ∧
      G.gL (w s).w = b * Complex.exp (s * Complex.I)) :
    ∃ A > 0, ∃ B > 0, ∃ s : ℝ, ∃ y : ℝ → W,
      ContinuousAt y s ∧ P (y s) ∧ AnalyticAt ℝ (gap e) (y s) ∧
      E.On B 0 0 (y s) ∧ Crosses (gap e ∘ y) s ∧
      FlowsAlong (𝓝 s) (fun _ => L.m) (fun _ => 0)
        (fun u => L.slice .future A 0 (0, w u))
        (fun u => E.slice .future B 0 (0, y u)) := by
  obtain ⟨B, hB, gate⟩ := detector G e S r hk hp hρ
  let x s := L.slice .future 1 0 (0, w s)
  have xk s : x s ∈ K := S.start (hw s).2.1 (hw s).2.2.1
  have xc : Continuous x := continuous_iff_continuousAt.mpr fun s =>
    (hl.sliceAt .future (hw s).1).smooth.self_of_nhds.continuousAt.comp
      (f := fun a => (0, w a)) (continuousAt_const.prodMk cw.continuousAt)
  have xg s : G.g (x s) = b * Complex.exp (s * Complex.I) := by
    unfold x
    rw [← obs_zero, (G.atL (hw s).1 0).2]
    exact (hw s).2.2.2
  obtain ⟨n, hn, s, ⟨δ, h⟩, cross⟩ := ((eventually_gt_atTop 0).and
    (winding S.evolves S.spins gate xk xc hb xg)).exists
  obtain ⟨T, hT, A, hA, pass⟩ := S.passage n hn.ne'
  let z := f^[n] ∘ x
  have cz : Continuous z := (S.evolves.cont.iterate S.evolves.maps n).comp_continuous xc xk
  have ev := (tendsto_nhdsWithin_iff.mpr ⟨cz.tendsto s,
    .of_forall fun u => S.evolves.maps.iterate n (xk u)⟩).eventually h
  obtain ⟨-, ct, p, g, on, -⟩ := ev.self_of_nhds
  refine ⟨A, hA, B, hB, s, target E B ∘ z, ct.tendsto.comp (cz.tendsto s), p, g, on, cross,
    fun u => (T, 0) + δ (z u), ?_⟩
  filter_upwards [ev] with u hu
  obtain ⟨v, -, -, -, -, cd, p, h⟩ := hu
  refine ⟨continuousAt_const.add (cd.tendsto.comp (cz.tendsto u)), ?_, add_pos hT p⟩
  rw [hm]
  have scale := L.slice_scale hl.central.pos .future 1 0 0 (w u) hA
  rw [mul_one, zero_div, mul_zero, hm] at scale
  rw [scale]
  exact (pass _ (xk u) v).hop.trans h e.good.central.pos (Or.inl rfl)

end Gate
open Gate

/-- Euler connection from Lagrange via winding. -/
public theorem connect {L E : PFrame} {t u : ℝ} (r : RadialSpec) (g : GlobalSpec)
    (hl : L.Lagrange) (he : Spiral E) (hk : 1 < E.k₁) (hm : L.m = E.m)
    (d : LDwell L t) (e : EDwell E u) :
    Connection d e := by
  intro P hp
  obtain ⟨G⟩ := g hl.good he.good hm hl.noncol he.real
  obtain ⟨D, hD, ρ, hρ, dyn⟩ := G.dynamics
  obtain ⟨c, hc, b, hb, p, dep⟩ := departure G d hl hm
    ((area_departure hl).and (show ∀ᶠ z in 𝓝 0, z ∈ D from hD))
  obtain ⟨K, f, S⟩ := dyn c hc
  let w := lift d ∘ p
  have aw s : AnalyticAt ℝ w s := (analytic_lift d (dep s).2.1).comp (dep s).1
  have on s {a} : 0 < a → L.On a 0 0 (w s) := lift_on d (dep s).2.1
  obtain ⟨A, hA, B, hB, s, y, cy, py, ay, oy, cross, flows⟩ :=
    through G e S r hk hρ hl.good hm hp hb
      (continuous_iff_continuousAt.mpr fun s => (aw s).continuousAt)
      (fun s => ⟨on s zero_lt_one, (dep s).2.2.1.2, (dep s).2.2.2⟩)
  -- Fix the physical passage germ by continuation. This gives analyticity
  -- despite using only a continuous global evolution.
  obtain ⟨M, hM, eq⟩ := Bridge.extend hl.good he.good hm
    (aw s).continuousAt cy (on s hA) oy flows
  refine ⟨A, hA, B, hB, s, p, (dep s).2.1, (AnalyticAt.cAt (dep s).1), M, hM, ?_⟩
  change P (M (0, w s)) ∧ (M (0, w s)).1 ≠ 0 ∧ OddZero (fun x => gap e (M (0, w x))) s
  rw [eq.self_of_nhds]
  refine ⟨py, fun h => ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ := flows
    have hop := hδ.self_of_nhds.2.1
    have flip := he.good.slice_mirror .future he.real oy
    rw [neg_zero, (W.mirror_eq_self _).mpr h] at flip
    exact (dep s).2.2.1.1 (on s hA) (traced hl.good.central.pos hop flip.symm)
  · have z : AnalyticAt ℝ (fun x => M (0, w x)) s :=
      hM.analytic.comp (f := fun x => (0, w x)) (analyticAt_const.prod (aw s))
    rw [← eq.self_of_nhds] at ay
    exact Gate.odd (ay.comp (f := fun x => M (0, w x)) z) cross
      (eq.mono fun _ h => congrArg (gap e) h.symm)

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
