module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Echo
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Solving the mode equation

PRS I.D. Given a mode and effective input for one side, the response
`Echo.col` has good properties, obtained here by probe limits.

* Low regularity and transport; for transport we take the secant
  limit along any suitable trajectory of the stationary transport,
  so no need to differentiate a trajectory with respect to probes.
* Variation of gas moments off the horizon. No endpoint integral
  estimates needed here: there is local uniform support on a compact
  set of **positive** momenta.
* If the input solves the linearized fixed point equation, this all
  gives a homogeneous EF column as needed for `Mode.Testing`. Here we
  use `deriv_sec` to differentiate in y through the variation. And
  similarly, at the seam, to differentiate the traces in time through
  the variation, which gives the balances there.

We apply the single-side Rig test. Its compact readout on effective
inputs (as opposed to raw probes) is simple here: a curve of operators
that is strongly C¹ is norm continuous.

For a paired right hand side, at least one side is solvable without
controls. We first solve the other side with controls; this drives the
first, which we can then solve without changing controls. Vacuum sides
use compactness and pure kernel triviality.

This supplies the modes needed for pacing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped FilterAll

open Ultra

open Sphere Pace Sphere.Adia Finish
open scoped FastInstances.Normed Swift

namespace Echo

variable [Fleet.API] (M : Echo) (e : M.Eff)

/-! ## Gradients -/

namespace Probe
open Ultra.Extensions
variable {M e} {ζ : ℂ} (P : M.Probe e ζ)

def grad [UIdx] (s y z : ℝ) (v : ℝ × ℝ) : ℝ :=
  fderiv ℝ P.b.drift.root ((s, y-M.seam), z) ((0, v.1), v.2) / M.o

lemma grad_lim {a t w : ℝ} (ht : t ∈ M.strip) (hw : 0 < w)
    {s y z : Hy ℝ} (hs : s ⇢ a) (hy : y ⇢ t) (hz : z ⇢ w) (v : ℝ × ℝ) :
    P.grad s y z v ⇢ fderiv ℝ (Function.uncurry M.r.f) (t, w) v := by
  have r := (M.shadow (P.mark 0)).root a _ _ (M.x_gap ht) hw
  simp only [x, sh, Shore.y_x, zero_add] at r
  let π : Phase →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..)).prod
      (ContinuousLinearMap.snd ..)
  change At 1 P.b.drift.root ((Function.uncurry M.sh.r.f) ∘ π) _ at r
  have h := (tendsto_prod_near (fderiv ℝ P.b.drift.root) _).mp
    (r.fderiv_right (m := 0) (by decide)).tendsto _
      ((hs.prodMk (hy.sub (.const _))).prodMk hz)
  have g := M.sh.f_has (M.chart ht) hw
  rw [show t-M.seam + M.sh.m = t from sub_add_cancel ..] at g
  rw [(g.comp ((a, t-M.seam), w) π.hasFDerivAt).fderiv] at h
  have l := (h.clm_apply (.const ((0, v.1), v.2))).div (.const _) M.o_pos.ne'
  change _ ⇢ M.o * fderiv ℝ (Function.uncurry M.r.f) (t, w) v / M.o at l
  rwa [mul_div_cancel_left₀ _ M.o_pos.ne'] at l

lemma grad_bound {y z : Hy ℝ} (hy : Ev (P.X 0 y ∈ M.gap))
    (hz : Ev (0 < z)) (v : ℝ × ℝ) :
    z * P.grad 0 y z v ≲ 1 := by
  have h := (M.shadow (P.mark 0)).grad _ _ (filter_all _ => M.gap_deck ¡hy) hz
  simp only [grad, div_eq_mul_inv, ← mul_assoc]
  refine Bound.mulRS ?_ (.const _)
  refine (h.mulRS (.const ‖(((0:ℝ), v.1), v.2)‖)).transS ?_
  filter_upwards [P.ready, hz] with i g hi
  change _ ≤ z * ‖fderiv ℝ P.b.drift.root ((0, P.b.y 0 (P.X 0 y)), z)‖ * _
  rw [X, g.y_x, abs_mul, abs_of_pos hi, mul_assoc, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hi.le

lemma fit_bound {x : Hy ℝ} (hx : Ev (x ∈ M.deck.J)) (z : Hy ℝ) :
    sec P.d (P.b.drift.fit 0 x z / M.o) (M.r.f (M.y x) z) ≲ 1 := by
  apply Bound.rS
  apply Bound.zoomV
  apply Bound.rV
  have h := M.bound_fit P.here.panel 0 0 x z .zero hx
  change P.b.drift.fit (0+0) x z - (M.camp M.a).drift.fit (0+0) x z ≲ P.d at h
  simp only [add_zero] at h
  refine (h.mulRS (.const M.o⁻¹)).congr ?_ (filter_all _ => rfl)
  filter_upwards [hx] with i hi
  rw [M.camp_fit M.mem 0 hi, ← div_eq_mul_inv, sub_div]
  congr 1
  exact mul_div_cancel_left₀ _ M.o_pos.ne'

include P in
lemma gas_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ M.strip, ∀ z ∈ Ioo (0:ℝ) 10000,
      |z * (ζ * (M.col e).g t z).re| ≤ C := by
  -- The fitted gas slopes are bounded; the correction is problematic
  -- only via the derivative, so use the z-weighted bound. First bound
  -- an internal approximation to the whole expression, then pass to
  -- its limit at each standard point.
  obtain ⟨C, hC, k⟩ := uniformizeBound
    (fun p : ℝ × ℝ => p.1 ∈ M.strip ∧ P.X 0 p.1 ∈ M.gap ∧ p.2 ∈ Ioo 0 10000)
    (fun p =>
      p.2 * sec P.d (P.b.drift.fit 0 (M.x p.1) p.2 / M.o)
        (M.r.f (M.y (M.x p.1)) p.2) +
      (ζ * M.shift p.1 e).re * (p.2 * P.grad 0 p.1 p.2 (1, 0)))
    (fun _ => 1) (by
      intro p hp
      obtain ⟨t, _, hy⟩ := isCompact_Icc.exists_near
        (filter_all _ => Ioo_subset_Icc_self ¡hp.left)
      obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_near
        (filter_all _ => Ioo_subset_Icc_self ¡hp.right.right)
      exact (hz.bS.mulRS (P.fit_bound
        (filter_all _ => M.gap_deck (M.x_gap ¡hp.left)) _)).add
        ((((Near.const _).mul (hy.map_nhds (M.continuous_shift e).continuousAt)).map_nhds
          Complex.continuous_re.continuousAt).bS.mulRS
            (P.grad_bound hp.right.left hp.right.right.left _)))
  refine ⟨C, hC, ?_⟩
  intro t ht z hz
  have f := (P.here.f (.const _) (M.x_gap ht) (.const z) hz.1).sec
  have g := P.grad_lim ht hz.1 (.const 0) (.const _) (.const _) (1, 0)
  change _ ⇢ Pair.fy M.r t z at g
  change |z * (ζ * (_ + M.shift t e * Pair.fy M.r t z)).re| ≤ _
  rw [mul_add, Complex.add_re, ← mul_assoc, re_mul_real, mul_add,
    mul_left_comm z (ζ * M.shift t e).re]
  simp only [abs_one, mul_one] at k
  exact (((Near.const _).mul f).add
    ((Near.const _).mul ((Near.const _).mul g))).absR.le (.const _)
      (filter_all _ => (¡k) (t, z) ⟨ht, ¡(P.inside ht (.const t)), hz⟩)

end Probe

/-! ## Low regularity -/

variable {t : ℝ}

/-- On zeros, all phases must give nonnegative variation. -/
lemma band (ht : t ∈ M.strip) {z} (hz : 0 < z) (hne : (M.col e).g t z ≠ 0) :
    M.r.f t z ≠ 0 := by
  intro h
  have k (ζ : ℂ) : 0 ≤ (ζ * (M.col e).g t z).re := by
    let P := M.lift e ζ
    apply (Near.const 0).le (P.here.raw_f ht (.const _) hz (.const _)).sec
    filter_upwards [P.spun, P.pos] with i g hd
    rw [h, sec, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hd).le (div_nonneg (g.arrival.nonneg ..) M.o_pos.le)
  have h₁ := k (-((M.col e).g t z)⁻¹)
  rw [neg_mul, inv_mul_cancel₀ hne, Complex.neg_re, Complex.one_re] at h₁
  exact (by norm_num : ¬ (0:ℝ) ≤ -1) h₁

lemma bound : ∃ C, ∀ t ∈ M.strip, ∀ z, 0 < z → z * ‖(M.col e).g t z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := (M.lift e 1).gas_bound
  obtain ⟨B, hB, k⟩ := (M.lift e (-Complex.I)).gas_bound
  refine ⟨C+B, fun t ht z hz => ?_⟩
  by_cases he : (M.col e).g t z = 0
  · rw [he, norm_zero, mul_zero]
    exact (add_pos hC hB).le
  have hi := (M.frozen ht).support _ (M.band e ht hz he)
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hz.le)
  rw [mul_add]
  simpa [abs_mul, abs_of_pos hz] using add_le_add (h t ht _ hi) (k t ht _ hi)

lemma low (ht : t ∈ M.strip) : (M.col e).Low t := by
  have cu : ContinuousAt (fun y => M.dR y e) t := by
    apply continuous_phase
    intro ζ
    let P := M.lift e ζ
    apply continuous_sec P.d (P.rad 0) M.r.R
    exact (M.around ht).mono fun _ hy _ hn => (P.here.raw_R hy hn).sec
  refine ⟨?_, M.v_one e ht, M.w_one e ht, ?_, ?_, ?_, ?_⟩
  · rw [show (M.col e).u = _ from funext (M.u_eq e)]
    exact (cu.div (M.frozen ht).dR.continuousAt.ofReal
      (Complex.ofReal_ne_zero.mpr (M.frozen ht).R_pos.ne')).neg
  · apply continuous_phase
    intro ζ
    let P := M.lift e ζ
    apply continuous_sec P.d (P.l 0) M.r.l
    exact (M.around ht).mono fun _ hy _ hn => (P.here.raw_l hy hn).sec
  · apply continuous_phase
    intro ζ
    let P := M.lift e ζ
    apply continuous_sec P.d (P.p 0) M.r.P
    exact (M.around ht).mono fun _ hy _ hn => (P.here.raw_p hy hn).sec
  · intro z hz
    apply continuous_phase
    intro ζ
    let P := M.lift e ζ
    apply continuous_sec P.d (Function.uncurry (P.gas 0)) (Function.uncurry M.r.f)
    filter_upwards [prod_mem_nhds (M.around ht) (lt_mem_nhds hz)] with p hp
    exact fun _ hn => (P.here.raw_f hp.1 hn.fst hp.2 hn.snd).sec
  · obtain ⟨C, h⟩ := M.bound e
    exact ⟨C, (M.around ht).mono h⟩

/-! ## Transport
Along any trajectory of the background flow, transport for the
perturbed gas has an error in terms of the perturbed metric minus
the background metric. Its first variation doesn't require varying
the gradient.
-/

section
variable {y z b s : ℝ → ℝ}

structure Along (y z b s : ℝ → ℝ) (t : ℝ) : Prop where
  mem : y t ∈ M.strip
  pos : 0 < z t
  c : ContinuousAt b t
  ds : HasDerivAt s (b t) t
  dy : HasDerivAt y (b t * ((z t)^2/2 + M.r.q (y t))) t
  dz : HasDerivAt z (b t * (-M.r.k (y t) * z t)) t

omit [Fleet.API] in
lemma bg_along (h : M.Along y z b s t) :
    HasDerivAt (fun r => M.r.f (y r) (z r)) (b t*M.r.f (y t) (z t)) t := by
  have h1 : HasDerivAt (fun r => (y r, z r))
      (b t • ((z t)^2/2 + M.r.q (y t), -M.r.k (y t)*z t)) t :=
    h.dy.prodMk h.dz
  have d := ((M.frozen h.mem).df _ h.pos).hasFDerivAt.comp_hasDerivAt t h1
  rw [map_smul, (M.frozen h.mem).transport _ h.pos] at d
  exact d

namespace Probe
variable {M e} {ζ : ℂ} (P : M.Probe e ζ)

def rhs [UIdx] (s y z : ℝ) : ℝ :=
  P.gas s y z + (M.r.q y - P.Q s y)*P.grad s y z (1, 0) +
    (P.K s y - M.r.k y)*z*P.grad s y z (0, 1)

omit [Fleet.API] in
lemma trial_along [UIdx] (g : P.b.Spun M.n) (h : M.Along y z b s t)
    (hx : P.X (s t) (y t) ∈ M.gap) :
    HasDerivAt (fun r => P.gas (s r) (y r) (z r)) (b t*P.rhs (s t) (y t) (z t)) t := by
  have hd := g.arrival.smooth _ _ _ (M.gap_deck hx) h.pos
  have d := (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    (f := fun r => ((s r, y r-M.seam), z r))
    ((h.ds.prodMk (h.dy.sub_const M.seam)).prodMk h.dz)
  have tr : fderiv ℝ P.b.drift.root ((s t, y t-M.seam), z t)
      ((1, (z t)^2/2 + P.Q (s t) (y t)), -P.K (s t) (y t)*z t) =
      P.b.drift.f (s t) (y t-M.seam) (z t) :=
    g.arrival.transport _ _ _ (M.gap_deck hx) h.pos
  unfold rhs gas grad
  rw [algebra _ _ _ _ _ _ _ _ _ tr]
  exact d.div_const _
where
  algebra (b z q k Q K o f : ℝ) (L : Phase →L[ℝ] ℝ)
      (h : L ((1, z^2/2+Q), -K*z) = f) :
      b * (f/o + (q-Q)*(L ((0, 1), 0)/o) + (K-k)*z*(L ((0, 0), 1)/o)) =
        L ((b, b*(z^2/2+q)), b*(-k*z)) / o := by
    have eq : ((b, b*(z^2/2+q)), b*(-k*z)) =
        b • (((1, z^2/2+Q), -K*z) + (q-Q) • ((0, 1), 0) + ((K-k)*z) • ((0, 0), 1)) := by
      ext <;> simp
      ring
    rw [eq, map_smul, map_add, map_add, map_smul, map_smul, h,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

end Probe

def source (y z : ℝ) : ℂ :=
  (M.col e).g y z - (M.col e).v y * Pair.fy M.r y z +
    (M.col e).w y * z * Pair.fz M.r y z

namespace Probe
variable {M e} {ζ : ℂ} (P : M.Probe e ζ)

lemma rhs_flash {v w : ℝ} (hv : v ∈ M.strip) (hw : 0 < w)
    {s y z : Hy ℝ} (hs : s ⇢ 0) (hy : y ⇢ v) (hz : z ⇢ w) :
    Flash P.d ζ (P.rhs s y z) (M.r.f y z) (M.r.f v w) (M.source e v w) := by
  have g := (P.start hs).raw_f hv hy hw hz
  have q := (P.start hs).raw_q hv hy
  have k := (P.start hs).raw_k hv hy
  -- Use trial gradient even on minus side: its coefficient there is zero.
  have d (a) := Flash.same (d := P.d) (ζ := ζ) (P.grad_lim hv hw hs hy hz a)
  have h := (g.add (((Flash.same q.minus).sub q).mul (d (1, 0)))).add
    (((k.sub (Flash.same k.minus)).mul (Flash.same hz)).mul (d (0, 1)))
  simp only [sub_self, zero_mul, zero_sub, sub_zero, add_zero] at h
  rw [neg_mul, ← sub_eq_add_neg] at h
  exact h

end Probe

lemma deriv_travel (h : ∀ᶠ r in 𝓝 t, M.Along y z b s r) (ht : s t = 0) :
    HasDerivAt (fun r => osc M.lam (s r) * (M.col e).g (y r) (z r))
      (b t * M.source e (y t) (z t)) t := by
  apply deriv_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (fun r => P.gas (s r) (y r) (z r))
    (fun r => M.r.f (y r) (z r))
  · filter_upwards [h] with r hr
    rw [← mul_assoc]
    exact ((P.tick (.const _)).raw_f hr.mem (.const _) hr.pos (.const _)).sec
  · intro r hr
    have he := h.self_of_nhds
    have hs := hr.map_nhds he.ds.continuousAt
    rw [ht] at hs
    have hy := hr.map_nhds he.dy.continuousAt
    have hz := hr.map_nhds he.dz.continuousAt
    have k := (Flash.same (hr.map_nhds he.c)).mul (P.rhs_flash he.mem he.pos hs hy hz)
    rw [zero_mul, zero_add, mul_comm (M.source ..)] at k
    apply k.fires
    · exact filter_all _ => P.trial_along ¡P.spun ¡(hr.ev h) ¡(P.inside he.mem hy)
    · exact filter_all _ => M.bg_along ¡(hr.ev h)

end

lemma transport : (M.col e).Transport M.r M.lam M.strip := by
  intro y z b t hy hz h
  -- Attach ray time, based at t, to invoke deriv_travel.
  let s := fun r => ∫ a in t..r, b a
  have st : s t = 0 := intervalIntegral.integral_same
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp h
  have c : ContinuousOn b (Metric.ball t ε) := fun _ ha =>
    (hs ha).1.continuousWithinAt
  have along : ∀ᶠ r in 𝓝 t, M.Along y z b s r := by
    obtain ⟨_, dy, dz⟩ := h.self_of_nhds
    filter_upwards [Metric.ball_mem_nhds t hε,
      dy.continuousAt.eventually (M.around hy),
      dz.continuousAt.eventually (lt_mem_nhds hz)] with r hr h1 h2
    obtain ⟨hc, d1, d2⟩ := hs hr
    refine ⟨h1, h2, hc, ?_, d1, d2⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (c.mono ((convex_ball t ε).ordConnected.uIcc_subset
        (Metric.mem_ball_self hε) hr)).intervalIntegrable
      (c.stronglyMeasurableAtFilter Metric.isOpen_ball _ hr) hc
  have d := ((osc_deriv M.lam _).scomp _ along.self_of_nhds.ds.neg).mul
    (M.deriv_travel e along st)
  simp only [Function.comp_apply, Pi.neg_apply, st, neg_zero, osc_zero, one_mul] at d
  convert! d using 1
  · funext r
    rw [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, ← mul_assoc,
      ← osc_add, neg_add_cancel, osc_zero, one_mul]
  · rw [neg_smul, smul_neg, neg_neg, Complex.real_smul, source]
    ring

end Echo

/-! ## Gas moment secants with compact support in the open half-line -/

namespace Flash
open intervalIntegral

variable {d : Hy ℝ} {φ : ℂ}

lemma integral {p q : Hy (ℝ → ℝ)} {a : ℝ → ℝ} {b : ℝ → ℂ} {l r : ℝ}
    (hp : Ev (IntervalIntegrable p volume l r))
    (hq : Ev (IntervalIntegrable q volume l r))
    (ha : ContinuousOn a (uIcc l r)) (hb : ContinuousOn b (uIcc l r))
    (h : ∀ w ∈ uIcc l r, ∀ z : Hy ℝ, z ⇢ w → Flash d φ (p z) (q z) (a w) (b w)) :
    Flash d φ (∫ z in l..r, p z) (∫ z in l..r, q z) (∫ z in l..r, a z) (∫ z in l..r, b z) := by
  refine ⟨nearInt l r hp ha (fun _ hw z _ hz => (h _ hw z hz).plus),
    nearInt l r hq ha (fun _ hw z _ hz => (h _ hw z hz).minus), ?_⟩
  have hn := nearInt l r (f := fun z => Pace.sec d (p z) (q z))
    (filter_all _ => (¡hp |>.sub ¡hq).const_mul _)
    (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hb))
    (fun _ hw z _ hz => (h _ hw z hz).sec)
  rw [← intervalIntegral.integral_const_mul]
  change _ ⇢ Complex.reCLM (∫ x in l..r, φ * b x)
  rw [← Complex.reCLM.intervalIntegral_comp_comm
    (hb.intervalIntegrable.const_mul φ)]
  exact hn.congr (filter_all _ => sec_integral _ ¡hp ¡hq)

structure Packed (f : Hy (ℝ → ℝ)) : Prop where
  cont : Ev (ContinuousOn f (Ioi 0))
  bound : ∀ z : Hy ℝ, Ev (0 < z) → Ev (f z ≠ 0) → z ≲ 1 ∧ 1 ≲ z

variable {p q : Hy (ℝ → ℝ)}

lemma box (hp : Packed p) (hq : Packed q) :
    ∃ l r, 0 < l ∧ l ≤ r ∧ Ev (∀ z ∈ Ioi (0:ℝ) \ Ioc l r, p z = 0 ∧ q z = 0) := by
  let P : Hy (ℝ → Prop) := fun z => 0 < z ∧ (p z ≠ 0 ∨ q z ≠ 0)
  have h (z : Hy ℝ) (hz : Ev (P z)) : z ≲ 1 ∧ 1 ≲ z := by
    rcases ev_or.mp hz.right with h | h
    · exact hp.bound z hz.left h
    · exact hq.bound z hz.left h
  obtain ⟨c, hc, h1⟩ := uniformizeBound P (fun _ => 1) (fun z => z) (fun z hz => (h z hz).2)
  obtain ⟨b, _, h2⟩ := uniformizeBound P (fun z => z) (fun _ => 1) (fun z hz => (h z hz).1)
  refine ⟨(1/2)/c, max _ b, by positivity, le_max_left _ _, ?_⟩
  filter_upwards [h1, h2] with i h1 h2
  rintro z ⟨(hz : 0 < z), he⟩
  by_contra H
  have k : P z := ⟨hz, not_and_or.mp H⟩
  replace h1 := h1 z k
  replace h2 := h2 z k
  rw [abs_one, abs_of_pos hz] at h1 h2
  rw [mul_one] at h2
  exact he ⟨(div_lt_iff₀' hc).mpr (lt_of_lt_of_le (by norm_num) h1), le_max_of_le_right h2⟩

lemma compact_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℝ} (hl : 0 < l) (hr : l ≤ r)
    {f : ℝ → E} (h : ∀ z ∈ Ioi (0:ℝ) \ Ioc l r, f z = 0) :
    (∫ z in l..r, f z) = ∫ z in Ioi (0:ℝ), f z := by
  rw [integral_of_le hr]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ hx => hl.trans hx.1) h).symm

lemma moment {a : ℝ → ℝ} {b : ℝ → ℂ}
    (hp : Packed p) (hq : Packed q)
    (ha : ContinuousOn a (Ioi 0)) (hb : ContinuousOn b (Ioi 0))
    (h : ∀ w, 0 < w → ∀ z : Hy ℝ, z ⇢ w → Flash d φ (p z) (q z) (a w) (b w))
    (j : ℤ) :
    Flash d φ (Radial.moment j p) (Radial.moment j q) (Radial.moment j a)
      (∫ z in Ioi (0:ℝ), 2*(a z : ℂ)*b z * (z : ℂ)^j / z) := by
  obtain ⟨l, r, hl, hr, k⟩ := box hp hq
  have sub : uIcc l r ⊆ Ioi 0 := by
    rw [uIcc_of_le hr]; exact fun _ h => hl.trans_le h.1
  have ne : ∀ z ∈ uIcc l r, z ≠ 0 := fun _ hz => ne_of_gt (sub hz)
  have ne' : ∀ z ∈ uIcc l r, (z : ℂ) ≠ 0 := fun _ hz => Complex.ofReal_ne_zero.mpr (ne _ hz)
  have cont {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
      ContinuousOn (fun z => f z ^ 2 * z^j / z) (uIcc l r) :=
    (((hf.mono sub).pow 2).mul
      (continuousOn_id.zpow₀ j (fun _ hz => Or.inl (ne _ hz)))).div continuousOn_id ne
  have dc : ContinuousOn (fun z => 2*(a z : ℂ)*b z * (z : ℂ)^j / z) (uIcc l r) :=
    (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (ha.mono sub))).mul (hb.mono sub)).mul
        (Complex.continuous_ofReal.continuousOn.zpow₀ j (fun _ hz => Or.inl (ne' _ hz)))).div
          Complex.continuous_ofReal.continuousOn ne'
  have local_h (w) (hw : w ∈ uIcc l r) (z : Hy ℝ) (hz : z ⇢ w) :
      Flash d φ (p z ^ 2 * z^j / z) (q z ^ 2 * z^j / z) (a w ^ 2 * w^j / w)
        (2*(a w : ℂ)*b w * (w : ℂ)^j / w) := by
    have pow : z ^ j ⇢ w ^ j :=
      hz.map_nhds (continuousAt_id.zpow₀ j (Or.inl (ne _ hw)))
    simp only [div_eq_mul_inv]
    exact (((h w (sub hw) z hz).square.mul (.same pow)).mul (.same (hz.inv₀ (ne _ hw)))).amp
      (by push_cast; ring)
  have I := integral
    (filter_all _ => (cont ¡hp.cont).intervalIntegrable)
    (filter_all _ => (cont ¡hq.cont).intervalIntegrable)
    (cont ha) dc local_h
  -- Replacing interval by half-line costs nothing: the support box
  -- for p and q works for a; don't need it for b.
  have ka (z) (hz : z ∈ Ioi (0:ℝ) \ Ioc l r) : a z = 0 :=
    (h z hz.1 _ (.const z)).plus.unique
      ((Near.const 0).congr (filter_all _ => ((¡k) z hz).1.symm))
  refine (I.adjust (compact_integral hl hr ?_) (compact_integral hl hr ?_)).congr ?_ ?_
  · exact fun z hz => by simp [ka z hz]
  · exact fun z hz => by simp [ka z hz]
  · filter_upwards [k] with i hi
    exact compact_integral hl hr (fun z hz => by simp [(hi z hz).1])
  · filter_upwards [k] with i hi
    exact compact_integral hl hr (fun z hz => by simp [(hi z hz).2])

lemma Packed.congr (hp : Packed p) (h : Ev (p = q)) : Packed q :=
  ⟨filter_all _ => by rw [← ¡h]; exact ¡hp.cont, fun z hz hn => hp.bound z hz
    (filter_all _ => by rw [¡h]; exact ¡hn)⟩

end Flash

namespace Echo
variable [Fleet.API] (M : Echo) {t : ℝ}

/-- On any tried cord, compact support condition off the horizon,
by gas window properties. -/
lemma packed {p : Hy M.Path} {s : Hy ℝ} (m : M.scene.Mark p s M.a)
    (ht : t ∈ M.strip) (hn : t ≠ M.horizon) {y : Hy ℝ} (hy : y ⇢ t) :
    Flash.Packed (fun z => (M.cord p).drift.f s (y-M.seam) z / M.o) := by
  have h := M.x_lim m (hy.sub (.const M.seam))
  have hx := M.deck_near (M.x_gap ht) h
  constructor
  · filter_upwards [M.spun m.good, hx] with i g hx
    intro z hz
    exact (((g.arrival.smooth s (y-M.seam) z hx hz).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).div_const M.o).continuousWithinAt
  · intro z _ hg
    obtain ⟨hb, _, _, _, hz, _⟩ := (M.shadow m).support _ z hx (by
      filter_upwards [M.ready m.good, hg] with i g hg
      rw [g.fit_x]
      exact fun he => hg (by rw [he, zero_div]))
    exact ⟨hz.bS, (h.ibS (M.x_ne hn)).trans hb⟩

lemma packed_bg (ht : t ∈ M.strip) (hn : t ≠ M.horizon) {y : Hy ℝ} (hy : y ⇢ t) :
    Flash.Packed (M.r.f y) := by
  refine (M.packed (M.base.still_mark M.mem 0) ht hn hy).congr ?_
  filter_upwards [hy.ev (M.around ht)] with i hi
  funext z
  change (M.camp M.a).drift.f 0 (y-M.seam) z / M.o = _
  rw [← (M.camp_ready M.mem).fit_x, M.camp_x M.mem,
    M.camp_fit M.mem _ (show (M.S M.a).x (y-M.seam) ∈ M.deck.J from
      M.gap_deck (M.x_gap hi)), Shore.y_x]
  change M.o * M.r.f (y-M.seam+M.seam) z / M.o = _
  rw [sub_add_cancel, mul_div_cancel_left₀ _ M.o_pos.ne']

namespace Probe
variable {M} {e : M.Eff} {ζ : ℂ} (P : M.Probe e ζ)

section
variable [UIdx]

def A (s t : ℝ) : ℝ := 2 * P.l s t * P.p s t

/-- Squared radius times j-th moment. -/
def scaledMoment (j : ℤ) (s t : ℝ) : ℝ := P.rad s t ^ 2 * Radial.moment j (P.gas s t)

omit [Fleet.API] in
lemma scaledMoment_eq (j s t) :
    P.scaledMoment j s t = (P.b.triple s (t-M.seam)).1 ^ 2 *
      Radial.moment j (P.b.drift.f s (t-M.seam)) := by
  have hm : M.o^2 * Radial.moment j (P.gas s t) =
      Radial.moment j (P.b.drift.f s (t-M.seam)) := by
    unfold Radial.moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [← mul_div_assoc, ← mul_assoc, gas, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ M.o_pos.ne')]
  rw [scaledMoment, rad, mul_pow, mul_comm (M.o^2), mul_assoc, hm]
  rfl

def B (s t : ℝ) : ℝ := (1 - 2*P.A s t - P.scaledMoment 0 s t)/2

end

end Probe

def scaledMoment (j : ℤ) (t : ℝ) := M.r.R t ^ 2 * Radial.moment j (M.r.f t)

def slope (t : ℝ) := M.r.l t ^ 2 - M.r.D t

def B₀ (t : ℝ) := (1 - 2*M.r.A t - M.r.C t)/2

namespace Probe.Tick
variable {M} {e : M.Eff} {ζ : ℂ} {P : M.Probe e ζ} {s : Hy ℝ} {φ : ℂ} (τ : P.Tick s φ)
variable (ht : t ∈ M.strip) (hn : t ≠ M.horizon) {y : Hy ℝ} (hy : y ⇢ t)
include τ ht hn hy

/-- Off horizon, hence packed; limit of slopes via the gas variation. -/
lemma scaledMoment (j : ℤ) :
    Flash P.d φ (P.scaledMoment j s y) (M.scaledMoment j y) (M.scaledMoment j t)
      ((M.col e).moment M.r j t - 2*(M.col e).u t * M.scaledMoment j t) := by
  have k := Flash.moment (a := M.r.f t) (b := (M.col e).g t)
    (p := P.gas s y) (M.packed (P.mark s) ht hn hy)
    (M.packed_bg ht hn hy)
    (fun z hz => (((M.f_two ht hz).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    (fun z hz => (((M.low e ht).g z hz).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    (fun _ hz _ h => τ.raw_f ht hy hz h) j
  refine ((τ.raw_R ht hy).square.mul k).amp ?_
  rw [Column.moment, M.u_eq, Echo.scaledMoment]
  have ne := Complex.ofReal_ne_zero.mpr (M.frozen ht).R_pos.ne'
  push_cast
  exact algebra _ _ _ _ ne
where
  algebra (d r z j : ℂ) (h : r ≠ 0) :
      2*d*r*z+j*r^2 = r^2*j-2*-(d/r)*(r^2*z) := by field_simp; ring

lemma C : Flash P.d φ (P.scaledMoment 0 s y) (M.r.C y) (M.r.C t) ((M.col e).C M.r t) :=
  τ.scaledMoment ht hn hy 0

lemma D : Flash P.d φ (P.scaledMoment (-2) s y) (M.r.D y) (M.r.D t) ((M.col e).D M.r t) :=
  τ.scaledMoment ht hn hy (-2)

lemma U : Flash P.d φ (P.scaledMoment 2 s y) (M.r.U y) (M.r.U t) ((M.col e).U M.r t) :=
  τ.scaledMoment ht hn hy 2

omit hn in
lemma A : Flash P.d φ (P.A s y) (M.r.A y) (M.r.A t) ((M.col e).A M.r t) :=
  (((τ.raw_l ht hy).scale 2).mul (τ.raw_p ht hy)).amp (by rw [Column.A]; push_cast; ring)

lemma B : Flash P.d φ (P.B s y) (M.B₀ y) (M.B₀ t) ((M.col e).B M.r t) :=
  ((((Flash.const 1).sub ((τ.A ht hy).scale 2)).sub (τ.C ht hn hy)).div_const 2).amp
    (by rw [Column.B]; push_cast; ring)

lemma slope :
    Flash P.d φ (P.l s y ^ 2 - P.scaledMoment (-2) s y) (M.slope y) (M.slope t)
      (2*(M.r.l t : ℂ) * (M.col e).d t - (M.col e).D M.r t) :=
  ((τ.raw_l ht hy).square.sub (τ.D ht hn hy)).amp (by ring)

end Probe.Tick

/-! ## Radial rows -/

namespace Probe
variable {M} {e : M.Eff} {ζ : ℂ} (P : M.Probe e ζ)

section
variable [UIdx] (s y : ℝ)
omit [Fleet.API]

lemma C : P.b.pulse.C (s, y-M.seam) = P.scaledMoment 0 s y :=
  (P.b.pulse_C ..).trans (P.scaledMoment_eq ..).symm

lemma D : P.b.pulse.D (s, y-M.seam) = P.scaledMoment (-2) s y :=
  (P.b.pulse_D ..).trans (P.scaledMoment_eq ..).symm

lemma U : P.b.pulse.U (s, y-M.seam) = P.scaledMoment 2 s y :=
  (P.b.pulse_U ..).trans (P.scaledMoment_eq ..).symm

lemma radial (g : P.b.Spun M.n) (hy : P.X s y ∈ M.gap) (hn : P.X s y ≠ 0) :
    HasDerivAt (P.rad s) (-P.l s y * P.rad s y) y ∧
    HasDerivAt (P.l s) (P.l s y ^ 2 - P.scaledMoment (-2) s y) y ∧
    HasDerivAt (P.p s) (P.B s y) y := by
  have d := (g.d_triple hy hn).comp_sub_const y M.seam
  rw [P.C, P.D] at d
  refine ⟨?_, d.snd.fst, d.snd.snd⟩
  rw [rad, mul_left_comm]
  have k : HasDerivAt (fun r => P.b.pulse.R (s, r-M.seam))
      (-P.l s y * P.b.pulse.R (s, y-M.seam)) y := d.fst
  exact k.const_mul _

lemma update_eq (g : P.b.Spun M.n) :
    P.b.renew s (P.X s y) / P.b.h s = -2+3*P.A s y+3*P.scaledMoment 0 s y := by
  rw [X, g.renew_x, mul_div_cancel_left₀ _ (g.pos _).ne', P.C]; rfl

end

lemma ev_radial (ht : t ∈ M.strip) (hn : t ≠ M.horizon) {y : Hy ℝ} (hy : y ⇢ t) :
    Ev (HasDerivAt (P.rad 0) (-P.l 0 y * P.rad 0 y) y ∧
      HasDerivAt (P.l 0) (P.l 0 y ^ 2 - P.scaledMoment (-2) 0 y) y ∧
      HasDerivAt (P.p 0) (P.B 0 y) y) :=
  filter_all _ => P.radial _ _ ¡P.spun ¡(P.inside ht hy)
    ¡((P.X_lim hy).mem (compl_singleton_mem_nhds (M.x_ne hn)))

end Probe

variable (e : M.Eff)

section
variable (ht : t ∈ M.strip) (hn : t ≠ M.horizon)
include ht hn

lemma dd : HasDerivAt (M.col e).d
    (2*(M.r.l t : ℂ) * (M.col e).d t - (M.col e).D M.r t) t := by
  apply deriv_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (P.l 0) M.r.l
  · exact (M.around ht).mono fun y hy => (P.here.raw_l hy (.const y)).sec
  · intro y hy
    exact (P.here.slope ht hn hy).fires (P.ev_radial ht hn hy).right.left
      (filter_all _ => M.dl ¡(hy.ev (M.around ht)))

lemma dp : HasDerivAt (M.col e).p ((M.col e).B M.r t) t := by
  apply deriv_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (P.p 0) M.r.P
  · exact (M.around ht).mono fun y hy => (P.here.raw_p hy (.const y)).sec
  · intro y hy
    exact (P.here.B ht hn hy).fires (P.ev_radial ht hn hy).right.right
      (filter_all _ => (M.frozen ¡(hy.ev (M.around ht))).dP)

lemma du : HasDerivAt (M.col e).u ((M.col e).d t) t := by
  have d : HasDerivAt (fun y => M.dR y e)
      (-(M.col e).d t * M.r.R t + M.dR t e * ↑(-M.r.l t)) t := by
    apply deriv_phase
    intro ζ
    let P := M.lift e ζ
    apply deriv_sec P.d (P.rad 0) M.r.R
    · exact (M.around ht).mono fun y hy => (P.here.raw_R hy (.const y)).sec
    · intro y hy
      exact ((P.here.raw_l ht hy).neg.mul (P.here.raw_R ht hy)).fires
        (P.ev_radial ht hn hy).left (filter_all _ => (M.frozen ¡(hy.ev (M.around ht))).dR)
  have ne := Complex.ofReal_ne_zero.mpr (M.frozen ht).R_pos.ne'
  rw [show (M.col e).u = _ from funext (M.u_eq e)]
  convert! (d.div (M.frozen ht).dR.ofReal_comp ne).neg using 1
  push_cast
  field_simp
  ring

lemma rows (fix : M.update e = e.1) : (M.col e).Rows M.r t := by
  refine ⟨M.du e ht hn, M.deriv_v e ht, ?_, M.dd e ht hn, M.dp e ht hn⟩
  -- k′ variation computed two ways: differentiating w (gives dw),
  -- or varying RHS of k′ equation. Must agree: both are the variation
  -- from the bulk update, by renew_ky and by direct computation.
  convert! M.deriv_w e ht using 1
  apply phase_ext
  intro ζ
  let P := M.lift e ζ
  have h := P.here.renew_ky ht (.const _) fix
  have k := (((Flash.const (-2)).add ((P.here.A ht (.const _)).scale 3)).add
    ((P.here.C ht hn (.const _)).scale 3)).sec
  rw [Complex.ofReal_ofNat, zero_add] at k
  rw [(M.frozen ht).dk.deriv] at h
  exact k.unique (h.sec.congr (filter_all _ => by rw [P.update_eq _ _ ¡P.spun]))

end

/-! ## Seam balances -/

section
omit [Fleet.API]

lemma rest_R : M.r.P M.seam - 1 + M.r.q M.seam * M.r.l M.seam = 0 := by
  unfold Radial.P
  ring

lemma rest_l :
    M.r.k M.seam * M.r.l M.seam - M.B₀ M.seam - M.r.q M.seam * M.slope M.seam = 0 := by
  have g := M.frozen M.seam_strip
  have dl : HasDerivAt M.r.l (M.slope M.seam) M.seam := M.dl M.seam_strip
  have dP : HasDerivAt M.r.P (M.B₀ M.seam) M.seam := g.dP
  rw [dP.unique ((g.dq.mul dl).const_sub 1)]
  ring

lemma rest_p :
    -M.r.k M.seam * M.r.P M.seam - M.r.P M.seam ^ 2 + M.r.U M.seam / 4 -
      M.r.q M.seam * M.B₀ M.seam = 0 := by
  have c := (M.frozen M.seam_strip).constraint
  unfold B₀
  linear_combination -c

end

namespace Probe
variable {M e} {ζ : ℂ} (P : M.Probe e ζ)

section
variable [UIdx] (g : P.b.Spun M.n) (s : ℝ)
include g
omit [Fleet.API]

lemma seam_B : P.B s M.seam = P.b.port.B s := by
  rw [B, ← P.C, sub_self, g.seam_C, A, l_seam, p_seam]; rfl

lemma time_R : HasDerivAt (fun s => P.rad s M.seam)
    ((P.p s M.seam - 1 + P.Q s M.seam * P.l s M.seam) * P.rad s M.seam) s := by
  simp only [rad_seam, p_seam, Q_seam, l_seam]
  rw [mul_left_comm]
  exact (g.port.dR _).const_mul _

lemma time_l : HasDerivAt (fun s => P.l s M.seam)
    (P.K s M.seam * P.l s M.seam - P.B s M.seam -
      P.Q s M.seam * (P.l s M.seam ^ 2 - P.scaledMoment (-2) s M.seam)) s := by
  simp only [l_seam, K_seam, Q_seam]
  rw [seam_B P g, ← P.D, sub_self, g.seam_D]
  exact g.port.dl s

lemma time_p : HasDerivAt (fun s => P.p s M.seam)
    (-P.K s M.seam * P.p s M.seam - P.p s M.seam ^ 2 + P.scaledMoment 2 s M.seam/4 -
      P.Q s M.seam * P.B s M.seam) s := by
  simp only [p_seam, K_seam, Q_seam]
  rw [seam_B P g, ← P.U, sub_self, g.seam_U]
  exact g.port.dP s

end
end Probe

/-! Vary the seam ODE using the time-varying probes, row by row.
To check equality of two amplitudes:

* osc_phase: LHS would be from time differentiation of the
  oscillating response. Show RHS also gives that derivative.
* deriv_sec: that derivative comes from variation through
  the seam ODE (flash the differentiated traces, using that
  at the background the same equation holds with zero LHS).
-/

lemma bal_R :
    -M.lam * M.dR M.seam e =
      ((M.col e).p M.seam + ((M.col e).v M.seam * M.r.l M.seam +
        (M.col e).d M.seam * M.r.q M.seam)) * M.r.R M.seam := by
  apply osc_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (fun s => P.rad s M.seam) (fun _ => M.r.R M.seam)
  · exact .of_forall fun s => ((P.tick (.const s)).raw_R M.seam_strip (.const _)).sec
  intro s hs
  have τ := P.start hs
  have f := (((τ.raw_p M.seam_strip (.const _)).sub (.const 1)).add
    ((τ.raw_q M.seam_strip (.const _)).mul (τ.raw_l M.seam_strip (.const _)))).mul
      (τ.raw_R M.seam_strip (.const _))
  simp only [M.rest_R, zero_mul, sub_zero, Complex.ofReal_zero, mul_zero, add_zero] at f
  exact f.fires (filter_all _ => P.time_R ¡P.spun _) (filter_all _ => hasDerivAt_const ..)

lemma bal_l :
    -M.lam * (M.col e).d M.seam =
      (M.col e).w M.seam * M.r.l M.seam + (M.col e).d M.seam * M.r.k M.seam -
        (M.col e).B M.r M.seam -
        ((M.col e).v M.seam * deriv M.r.l M.seam + deriv (M.col e).d M.seam * M.r.q M.seam) := by
  apply osc_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (fun s => P.l s M.seam) (fun _ => M.r.l M.seam)
  · exact .of_forall fun s => ((P.tick (.const s)).raw_l M.seam_strip (.const _)).sec
  intro s hs
  have τ := P.start hs
  have f := (((τ.raw_k M.seam_strip (.const _)).mul (τ.raw_l M.seam_strip (.const _))).sub
    (τ.B M.seam_strip M.horizon_seam.ne' (.const _))).sub
    ((τ.raw_q M.seam_strip (.const _)).mul (τ.slope M.seam_strip M.horizon_seam.ne' (.const _)))
  simp only [M.rest_l] at f
  rw [(M.dl M.seam_strip).deriv, (M.dd e M.seam_strip M.horizon_seam.ne').deriv]
  exact f.fires (filter_all _ => P.time_l ¡P.spun _) (filter_all _ => hasDerivAt_const ..)

lemma bal_p :
    -M.lam * (M.col e).p M.seam =
      -(M.col e).w M.seam * M.r.P M.seam + (M.col e).p M.seam * -(M.r.k M.seam : ℂ) -
        2*(M.col e).p M.seam * M.r.P M.seam + (M.col e).U M.r M.seam/4 -
        ((M.col e).v M.seam * deriv M.r.P M.seam + (M.col e).B M.r M.seam * M.r.q M.seam) := by
  apply osc_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (fun s => P.p s M.seam) (fun _ => M.r.P M.seam)
  · exact .of_forall fun s => ((P.tick (.const s)).raw_p M.seam_strip (.const _)).sec
  intro s hs
  have τ := P.start hs
  have p := τ.raw_p M.seam_strip (.const _)
  have f := ((((τ.raw_k M.seam_strip (.const _)).neg.mul p).sub p.square).add
    ((τ.U M.seam_strip M.horizon_seam.ne' (.const _)).div_const 4)).sub
    ((τ.raw_q M.seam_strip (.const _)).mul (τ.B M.seam_strip M.horizon_seam.ne' (.const _)))
  simp only [M.rest_p, Complex.ofReal_neg, Complex.ofReal_ofNat] at f
  rw [(M.frozen M.seam_strip).dP.deriv]
  exact f.fires (filter_all _ => P.time_p ¡P.spun _) (filter_all _ => hasDerivAt_const ..)

lemma balances : (M.col e).Balances M.r M.lam M.seam := by
  constructor
  · rw [M.u_eq, mul_neg, ← mul_div_assoc, M.bal_R,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (M.frozen M.seam_strip).R_pos.ne')]
    ring
  · rw [M.bal_l]; ring
  · rw [M.bal_p]; ring

/-- Weak homogeneous column for linearized fixed-point responses. -/
theorem weak (fix : M.update e = e.1) :
    (M.col e).Weak M.r M.lam M.strip M.horizon M.seam where
  low _ ht := M.low e ht
  rows _ ht hn := M.rows e ht hn fix
  transport := M.transport e
  band _ ht _ hz := M.band e ht hz
  seam := M.balances e

/-! ## Vacuum pure kernel

With zero input perturbations at the seam, a homogeneous column
over vacuum must have vanishing metric perturbations. No
`Mode.Testing` needed here.
-/

omit [Fleet.API] in
lemma flat {f : ℝ → ℂ}
    (hc : ∀ t ∈ M.strip, ContinuousAt f t) (hs : f M.seam = 0)
    (hd : ∀ t ∈ M.strip, t ≠ M.horizon → HasDerivAt f 0 t) :
    ∀ t ∈ M.strip, f t = 0 := by
  have seg {x y} (hx : x ∈ M.strip) (hy : y ∈ M.strip) (h : x ≤ y)
      (ne : ∀ t ∈ Ioo x y, t ≠ M.horizon) : f y = f x := by
    have sub : Icc x y ⊆ M.strip := fun t ht => ⟨hx.1.trans_le ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
      (fun _ ht => (hc _ (sub ht)).continuousWithinAt)
      (fun t ht => hd t (sub (Ioo_subset_Icc_self ht)) (ne t ht))
      intervalIntegrable_const
    exact sub_eq_zero.mp (by simpa using e.symm)
  have hz := (seg M.horizon_strip M.seam_strip M.horizon_seam.le
    (fun _ ht => ht.1.ne')).symm.trans hs
  intro t ht
  rcases le_total M.horizon t with h | h
  · exact (seg M.horizon_strip ht h (fun _ hu => hu.1.ne')).trans hz
  · exact (seg ht M.horizon_strip h (fun _ hu => hu.2.ne)).symm.trans hz

omit [Fleet.API] in
lemma vacuum_vanish (vac : ¬ M.sh.p.Live) (g : Column)
    (h : g.Weak M.r M.lam M.strip M.horizon M.seam) (seam : g.Vanish M.seam) :
    ∀ t ∈ M.strip, g.Vanish t := by
  have f (t) (ht : t ∈ M.strip) (z) : M.r.f t z = 0 :=
    ((M.sh.valid.vacuum vac M.i).2.2 _ (M.strip_dom ht)).f z
  have D (t) (ht : t ∈ M.strip) : M.r.D t = 0 := by simp [Radial.D, Radial.moment, f t ht]
  have gD (t) (ht : t ∈ M.strip) : g.D M.r t = 0 := by
    simp [Column.D, Column.moment, D t ht, f t ht]
  have gC (t) (ht : t ∈ M.strip) : g.C M.r t = 0 := by
    simp [Column.C, Column.moment, Radial.C, Radial.moment, f t ht]
  rcases seam with ⟨su, sv, sw, sd, sp⟩
  -- Eliminate radially. Integrating factors R² and l²; M.flat handles the horizon.
  have zd : ∀ t ∈ M.strip, g.d t = 0 := by
    have z : ∀ t ∈ M.strip, g.d t * ((M.r.R t : ℂ)*M.r.R t) = 0 := by
      have c t ht := (M.frozen (t := t) ht).dR.continuousAt.ofReal
      apply M.flat
        (fun t ht => (h.low _ ht).d.mul ((c t ht).mul (c t ht)))
        (by simp [sd])
      intro t ht hn
      have d := (M.frozen ht).dR.ofReal_comp
      convert! (h.rows t ht hn).dd.mul (d.fun_mul d) using 1
      rw [gD t ht]; push_cast; ring
    intro t ht
    have ne := Complex.ofReal_ne_zero.mpr (M.frozen ht).R_pos.ne'
    exact (mul_eq_zero.mp (z t ht)).resolve_right (mul_ne_zero ne ne)
  have zp : ∀ t ∈ M.strip, g.p t = 0 := by
    have z : ∀ t ∈ M.strip, g.p t * ((M.r.l t : ℂ)*M.r.l t) = 0 := by
      have c t ht := (M.dl (t := t) ht).continuousAt.ofReal
      apply M.flat
        (fun t ht => (h.low _ ht).p.mul ((c t ht).mul (c t ht)))
        (by simp [sp])
      intro t ht hn
      have d := (M.dl ht).ofReal_comp
      convert! (h.rows t ht hn).dp.mul (d.fun_mul d) using 1
      rw [Column.B, Column.A, zd t ht, D t ht, gC t ht]
      push_cast
      ring
    intro t ht
    have ne := Complex.ofReal_ne_zero.mpr (M.frozen ht).l_pos.ne'
    exact (mul_eq_zero.mp (z t ht)).resolve_right (mul_ne_zero ne ne)
  have zw : ∀ t ∈ M.strip, g.w t = 0 := by
    apply M.flat (fun t ht => (h.low t ht).w.continuousAt) sw
    intro t ht hn
    simpa [Column.A, zd t ht, zp t ht, gC t ht] using (h.rows t ht hn).dw
  have zv := M.flat (fun t ht => (h.low t ht).v.continuousAt) sv
    (fun t ht hn => by simpa [zw t ht] using (h.rows t ht hn).dv)
  have zu := M.flat (fun t ht => (h.low t ht).u) su
    (fun t ht hn => by simpa [zd t ht] using (h.rows t ht hn).du)
  exact fun t ht => ⟨zu t ht, zv t ht, zw t ht, zd t ht, zp t ht⟩

lemma vacuum_pure (vac : ¬ M.sh.p.Live) (x : M.Leaf) (fix : M.update (x, 0) = x) : x = 0 :=
  (M.detect (x, 0) (M.vacuum_vanish vac _ (M.weak (x, 0) fix) (M.pure_seam (x, 0) rfl))).1

end Echo

/-! ## Paired rank -/

/-! ### Compact readout -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {a b : ℝ} (A : ℝ → E →L[ℂ] F)
  (h : ∀ x, ContDiffOn ℝ 1 (fun t => A t x) (Icc a b))
include h

lemma strong_lip :
    ∃ C, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x, ‖x‖ ≤ 1 →
      ‖A s x - A t x‖ ≤ C * dist s t := by
  let S := {z : ℝ × ℝ // z.1 ∈ Icc a b ∧ z.2 ∈ Icc a b ∧ z.1 ≠ z.2}
  let B (z : S) := (dist z.val.1 z.val.2 : ℂ)⁻¹ • (A z.val.1 - A z.val.2)
  have iff (z : S) (x) (C) : ‖B z x‖ ≤ C ↔
      ‖A z.val.1 x - A z.val.2 x‖ ≤ C * dist z.val.1 z.val.2 := by
    simp only [B, smul_apply, sub_apply, norm_smul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    rw [← div_eq_inv_mul, div_le_iff₀ (dist_pos.mpr z.property.2.2)]
  have k (x) : ∃ C, ∀ z, ‖B z x‖ ≤ C := by
    obtain ⟨K, hk⟩ := (h x).exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
    refine ⟨K, fun z => (iff ..).mpr ?_⟩
    rw [← dist_eq_norm]
    exact hk.dist_le_mul _ z.property.1 _ z.property.2.1
  obtain ⟨C, hC⟩ := banach_steinhaus k
  refine ⟨C, fun s hs t ht x hx => ?_⟩
  by_cases e : s = t
  · simp [e]
  · let z : S := ⟨(s, t), hs, ht, e⟩
    exact (iff z x C).mp (((B z).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (hC z)))

variable [ProperSpace F]

lemma collect_compact (hab : a ≤ b) (U : E →L[ℂ] ℂ) :
    ∃ L : E →L[ℂ] C(Icc a b, F) × ℂ, IsCompactOperator L ∧
      (∀ x t, (L x).1 t = A t x) ∧ (∀ x, (L x).2 = U x) := by
  let R : E →ₗ[ℂ] C(Icc a b, F) :=
    { toFun := fun x => ⟨_, (h x).continuousOn.domRestrict⟩
      map_add' := fun x y => ContinuousMap.ext fun t => map_add (A t) x y
      map_smul' := fun z x => ContinuousMap.ext fun t => map_smul (A t) z x }
  let L := R.prod U.toLinearMap
  suffices hc : IsCompactOperator L from
    ⟨⟨L, hc.continuous⟩, hc, fun _ _ => rfl, fun _ => rfl⟩
  let S : Set E := {x | ‖x‖ ≤ 1}
  have hs : S ∈ 𝓝 (0:E) :=
    (continuous_norm.continuousAt).eventually (ge_mem_nhds (by simp))
  refine ⟨closure (L '' S), compact_shadow L (fun _ _ => .const _) ?_,
    mem_of_superset hs (fun x hx => subset_closure (mem_image_of_mem _ hx))⟩
  intro x hx
  have lim {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [ProperSpace G]
      (m : E →L[ℂ] G) : ∃ v, m x ⇢ v := by
    apply Bound.nearV
    exact (Near.const ‖m‖).bS.transV (filter_all _ =>
      (m.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ¡hx))
  have : Nonempty (Icc a b) := ⟨a, left_mem_Icc.mpr hab⟩
  have curve : ∃ f, R x ⇢ f := by
    obtain ⟨K, hK⟩ := strong_lip A h
    apply shadowC
    intro t
    obtain ⟨v, hv⟩ := lim (A t)
    refine ⟨v, fun s hs => hv.of_diffV ?_⟩
    have d : K * dist s t ⇢ 0 := by
      simpa only [dist_self, mul_zero] using (Near.const K).mul (hs.dist (.const t))
    exact d.squeezeV (filter_all _ => hK s s.property t t.property x ¡hx)
  obtain ⟨f, hf⟩ := curve
  obtain ⟨v, hv⟩ := lim U
  exact ⟨_, hf.prodMk hv⟩

end

lemma slots_complete (r : Radial) (m : ℝ) :
    CompleteSpace ↥(Mode.slots r m) := by
  refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
  open scoped BoundedContinuousFunction in
  change IsClosed {b : ℝ →ᵇ ℂ | ∀ z, r.f m z = 0 → b z = 0}
  simp_rw [ofPred_forall]
  exact isClosed_iInter (fun z => isClosed_iInter (fun _ => isClosed_eq
    (continuous_eval_const _) continuous_const))

namespace Echo
variable (M : Echo)

def setup (l : M.sh.p.Live) : Mode.Setup where
  p := M.sh.p
  i := M.i
  lam := M.lam
  lo := M.lo
  hi := M.hi
  valid := M.sh.valid
  live := l
  right := M.right
  lo_lt := M.lo_lt
  m_lt := M.seam_strip.2
  hi_le := M.hi_lt.le

lemma seam_lower : -4 < M.seam :=
  lt_trans (lt_trans (by norm_num) (M.sh.valid.c_lower M.i)) M.horizon_seam

lemma readout :
    ∃ L : M.Eff →L[ℂ] C(Icc (-4) M.seam, ℂ × ℂ) × ℂ, IsCompactOperator L ∧
      (∀ e t, (L e).1 t = ((M.col e).v t, (M.col e).w t)) ∧
      (∀ e, (L e).2 = (M.col e).u (-4)) := by
  let := slots_complete (M.mode.shore.p.rad M.mode.i) M.mode.shore.m
  refine collect_compact (fun t => (M.v t).prod (M.w t)) ?_ M.seam_lower.le (M.u (-4))
  intro e t ht
  have h : t ∈ M.strip := ⟨M.lo_lt.trans_le ht.1, ht.2.trans_lt M.seam_strip.2⟩
  exact ((M.v_one e h).prodMk (M.w_one e h)).contDiffWithinAt

lemma dense : Dense (M.gate.range : Set M.mode.Ctrl) := by
  have sur : Function.Surjective (Prod.snd : M.Eff → M.mode.Ctrl) := fun u => ⟨(0, u), rfl⟩
  have h := sur.denseRange.comp
    M.display.dense continuous_snd
  exact h.mono (by rintro _ ⟨z, rfl⟩; exact ⟨z.1, rfl⟩)

/-! ### One-side rank -/

def Pass := M.test (M.sh.p.half M.i) 0 M.lam

lemma fredholm {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) (hc : IsCompactOperator T)
    (hp : ∀ x, T x = x → x = 0) :
    ∀ y, ∃ x, x - T x = y := by
  rcases hc.hasEigenvalue_or_mem_resolventSet one_ne_zero with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact (hx.2 (hp x (hx.apply_eq_smul.trans (one_smul ..)))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at h
    exact h.2

variable [Fleet.API] [Mode.Testing]

/-- Pure rank upon passing test; unconditional rank with controls. -/
theorem rank :
    (M.Pass → ∀ y, ∃ x, x - M.update (x, 0) = y) ∧
    (∀ y, ∃ c x, x - M.update (x, M.gate c) = y) := by
  by_cases l : M.sh.p.Live
  · obtain ⟨L, c, int, ctr⟩ := M.readout
    let R : Mode.Rig (M.setup l) M.Leaf :=
      { update := M.update
        readout := L
        compact := M.compact_update
        compact_readout := c
        response := fun x u f => ⟨_, M.weak (x, u) f, M.injected (x, u), int _, ctr _,
          M.pure_seam (x, u), M.detect (x, u)⟩ }
    have h := Mode.Testing.rank R
    constructor
    · intro pass
      exact h.pure (M.trip.columns _ M.sh.valid l _ _ M.right pass)
    · intro y
      obtain ⟨_, ⟨z, rfl⟩, h'⟩ := h.controlled _ M.dense y
      exact ⟨z, h'⟩
  · have h := fredholm (M.update.comp (ContinuousLinearMap.inl ..))
      M.compact_update (M.vacuum_pure l)
    exact ⟨fun _ => h, fun y => ⟨0, by rw [map_zero]; exact h y⟩⟩

lemma full (h : M.Pass) (y : M.Leaf) (c : Frame.XC) :
    ∃ x, x - M.update (x, M.gate c) = y := by
  obtain ⟨x, hx⟩ := M.rank.1 h (y + M.update (0, M.gate c))
  refine ⟨x, ?_⟩
  rw [show (x, M.gate c) = (x, 0)+(0, M.gate c) from Prod.ext (add_zero _).symm
    (zero_add _).symm, map_add, ← sub_sub, hx, add_sub_cancel_right]

def action : M.Z →ₗ[ℂ] M.Leaf := M.update.toLinearMap.comp M.π

omit [Mode.Testing]

lemma match_action {p p' : Hy M.Path} {s d : Hy ℝ} (hp : M.scene.good p)
    (hp' : M.scene.Mark p' s M.a) (hd : Ev (0 < d)) (he : d ≺ 1) (hc : Cost M.c p p' s d)
    {z : M.Z} (w : Window (fun t => sec d (p t) (p' t)) s
      (fun t => M.oscRead (osc M.lam t • z))) :
    sec d (M.toStern.page p s) (M.toStern.page p' s) ⇢ M.toFrame.page.rp (M.action z) :=
  Base.match_test M.raw_glows_page.plays hp hp' hd he hc w
    (M.bench.shape M.c_pos z) (M.reads_update.here z)

end Echo

/-! ### Pairing -/

structure Duet extends Boat where
  a : ℝ
  lam : ℂ
  mem : a ∈ span
  right : 0 ≤ lam.re

namespace Duet
variable (P : Duet)

def echo (i : Bool) : Echo := ⟨P.side i, P.a, P.lam, P.mem, P.right⟩

def act : P.Z →ₗ[ℂ] P.YC :=
  (P.echo false).action.prod (P.echo true).action

def residual : P.Z →ₗ[ℂ] P.YC :=
  LinearMap.snd .. - P.act

lemma pass (test : P.lam.re = 0 ∨ P.a = 1) :
    ∃ i, (P.echo i).Pass := by
  change ∃ i, P.test ((P.G (P.ξ P.a)).half i) 0 P.lam
  rcases test with h | h
  · obtain ⟨i, hi⟩ := P.trip.stair.radial (P.ξ P.a)
    exact ⟨i, hi _ h⟩
  rw [h, P.trip.late _ le_rfl]
  split
  · exact ⟨false, P.trip.stair.start _ _ _ P.right⟩
  · obtain ⟨i, hi⟩ := P.trip.anchor.right _ P.right
    exact ⟨i, hi _⟩

lemma rank [Mode.Testing] [Fleet.API] (test : P.lam.re = 0 ∨ P.a = 1) :
    Function.Surjective P.residual := by
  intro y
  obtain ⟨i, h⟩ := P.pass test
  cases i with
  | false =>
    obtain ⟨c, t, ht⟩ := (P.echo true).rank.2 y.2
    obtain ⟨s, hs⟩ := (P.echo false).full h y.1 c
    exact ⟨(c, s, t), Prod.ext hs ht⟩
  | true =>
    obtain ⟨c, s, hs⟩ := (P.echo false).rank.2 y.1
    obtain ⟨t, ht⟩ := (P.echo true).full h y.2 c
    exact ⟨(c, s, t), Prod.ext hs ht⟩

/-- Real presentation of the symbol for pacing. -/
def sym : ((Frame.X × P.Y) × (Frame.X × P.Y)) →ₗ[ℝ] P.Y × P.Y :=
  P.book.equiv.toLinearMap.comp ((P.residual.restrictScalars ℝ).comp
    P.view.equiv.symm.toLinearMap)

lemma sym_surj [Mode.Testing] [Fleet.API] (test : P.lam.re = 0 ∨ P.a = 1) :
    Function.Surjective P.sym :=
  P.book.equiv.surjective.comp ((P.rank test).comp P.view.equiv.symm.surjective)

lemma sym_wave (x z) : wave P.lam (P.sym x) z 0 =
    P.book.rp (P.residual (z • P.view.join x)) := by
  rw [map_smul P.residual]
  have k := P.book.wave_read P.lam (P.residual (P.view.join x)) z 0
  rw [osc_zero, mul_one] at k
  exact k

lemma wave {p p' : Hy P.Path} {s d : Hy ℝ}
    (eq : Ev (∀ t, (p t).1 = (p' t).1)) {x z}
    (w : Window (fun t => sec d (p t).2 (p' t).2) s (wave P.lam x z)) :
    Window (fun t => sec d (p t) (p' t)) s
      (fun t => P.oscRead (osc P.lam t • z • P.view.join x)) := by
  intro t r hr
  have h : sec d (p (s+r)).1 (p' (s+r)).1 ⇢ 0 := (Near.const _).congr
    (filter_all _ => by rw [¡eq, sec, sub_self, smul_zero])
  have k := w t r hr
  have e : Pace.wave P.lam x z t = P.view.rp (osc P.lam t • z • P.view.join x) := by
    rw [smul_smul, mul_comm, P.view.smul_read, P.view.rp_join, P.view.ip_join]
    rfl
  rw [e] at k
  exact h.prodMk k

lemma symbol [Fleet.API] : P.model.Symbol P.c P.a P.lam P.sym := by
  intro p p' hp hp' eq s d hd he mark hc x z w
  let v := z • P.view.join x
  have hw := P.wave eq w
  have inp : sec d (p s).2.2 (p' s).2.2 ⇢ P.book.rp v.2 := by
    have k := hw 0 0 (.const _)
    simp only [add_zero, osc_zero, one_smul] at k
    exact k.snd.snd
  have out : sec d (P.model.update p s) (P.model.update p' s) ⇢
      P.book.rp (P.act v) := by
    have k i := (P.echo i).match_action (P.good hp) ⟨P.good hp', P.mem, mark⟩ hd he hc hw
    exact (k false).prodMk (k true)
  rw [P.sym_wave]
  change _ ⇢ P.book.rp (v.2 - P.act v)
  rw [map_sub]
  apply (inp.sub out).congr
  exact filter_all _ => by
    simp only [sec, Model.residual]
    rw [← smul_sub, sub_sub_sub_comm]

end Duet

public theorem Boat.modes [Mode.Testing] [Fleet.API] (B : Boat) : B.Modes :=
  fun a ha lam h test =>
    let P : Duet := ⟨B, a, lam, ha, h⟩
    ⟨P.sym, P.symbol, P.sym_surj test⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
