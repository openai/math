module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.TailAPI
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Endpoint cone test

Separating displacement at a zero-energy endpoint with half-delay d. We work
in the shape variables (q,v), near (0,e). At an exceptional endpoint we apply
the test also in backward time.

Here we give the statement; actual proof in `Gate.Cone`. Then we construct
the unstable signal for the cone proof, after a general exit lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Filter
open scoped Topology

variable (m : Wedge)

def slope (d : ℝ) : ℝ := 3 * d / (2 * m.bStar)

/-- Signed jump. Negative side leads to escape at D (in a cone). -/
def jump (e d : ℝ) (x : ℝ × ℝ) : ℝ :=
  e * ((x.2 - e) + slope m d * x.1)

/-- Hyperbolic, and fast compared to the energy. -/
structure Fast (D : Wall) (K : ℝ) (z : State) : Prop where
  hyper : m.Hyper D z
  gt : K * |z.q| < m.speed D 1 z ^ 2

structure SplitAt (D M : Wall) (e d ε K t : ℝ) (x : ℝ × ℝ) : Prop where
  cutoff : ¬ m.Contact D.other (m.flow (m.launch M x.1 x.2) t)
  left : jump m e d x < -(ε * |x.1|) →
    m.Direct D (m.launch M x.1 x.2) t ∧ Fast m D K (m.launch M x.1 x.2)
  right : ε * |x.1| < jump m e d x →
    ¬ m.Clear D (m.launch M x.1 x.2) t

/-- With an arbitrarily late cut time, neighboring launches on sectors of
negative resp. positive jump see direct hyperbolic success resp. at least one
further contact with the other wall. The sectors leave out a narrow
double cone around the line of zero jump. -/
def ConeLaw (D M : Wall) : Prop :=
  ∀ {e d : ℝ}, e ≠ 0 → m.Approach D (m.launch M 0 e) d →
    ∀ {ε : ℝ}, 0 < ε → ∀ K t₀, ∃ t, t₀ < t ∧
      ∀ᶠ x in 𝓝 (0, e), SplitAt m D M e d ε K t x

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

end  -- noncomputable
end  -- public

/-!
# Elementary saddle exit lemma

Iteration in coordinates (q,a,b). Stable and unstable manifolds already
straightened. The conclusion propagates a property known to hold around
the positive strong-unstable branch, back to a cone where a dominates q.
Likewise for the negative side.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Expansion

open Filter Set
open scoped Topology

public abbrev Coord := ℝ × ℝ × ℝ

public structure Saddle (f : Coord → Coord) (L U : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 f 0
  weak : ∀ᶠ x in 𝓝 0, (f x).1 = 4 * x.1
  stable : ∀ᶠ b in 𝓝 0, f (0, 0, b) = (0, 0, U * b)
  unstable : ∀ᶠ qa in 𝓝 ((0 : ℝ), (0 : ℝ)), f (qa.1, qa.2, 0) = (4 * qa.1, L * qa.2, 0)
  contraction : |U| < 1
  expansion : 4 < L

private theorem mixed {f : Coord → Coord} (hf : ContDiffAt ℝ 1 f 0) (hz : f 0 = 0)
    {u v : Coord → Coord} (hu : Tendsto u (𝓝 0) (𝓝 0)) (hv : Tendsto v (𝓝 0) (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 0, ‖f (u x + v x) - f (u x) - f (v x)‖ ≤ c * ‖v x‖ := by
  have e := (hf.hasStrictFDerivAt one_ne_zero).isLittleO.bound (half_pos hc)
  have h := hu.add hv
  rw [zero_add] at h
  filter_upwards [(h.prodMk_nhds hu).eventually e, (hv.prodMk_nhds tendsto_const_nhds).eventually e]
    with x a b
  simp only [add_sub_cancel_left, hz, sub_zero] at a b
  rw [← sub_sub_sub_cancel_right _ _ (fderiv ℝ f 0 (v x))]
  exact (norm_sub_le ..).trans ((add_le_add a b).trans_eq (by rw [← add_mul, add_halves]))

variable {f : Coord → Coord} {L U : ℝ}

private theorem estimate (h : Saddle f L U) :
    ∀ᶠ x in 𝓝 0, |x.1| ≤ |x.2.1| →
      |(f x).2.1 - L * x.2.1| ≤ (L - 4) * |x.2.1| ∧ |(f x).2.2| ≤ |x.2.2| := by
  have hz : f 0 = 0 := h.stable.self_of_nhds.trans (by rw [mul_zero]; rfl)
  have hu : Tendsto (fun x : Coord => (x.1, x.2.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk_nhds (continuous_snd.fst.continuousAt.prodMk_nhds tendsto_const_nhds)
  have hv : Tendsto (fun x : Coord => ((0 : ℝ), (0 : ℝ), x.2.2)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuous_snd.snd.continuousAt)
  have qa : Tendsto (fun x : Coord => (x.1, x.2.1)) (𝓝 0) (𝓝 (0, 0)) :=
    continuousAt_fst.prodMk_nhds continuous_snd.fst.continuousAt
  have bt := (@continuous_snd ℝ (ℝ × ℝ) _ _).snd
  filter_upwards [mixed h.smooth hz hu hv (sub_pos.mpr h.contraction),
    mixed h.smooth hz hv hu (sub_pos.mpr h.expansion),
    qa.eventually h.unstable, (bt.continuousAt (x := 0)).eventually h.stable]
    with ⟨q, a, b⟩ eb ea hu hv (hqa : |q| ≤ |a|)
  simp only [Prod.mk_add_mk, zero_add, add_zero] at ea eb
  rw [hu, hv] at ea eb
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_zero,
    sub_zero, max_le_iff, max_eq_left (abs_nonneg a), max_eq_right hqa,
    max_eq_right (abs_nonneg b)] at ea eb
  refine ⟨ea.2.1, ?_⟩
  dsimp only
  est [eb.2.2, abs_mul U b]

/-- Find a small exit strip, d/L ≤ σa ≤ d, where the desired property holds. -/
private theorem strip {P : Coord → Prop} {σ r : ℝ} (hs : σ = 1 ∨ σ = -1)
    (axis : ∀ᶠ a in 𝓝 0, 0 < σ * a → ∀ᶠ x in 𝓝 (0, a, 0), P x)
    (rp : 0 < r) (lp : 0 < L) :
    ∃ d ∈ Ioo 0 r, ∃ b > 0, ∀ x : Coord,
      σ * x.2.1 ∈ Icc (d / L) d → |x.1| < b → |x.2.2| < b → P x := by
  have sq (a) : σ * (σ * a) = a := by rcases hs with rfl | rfl <;> simp
  obtain ⟨R, Rp, onAxis⟩ := Metric.mem_nhds_iff.mp axis
  obtain ⟨d, dp, dd⟩ := exists_between (lt_min rp Rp)
  obtain ⟨dr, dR⟩ := lt_min_iff.mp dd
  have near : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ a ∈ Icc (d / L) d, P (x.1, σ * a, x.2) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro a ha
    have ap := (div_pos dp lp).trans_le ha.1
    have inBall : σ * a ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      rcases hs with rfl | rfl <;> est [ha.2, ap, dR]
    have c : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, σ * p.2, p.1.2)) :=
      continuous_fst.fst.prodMk ((continuous_const.mul continuous_snd).prodMk continuous_fst.snd)
    exact c.continuousAt.eventually (onAxis inBall (by rw [sq]; exact ap))
  obtain ⟨b, bp, h⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨d, ⟨dp, dr⟩, b, bp, fun x hx hq hb => ?_⟩
  have ball : (x.1, x.2.2) ∈ Metric.ball 0 b := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt hq hb
  simpa only [sq] using h ball (σ * x.2.1) hx

/-- Propagate back to a cone by growing σa until it hits the strip. -/
public theorem Saddle.spread (h : Saddle f L U)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) {P : Coord → Prop}
    (axis : ∀ᶠ a in 𝓝 0, 0 < σ * a → ∀ᶠ x in 𝓝 (0, a, 0), P x)
    (back : ∀ᶠ x in 𝓝 0, P (f x) → P x) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ x in 𝓝 0,
      0 < σ * x.2.1 → |x.1| ≤ k * (σ * x.2.1) → P x := by
  let A (x : Coord) := σ * x.2.1
  have abs (x) (hx : 0 < A x) : |x.2.1| = A x := by
    unfold A at *
    rcases hs with rfl | rfl <;> est [hx]
  have step : ∀ᶠ x in 𝓝 0, 0 < A x → |x.1| ≤ A x →
      (4 * A x ≤ A (f x) ∧ A (f x) ≤ 2 * L * A x) ∧ |(f x).2.2| ≤ |x.2.2| := by
    filter_upwards [estimate h] with x e pos cone
    obtain ⟨ea, eb⟩ := e ((abs x pos).symm ▸ cone)
    rw [abs x pos] at ea
    refine ⟨?_, eb⟩
    dsimp only [A] at ea pos ⊢
    rcases hs with rfl | rfl <;> constructor <;> est [ea, pos]
  obtain ⟨r, rp, sub⟩ := Metric.mem_nhds_iff.mp ((step.and back).and h.weak)
  have lpos : 0 < 2 * L := by est [h.expansion]
  obtain ⟨d, ⟨dp, dr⟩, b, bp, strip⟩ := strip hs axis rp lpos
  obtain ⟨k, kp, k1, kd⟩ : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ k * d < b := by
    obtain ⟨k, kp, ku⟩ := exists_between (lt_min one_pos (div_pos bp dp))
    exact ⟨k, kp, (lt_min_iff.mp ku).1, (lt_div_iff₀ dp).mp (lt_min_iff.mp ku).2⟩
  have go (n : ℕ) (x) (xp : 0 < A x) (xd : A x ≤ d)
      (xb : |x.2.2| < min d b) (cone : |x.1| ≤ k * A x)
      (xn : d < 4 ^ n * A x) : P x := by
    induction n generalizing x with
    | zero => rw [pow_zero, one_mul] at xn; exact False.elim (xn.not_ge xd)
    | succ n ih =>
      rcases le_or_gt (d / (2 * L)) (A x) with ha | ha
      · exact strip x ⟨ha, xd⟩
          (cone.trans_lt ((mul_le_mul_of_nonneg_left xd kp.le).trans_lt kd))
          (lt_min_iff.mp xb).2
      · have weak := cone.trans (mul_le_of_le_one_left xp.le k1.le)
        have xm : x ∈ Metric.ball 0 r := by
          rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
          exact max_lt (weak.trans_lt (xd.trans_lt dr)) (max_lt
            ((abs x xp).trans_lt (xd.trans_lt dr)) ((lt_min_iff.mp xb).1.trans dr))
        obtain ⟨⟨hs, hback⟩, hw⟩ := sub xm
        obtain ⟨⟨low, high⟩, bound⟩ := hs xp weak
        refine hback (ih _ (by est [xp, low])
          (high.trans ((lt_div_iff₀' lpos).mp ha).le) (bound.trans_lt xb) ?_ ?_)
        · rw [hw, abs_mul]
          est [cone, kp, low]
        · rw [pow_succ, mul_assoc] at xn
          exact xn.trans_le (mul_le_mul_of_nonneg_left low (pow_nonneg (by norm_num) _))
  have ea : Continuous A := continuous_const.mul continuous_snd.fst
  have az : A 0 < d := (mul_zero _).trans_lt dp
  have bz : |(0 : Coord).2.2| < min d b := (abs_zero).trans_lt (lt_min dp bp)
  refine ⟨k, kp, ?_⟩
  filter_upwards [ea.continuousAt.eventually (gt_mem_nhds az),
    continuous_snd.snd.abs.continuousAt.eventually (gt_mem_nhds bz)] with x xd xb xp cone
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d / A x) (show (1 : ℝ) < 4 by norm_num)
  exact go n x xp xd.le xb cone ((div_lt_iff₀ xp).mp hn)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Expansion

/-!
# Unstable signal near Euler

Coordinates `(q,a,b)` near the positive Euler point. On `b = 0`, `a` is
the 'near' ejection parameter; on `(q,a) = (0,0)`, `b` is the 'far' one in
reverse time. For the map doubling R (square-root of radius), both these
axes evolve exactly by scaling. Thus a sufficiently narrow cone where a
dominates q, however small a, guarantees exit close to a zero-energy
ejection. That gives direct escape to the appropriate wall.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Filter Set
open scoped ContDiff Topology
open Expansion (Coord)

@[expose] public section

/-- Coordinates valid near Euler. -/
def raw (m : Wedge) (z : State) : Coord := (z.q, z.theta, m.w z)

def center (m : Wedge) : Coord := (0, m.theta .A, 0)

/-- Very successful. -/
structure Release (m : Wedge) (D : Wall) (K : ℝ) (z : State) (t : ℝ) : Prop where
  direct : m.Direct D z t
  fast : Fast m D K z

/-- A coordinate A in which a narrow cone gives successful exit.
We will detect membership in the cone via first variation at constant
angle; hence the importance of dependence on the last coordinate (w). -/
structure Signal (m : Wedge) (A : Coord → ℝ) : Prop where
  analytic : AnalyticAt ℝ A (center m)
  response : fderiv ℝ A (center m) (0, 0, 1) < 0
  exit (D : Wall) (K : ℝ) : ∃ k, 0 < k ∧ ∀ᶠ z in 𝓝 (m.euler 1),
    m.Valid z → 0 < D.sgn * A (raw m z) → |z.q| ≤ k * (D.sgn * A (raw m z)) →
    Release m D K z 0

variable {m : Wedge}

theorem raw_euler (m : Wedge) : raw m (m.euler 1) = center m := by
  rw [raw, m.w_euler]; rfl

theorem analytic_raw (hm : m.Pos) {z} (hi : m.Interior z) : AnalyticAt ℝ (raw m) z := by
  unfold raw
  cd [z.analyticAt_q, z.analyticAt_theta, hm.analyticAt_w hi]

theorem raw_tendsto (hm : m.Pos) : Tendsto (raw m) (𝓝 (m.euler 1)) (𝓝 (center m)) := by
  rw [← raw_euler]
  exact (analytic_raw hm (hm.interior_euler 1)).continuousAt

theorem Release.back (tail : TailSpec) {z D K t} (hz : m.Valid z)
    (h : Release m D K (m.flow z t) 0) {s}
    (hi : ∀ u ∈ Icc s t, m.Interior (m.flow z u)) :
    Release m D K z s := by
  have hh := (tail.hyper_flow hz D t).mp h.fast.hyper
  have d := (hz.direct_flow D _ _).mp h.direct
  rw [add_zero] at d
  refine ⟨tail.direct hz hh.escape ?_, hh, ?_⟩
  · intro u hu
    rcases le_or_gt u t with a | a
    · exact (hi u ⟨hu.le, a⟩).not_contact _
    · exact d.clear _ a
  · rw [← tail.speed_flow hz hh.escape one_pos t, one_mul, m.speed_eq, div_pow,
      lt_div_iff₀ (sq_pos_of_pos (m.R_pos z t)), mul_assoc, ← abs_of_nonneg (sq_nonneg (m.R z t)),
      ← abs_mul, ← hz.q_flow t]
    exact h.fast.gt

end

namespace Signal

variable {m : Wedge}

/-! First take (q,θ,w) as coordinates; fill in v via energy.
Then axes along the ejections; we invert and see that a responds to w
with negative sign. -/

private def rad (m : Wedge) (x : Coord) := (m.V x.2.1 + x.1) / m.star - x.2.2 ^ 2
private def fill (m : Wedge) (x : Coord) : State :=
  (x.1, x.2.1, √(rad m x), m.reg x.2.1 * x.2.2)

private theorem rad_one (hm : m.Pos) : rad m (center m) = 1 := by
  dsimp only [rad, center]
  rw [← Wedge.star]
  vector [hm.star_pos]

private theorem ana_rad (hm : m.Pos) : AnalyticAt ℝ (rad m) (center m) := by
  unfold rad
  cd [hm.analyticAt_V (hm.theta_mem .A)]
  rfl

private theorem ana_fill (hm : m.Pos) : AnalyticAt ℝ (fill m) (center m) := by
  unfold fill
  have h : AnalyticAt ℝ Real.sqrt (rad m (center m)) :=
    (Real.contDiffAt_sqrt (by rw [rad_one hm]; exact one_ne_zero)).analyticAt
  cd [h, ana_rad hm, hm.analyticAt_reg (m.theta .A)]
  rfl

private theorem fill_raw {z} (hz : m.Valid z) (hi : m.Interior z) (hv : 0 < z.v) :
    fill m (raw m z) = z := by
  have e : rad m (raw m z) = z.v ^ 2 := by
    dsimp only [rad, raw]
    rw [← hz.energy hi, add_sub_cancel_right]
  rw [fill, e, Real.sqrt_sq hv.le]
  exact State.ext rfl rfl rfl (hi.reg_mul_w hz.pos)

private theorem raw_fill (hm : m.Pos) : ∀ᶠ x in 𝓝 (center m),
    m.Valid (fill m x) ∧ raw m (fill m x) = x := by
  have hr : 0 < rad m (center m) := by rw [rad_one hm]; exact one_pos
  have hc : Continuous (fun x : Coord => x.2.1) := continuous_snd.fst
  filter_upwards [(ana_rad hm).continuousAt.eventually (lt_mem_nhds hr),
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show (center m).2.1 ∈ _ from hm.theta_mem .A))] with x hr hi
  have w : m.w (fill m x) = x.2.2 := mul_div_cancel_left₀ _ (hm.reg_pos hi).ne'
  refine ⟨(hm.valid_iff_energy (z := fill m x) hi).mpr ?_, Prod.ext rfl (Prod.ext rfl w)⟩
  change √(rad m x) ^ 2 + _ = _
  rw [Real.sq_sqrt hr.le, w, rad, sub_add_cancel]
  rfl

/-- Chart combining 'near' ejection and reversed 'far' ejection. -/
private def chart (m : Wedge) (x : Coord) : Coord :=
  let cn := arms.coeff .near m x.1 x.2.1
  let cf := arms.coeff .far m 0 x.2.2
  (x.1, m.theta .A - x.2.1 * cn.1 - x.2.2 * cf.1,
    -(x.2.1 * cn.2) + x.2.2 * cf.2)

private theorem chart_zero (m : Wedge) : chart m 0 = center m := by
  unfold chart center; dsimp only; vector

private theorem ana_chart (ej : EjectionSpec) (hm : m.Pos) :
    AnalyticAt ℝ (chart m) 0 := by
  unfold chart
  dsimp only
  cd [ej.analytic_coeff (ej.zero .near hm), ej.analytic_coeff (ej.zero .far hm)] <;> rfl

private theorem dchart (ej : EjectionSpec) (hm : m.Pos) (v : Coord) :
    fderiv ℝ (chart m) 0 v =
      (v.1, -v.2.1 - v.2.2, -(m.p - 1) / 2 * v.2.1 + m.p / 2 * v.2.2) := by
  unfold chart
  dsimp only
  fd [ej.analytic_coeff (ej.zero .near hm), ej.analytic_coeff (ej.zero .far hm)]
  · simp only [Prod.fst_zero, Prod.snd_zero, ej.coeff_zero _ hm,
      ArmSide.growth_near, ArmSide.growth_far, zero_mul]
    vector
  all_goals rfl

private structure Inverse (m : Wedge) (g : Coord → Coord) : Prop where
  zero : g (center m) = 0
  analytic : AnalyticAt ℝ g (center m)
  left : ∀ᶠ x in 𝓝 0, g (chart m x) = x
  right : ∀ᶠ y in 𝓝 (center m), chart m (g y) = y

private theorem det_pos (ej : EjectionSpec) (hm : m.Pos) : 0 < 2 * m.p - 1 := by
  est [ej.p_gt hm]

private theorem has_inverse (ej : EjectionSpec) (hm : m.Pos) :
    ∃ g, Inverse m g := by
  let J := fderiv ℝ (chart m) 0
  have hi : Function.Injective J.toLinearMap := by
    intro x y h
    change fderiv ℝ (chart m) 0 x = fderiv ℝ (chart m) 0 y at h
    rw [dchart ej hm, dchart ej hm] at h
    vector [h, det_pos ej hm]
  have ji : J.IsInvertible := by
    let e := LinearEquiv.ofBijective J.toLinearMap ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    exact ⟨e.toContinuousLinearEquiv, rfl⟩
  have ex := (AnalyticAt.cAt (n := ω) (ana_chart ej hm)).exists_inverse (by decide) ji
  rw [chart_zero] at ex
  obtain ⟨g, h0, ha, hr, hl⟩ := ex
  exact ⟨g, h0, ha.contDiffAt.analyticAt, hl, hr⟩

private theorem response_negative (ej : EjectionSpec) (hm : m.Pos) {g} (hg : Inverse m g) :
    fderiv ℝ (fun y => (g y).2.1) (center m) (0, 0, 1) < 0 := by
  have eq : (fun y => chart m (g y)) =ᶠ[𝓝 (center m)] (fun y => y) := hg.right
  have h := AutoDiff.diffEq ℝ eq (0, 0, 1)
  have an := ana_chart ej hm
  rw [← hg.zero] at an
  fd [an, hg.analytic] at h
  rw [hg.zero, dchart ej hm] at h
  fd [hg.analytic]
  refine (show _ = -2 / (2 * m.p - 1) by vector [h, det_pos ej hm]).trans_lt ?_
  est [det_pos ej hm]

private def param (m : Wedge) (x : Coord) := fill m (chart m x)

private theorem param_zero (hm : m.Pos) : param m 0 = m.euler 1 := by
  rw [param, chart_zero, ← raw_euler]
  exact fill_raw hm.valid_plus (hm.interior_euler 1) one_pos

private theorem ana_param (ej : EjectionSpec) (hm : m.Pos) :
    AnalyticAt ℝ (param m) 0 :=
  (ana_fill hm).comp_of_eq (ana_chart ej hm) (chart_zero m)

private theorem param_near (ej : EjectionSpec) {q a} (h : arms.Small .near m q a) :
    param m (q, a, 0) = arms.arm .near m q a := by
  have e : chart m (q, a, 0) = raw m (arms.arm .near m q a) := by
    rw [raw, ej.q_eq h, ej.theta_eq h, ej.w_eq h]
    simp only [chart, zero_mul, add_zero, sub_zero, ArmSide.tag_near]
  rw [param, e]
  exact fill_raw (ej.valid h) (ej.interior h) (by
    simpa only [ArmSide.sign_near, one_mul] using ej.v_sign h)

private theorem param_far (ej : EjectionSpec) {b} (h : arms.Small .far m 0 b) :
    param m (0, 0, b) = (arms.arm .far m 0 b).rev := by
  have e : chart m (0, 0, b) = raw m (arms.arm .far m 0 b).rev := by
    rw [raw, State.q_rev, State.theta_rev, m.w_rev, ej.q_eq h, ej.theta_eq h, ej.w_eq h]
    simp only [chart, zero_mul, neg_zero, zero_add, sub_zero, neg_neg, ArmSide.tag_far]
  rw [param, e]
  exact fill_raw (ej.valid h).rev (ej.interior h) (by
    simpa only [State.v_rev, ArmSide.sign_far, neg_one_mul] using ej.v_sign h)

private theorem param_tendsto (ej : EjectionSpec) (hm : m.Pos) :
    Tendsto (param m) (𝓝 0) (𝓝 (m.euler 1)) := by
  rw [← param_zero hm]
  exact (ana_param ej hm).continuousAt

private theorem glimit (hm : m.Pos) {g} (hg : Inverse m g) :
    Tendsto (fun z => g (raw m z)) (𝓝 (m.euler 1)) (𝓝 0) := by
  rw [← hg.zero]
  exact hg.analytic.continuousAt.tendsto.comp (raw_tendsto hm)

private theorem left (ej : EjectionSpec) (hm : m.Pos) {g} (hg : Inverse m g) :
    ∀ᶠ x in 𝓝 0, m.Valid (param m x) ∧ g (raw m (param m x)) = x := by
  have lim : Tendsto (chart m) (𝓝 0) (𝓝 (center m)) := by
    rw [← chart_zero]; exact (ana_chart ej hm).continuousAt
  filter_upwards [lim.eventually (raw_fill hm), hg.left] with x h l
  exact ⟨h.1, (congrArg g h.2).trans l⟩

private theorem right (hm : m.Pos) {g} (hg : Inverse m g) :
    ∀ᶠ z in 𝓝 (m.euler 1), m.Valid z → param m (g (raw m z)) = z := by
  filter_upwards [(raw_tendsto hm).eventually hg.right,
    m.isOpen_interior.mem_nhds (hm.interior_euler 1),
    State.continuous_v.continuousAt.eventually
      (lt_mem_nhds (show 0 < (m.euler 1).v from one_pos))] with z h i v hz
  rw [param, h]
  exact fill_raw hz i v

/-! Time doubling R. -/

private theorem fixed (hm : m.Pos) (t) : m.flow (m.euler 1) t = m.euler 1 :=
  hm.flow_euler (one_pow _) t

private theorem slope_R (hm : m.Pos) (t) :
    ∃ u, HasDerivAt (m.R (m.euler 1)) u t ∧ 0 < u := by
  refine ⟨_, hm.valid_plus.hasDerivAt_R t, ?_⟩
  rw [fixed hm, m.v_euler, mul_one]
  exact half_pos (mul_pos (hm.valid_plus.rate_pos (hm.interior_euler 1)) (m.R_pos ..))

private theorem mono_R (hm : m.Pos) : StrictMono (m.R (m.euler 1)) := by
  apply strictMonoOn_univ.mp
  apply hm.valid_plus.strict_deriv ordConnected_univ
  intro x _
  obtain ⟨u, d, h⟩ := slope_R hm x
  exact ⟨u, d, h.le, fun _ => h⟩

private structure Clock (m : Wedge) (τ : State → ℝ) : Prop where
  analytic : AnalyticAt ℝ τ (m.euler 1)
  graph : ∀ᶠ p in 𝓝 (m.euler 1, τ (m.euler 1)), m.R p.1 p.2 = 2 ↔ p.2 = τ p.1

private theorem half : (1 / 2 : ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num

private def U (m : Wedge) : ℝ := (1 / 2 : ℝ) ^ m.p
private def L (m : Wedge) : ℝ := ((1 / 2 : ℝ) ^ (m.p - 1))⁻¹

private theorem far_half (ej : EjectionSpec) {b} (h : arms.Small .far m 0 b) :
    let z := param m (0, 0, b)
    let t := -arms.time .far m 0 b (1 / 2)
    m.R z t = 2 ∧ m.flow z t = param m (0, 0, U m * b) := by
  dsimp only
  rw [param_far ej h, (ej.valid h).flow_rev, (ej.valid h).R_rev, neg_neg]
  constructor
  · have e := ej.factor_time h half
    rw [ArmSide.factor_far, one_div] at e
    rw [one_div]
    exact inv_injective e
  · have h' := ej.small_mul h half
    rw [zero_mul, mul_comm b] at h'
    rw [ej.flow_time h half, zero_mul, mul_comm b]
    exact (param_far ej h').symm

private theorem has_clock (ej : EjectionSpec) (hm : m.Pos) :
    ∃ τ, Clock m τ := by
  let t := -arms.time .far m 0 0 (1 / 2)
  have e : m.R (m.euler 1) t = 2 := by
    rw [← param_zero hm]
    exact (far_half ej (ej.zero _ hm)).1
  obtain ⟨u, d, h⟩ := slope_R hm t
  have a : AnalyticAt ℝ (fun p : State × ℝ => m.R p.1 p.2 - 2) (m.euler 1, t) := by
    cd [hm.valid_plus.analyticAt_R t]
  obtain ⟨τ, h0, an, g⟩ := Wedge.Auxiliary.implicit a (sub_eq_zero.mpr e)
    (d.sub_const _) h.ne'
  refine ⟨τ, an, ?_⟩
  rw [h0]
  simpa only [sub_eq_zero] using g

private theorem near_half (ej : EjectionSpec) {q a}
    (h : arms.Small .near m (4 * q) (L m * a)) :
    let z := param m (q, a, 0)
    let t := -arms.time .near m (4 * q) (L m * a) (1 / 2)
    m.R z t = 2 ∧ m.flow z t = param m (4 * q, L m * a, 0) := by
  let t := arms.time .near m (4 * q) (L m * a) (1 / 2)
  have fl := ej.flow_time h half
  have h' := ej.small_mul h half
  have qeq : 4 * q * (1 / 2) ^ 2 = q := by vector
  have aeq : L m * a * (1 / 2 : ℝ) ^ (m.p - 1) = a := by
    unfold L
    vector [Real.rpow_pos_of_pos half.1 (m.p - 1)]
  rw [qeq, ArmSide.growth_near, aeq] at fl h'
  dsimp only
  rw [param_near ej h, param_near ej h', ← fl]
  refine ⟨?_, (ej.valid h).flow_neg t⟩
  have r : m.R _ t = (1 / 2 : ℝ) := ej.factor_time h half
  have e := (ej.valid h).R_add t (-t)
  rw [add_neg_cancel, m.R_zero, r] at e
  unfold t at e
  vector [e]

private def act (m : Wedge) (τ : State → ℝ) (x : Coord) :=
  m.flow (param m x) (τ (param m x))

private def step (m : Wedge) (τ : State → ℝ) (g : Coord → Coord) (x : Coord) :=
  g (raw m (act m τ x))

variable (ej : EjectionSpec) (hm : m.Pos) {τ : State → ℝ} (hτ : Clock m τ)
  {g : Coord → Coord} (hg : Inverse m g)

private theorem doubles (h : Clock m τ) : ∀ᶠ z in 𝓝 (m.euler 1), m.R z (τ z) = 2 :=
  ((tendsto_id.prodMk_nhds h.analytic.continuousAt).eventually h.graph).mono fun _ e => e.mpr rfl

include hm hτ in
private theorem clear : ∀ᶠ z in 𝓝 (m.euler 1),
    ∀ u ∈ Icc 0 (τ z), m.Interior (m.flow z u) := by
  obtain ⟨k, hk⟩ := exists_gt (τ (m.euler 1))
  have hull : ∀ᶠ z in 𝓝 (m.euler 1), ∀ u ∈ Icc 0 k, m.Interior (m.flow z u) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro u _
    apply (hm.valid_plus.tendsto_flow tendsto_const_nhds
      (continuousAt_fst (p := (m.euler 1, u)))
      continuousAt_snd).eventually
    rw [fixed hm]
    exact m.isOpen_interior.mem_nhds (hm.interior_euler 1)
  filter_upwards [hull, hτ.analytic.continuousAt.eventually (gt_mem_nhds hk)] with z hz ht u hu
  exact hz u ⟨hu.1, hu.2.trans ht.le⟩

include ej hm hτ

private theorem ana_act : AnalyticAt ℝ (act m τ) 0 := by
  have va : m.Valid (param m 0) := by rw [param_zero hm]; exact hm.valid_plus
  have a : AnalyticAt ℝ τ (param m 0) := by rw [param_zero hm]; exact hτ.analytic
  unfold act
  cd [va.analyticAt_flow (τ (param m 0)), a, ana_param ej hm]

omit ej hτ in
private theorem act_zero : act m τ 0 = m.euler 1 := by rw [act, param_zero hm, fixed hm]

include hg

private theorem ana_step : AnalyticAt ℝ (step m τ g) 0 := by
  have a := (analytic_raw hm (hm.interior_euler 1)).comp_of_eq
    (ana_act ej hm hτ) (act_zero hm)
  refine hg.analytic.comp_of_eq a ?_
  rw [act_zero hm, raw_euler]

private theorem conjugate : ∀ᶠ x in 𝓝 0, param m (step m τ g x) = act m τ x := by
  have lim : Tendsto (act m τ) (𝓝 0) (𝓝 (m.euler 1)) := by
    rw [← act_zero (τ := τ) hm]; exact (ana_act ej hm hτ).continuousAt
  filter_upwards [left ej hm hg, lim.eventually (right hm hg)] with x l r
  exact r (l.1.flow _)

/-- Identify the step on an ejection family. The ejection spec
gives the exact evolution by powers *in a suitable time*. That doubling
time converges by continuity; at the limit it's unique, so by implicit
function theory it agrees with the one used by the step. -/
private theorem step_family {ι : Type} {l : Filter ι} [l.NeBot] (s : ArmSide)
    {x y : ι → Coord} (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    {q a : ι → ℝ} (hq : Tendsto q l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (hit : ∀ i, arms.Small s m (q i) (a i) →
      let t := -arms.time s m (q i) (a i) (1 / 2)
      m.R (param m (x i)) t = 2 ∧ m.flow (param m (x i)) t = param m (y i)) :
    ∀ᶠ i in l, step m τ g (x i) = y i := by
  have hp := (tendsto_const_nhds (x := m)).prodMk_nhds (hq.prodMk_nhds ha)
  have small := hp.eventually (ej.eventually_small (ej.zero s hm))
  let t (i) := -arms.time s m (q i) (a i) (1 / 2)
  let b := -arms.time s m 0 0 (1 / 2)
  have ct : Tendsto t l (𝓝 b) := by
    have c := ej.continuous_time s (x := ((m, 0, 0), 1 / 2)) ⟨ej.zero s hm, half⟩
    exact (c.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hp.prodMk_nhds tendsto_const_nhds, small.mono fun i h => ⟨h, half⟩⟩)).neg
  have cz : Tendsto (fun i => param m (x i)) l (𝓝 (m.euler 1)) :=
    (param_tendsto ej hm).comp hx
  have r : m.R (m.euler 1) b = 2 :=
    tendsto_nhds_unique_of_eventuallyEq (hm.valid_plus.tendsto_R tendsto_const_nhds cz ct)
      tendsto_const_nhds (small.mono fun i h => (hit i h).1)
  have e : b = τ (m.euler 1) :=
    (mono_R hm).injective (r.trans (doubles hτ).self_of_nhds.symm)
  rw [e] at ct
  filter_upwards [small, (cz.prodMk_nhds ct).eventually hτ.graph,
    hy.eventually (left ej hm hg)] with i h graph pair
  have f := hit i h
  have eq : t i = τ (param m (x i)) := graph.mp f.1
  have acteq : act m τ (x i) = param m (y i) := by rw [act, ← eq]; exact f.2
  rw [step, acteq]
  exact pair.2

private theorem weak : ∀ᶠ x in 𝓝 0, (step m τ g x).1 = 4 * x.1 := by
  filter_upwards [conjugate ej hm hτ hg, left ej hm hg,
    (param_tendsto ej hm).eventually (doubles hτ)] with x e h r
  change (param m _).q = _
  rw [e, act, h.1.q_flow, r]
  change x.1 * _ = _
  vector

omit ej hm hτ hg in
private theorem scale {ι : Type} {l : Filter ι} {f : ι → ℝ} (c : ℝ)
    (h : Tendsto f l (𝓝 0)) : Tendsto (fun i => c * f i) l (𝓝 0) := by
  simpa only [mul_zero] using h.const_mul c

private theorem saddle : Expansion.Saddle (step m τ g) (L m) (U m) where
  smooth := (ana_step ej hm hτ hg).contDiffAt
  weak := weak ej hm hτ hg
  stable :=
    step_family ej hm hτ hg .far
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (scale _ tendsto_id)))
      tendsto_const_nhds tendsto_id (fun _ => far_half ej)
  unstable := by
    have q : Tendsto Prod.fst (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := continuousAt_fst
    have a : Tendsto Prod.snd (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := continuousAt_snd
    exact step_family ej hm hτ hg .near
      (q.prodMk_nhds (a.prodMk_nhds tendsto_const_nhds))
      ((scale 4 q).prodMk_nhds ((scale (L m) a).prodMk_nhds tendsto_const_nhds))
      (scale 4 q) (scale (L m) a) (fun _ => near_half ej)
  contraction := by
    rw [U, abs_of_pos (Real.rpow_pos_of_pos half.1 m.p)]
    exact Real.rpow_lt_one half.1.le (by norm_num) (ej.growth_pos .far hm)
  expansion := by
    have h := Real.rpow_lt_rpow_of_exponent_gt half.1 (by norm_num)
      (show 2 < m.p - 1 by est [ej.p_gt hm])
    norm_num at h
    unfold L
    est [h, Real.rpow_pos_of_pos half.1 (m.p - 1)]

omit ej hm hτ hg

/-! The strong unstable branches have successful escape. -/

private theorem v_mono {z} (hz : m.Valid z) (hq : z.q = 0) :
    Monotone (fun t => (m.flow z t).v) := by
  apply monotoneOn_univ.mp
  apply Wedge.Auxiliary.mono_deriv ordConnected_univ
  intro t _
  refine ⟨_, hz.hasDerivAt_v t, ?_⟩
  rw [m.field_v, hz.q_flow_zero hq, mul_zero, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (State.slow_pos _).le (hz.flow t).u_nonneg) (by norm_num)

private theorem release_branch (ej : EjectionSpec) (tail : TailSpec)
    (D : Wall) (K : ℝ) {a} (h : arms.Small .near m 0 a) (hs : 0 < D.sgn * a) :
    Release m D K (arms.arm .near m 0 a) 0 := by
  let z := arms.arm .near m 0 a
  have hq : z.q = 0 := ej.q_eq h
  have hz : m.Valid z := ej.valid h
  have hv : 1 ≤ z.v := by
    apply le_of_tendsto (State.continuous_v.continuousAt.tendsto.comp (ej.flow_limit h))
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (v_mono hz hq ht).trans_eq (congrArg State.v (m.flow_zero z))
  have ha : m.ang D z.theta < m.theta D := by
    rw [← m.ang_theta D, ej.theta_eq h]
    cases D
    · rw [Wall.sgn_A] at hs
      rw [m.ang_A, m.ang_A]
      est [hs, (ej.coeff_pos h).1]
    · rw [Wall.sgn_B] at hs
      rw [m.ang_B, m.ang_B]
      est [hs, (ej.coeff_pos h).1]
  obtain ⟨hyper, direct⟩ := tail.zero_exit hz hq hv ha
  change Release m D K z 0
  refine ⟨direct, hyper, ?_⟩
  rw [hq, abs_zero, mul_zero]
  exact sq_pos_of_pos hyper.pos

private theorem release_open (tail : TailSpec) {z D K} (hz : m.Valid z) (hi : m.Interior z)
    (h : Release m D K z 0) : ∀ᶠ y in 𝓝 z, m.Valid y → Release m D K y 0 := by
  have s := (tail.continuous_speed hz h.fast.hyper).tendsto.pow 2
  have q : Continuous (fun y : State => K * |y.q|) := continuous_const.mul State.continuous_q.abs
  have e := q.continuousWithinAt.tendsto.eventually_lt s h.fast.gt
  have n : ¬ m.Contact D.other (m.flow z 0) := by rw [m.flow_zero]; exact hi.not_contact _
  filter_upwards [tail.open_direct hz h.fast.hyper h.direct.clear n,
    tail.open_hyper hz h.fast.hyper, eventually_nhdsWithin_iff.mp e]
    with y d b c hy
  exact ⟨d hy, b hy, c hy⟩

include ej hm

private theorem axis (tail : TailSpec) (D : Wall) (K : ℝ) :
    ∀ᶠ a in 𝓝 0, 0 < D.sgn * a → ∀ᶠ x in 𝓝 (0, a, 0),
      m.Valid (param m x) → Release m D K (param m x) 0 := by
  have t : Tendsto (fun a : ℝ => ((0 : ℝ), a, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have t' : Tendsto (fun a : ℝ => (m, (0 : ℝ), a)) (𝓝 0) (𝓝 (m, 0, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [t.eventually (ana_param ej hm).eventually_analyticAt,
    t'.eventually (ej.eventually_small (ej.zero .near hm))] with a an h s
  have l : Tendsto (param m) (𝓝 (0, a, 0)) (𝓝 (arms.arm .near m 0 a)) := by
    rw [← param_near ej (show arms.Small .near m 0 a from h)]
    exact an.continuousAt
  exact l.eventually (release_open tail (ej.valid h) (ej.interior h)
    (release_branch ej tail D K h s))

end Signal

public theorem exists_signal (ej : EjectionSpec) (tail : TailSpec)
    {m : Wedge} (hm : m.Pos) : ∃ A, Signal m A := by
  open Signal in
    obtain ⟨τ, hτ⟩ := has_clock ej hm
    obtain ⟨g, hg⟩ := has_inverse ej hm
    refine ⟨fun y => (g y).2.1, by cd [hg.analytic], response_negative ej hm hg, ?_⟩
    intro D K
    have hs : D.sgn = 1 ∨ D.sgn = -1 := by cases D; exact .inl rfl; exact .inr rfl
    let P (x) := m.Valid (param m x) → Release m D K (param m x) 0
    have back : ∀ᶠ x in 𝓝 0, P (step m τ g x) → P x := by
      filter_upwards [conjugate ej hm hτ hg,
        (param_tendsto ej hm).eventually (clear hm hτ)] with x e i hp hx
      unfold P at hp
      rw [e, act] at hp
      exact (hp (hx.flow _)).back tail hx i
    obtain ⟨k, kp, h⟩ := (saddle ej hm hτ hg).spread hs (axis ej hm tail D K) back
    refine ⟨k, kp, ?_⟩
    filter_upwards [(glimit hm hg).eventually h, right hm hg] with z exit r hz pos cone
    have e : (g (raw m z)).1 = z.q := congrArg State.q (r hz)
    have s := exit pos (by rw [e]; exact cone)
    change P _ at s
    unfold P at s
    rw [r hz] at s
    exact s hz

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
