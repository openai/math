module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design.Splice
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon

open Stabilization

/-!
# Weak emissions and standard limits

Preparatory lemmas for passing from smooth macro plays to scalar
games in the limit. Tame jets with pointwise limits, weak limits
of sending functionals, weak analysis of actual emitters.

See IV.Hk–Hl.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Port
  Stabilization.Branching.Stab.Port.Control

/-!
## Smooth kernels with standard limits

We call a family ripe if tame on the base budget, with a specified
pointwise limit. Thus also convergence smoothly in finite dimensions.
Used for the three types of Green kernel coefficients (from sensors,
to sensors, cross-coupling), and to pass from weak emission limits
to smooth limits of readings.

See IV.Hk–Hl.
-/

section Ripe

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Near a standard point (in the halo). -/
scoped notation:50 x:51 " ≈> " a:51 => Near (𝓝 a) x

section Limits

omit [NormedSpace ℝ X]

lemma near_bound {x : Hy X} {x₀ : X} (h : x ≈> x₀) : ‖x‖ ≲ 1 := by
  obtain ⟨_, _, h⟩ := h.bounded
  exact bound_one_iff.mpr ⟨_, h.mono fun h => (abs_norm _).trans_le h.le⟩

lemma extract [ProperSpace X] {x : Hy X} (h : ‖x‖ ≲ 1) : ∃ x₀, x ≈> x₀ := by
  obtain ⟨_, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (h.mono fun h => (le_abs_self _).trans h)

end Limits

/-- Global bounded jets and pointwise convergence. -/
structure Ripe (f : Hy (X → Y)) (f₀ : X → Y) : Prop extends Tame .base f where
  point (x) : f x ≈> f₀ x

lemma tame_std_cap {f : Hy (X → Y)} (h : Tame .base f) (k : ℕ) :
    ∃ A : ℝ, Ev (∀ x, jnorm k f x ≤ A) := by
  obtain ⟨_, a, -, g⟩ := h.cap k
  obtain ⟨A, i⟩ := bound_one_iff.mp (Budget.bound_base.mp a)
  exact ⟨A, (g.and i).mono fun h x => (h.1 x).trans ((le_abs_self _).trans h.2)⟩

lemma tame_flat {f : Hy (X → ℂ)} (h : Tame .base f) (k : ℕ) :
    ∃ A : ℝ, Ev (Flat k f A) := by
  obtain ⟨_, g⟩ := tame_std_cap h k
  exact ⟨_, (h.cd.and g).mono fun h => ⟨h.1, h.2⟩⟩

lemma ripe_of_tame [ProperSpace Y] {f : Hy (X → Y)}
    (h : Tame .base f) : ∃ f₀, Ripe f f₀ := by
  choose f₀ p using fun x : X => extract (Budget.bound_base.mp (h.jets x).val)
  exact ⟨f₀, h, p⟩

namespace Ripe

variable {f g : Hy (X → Y)} {f₀ g₀ : X → Y}

section

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

lemma tends (h : Ripe f f₀) (k : ℕ) (x : X) :
    TendsCAt k uf (@f) f₀ x := by
  obtain ⟨A, a⟩ := tame_std_cap h.toTame (k+1)
  refine TendsCAt.ascoli_of_pointwise (B := A) ?_ (.of_forall h.point)
  exact (tendsto_fst.eventually (h.cd.and a)).mono fun _ z =>
    ⟨z.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), z.2 _⟩

lemma eval (h : Ripe f f₀) {x : Hy X} {x₀} (hx : x ≈> x₀) :
    f x ≈> f₀ x₀ :=
  (h.tends 0 x₀).near hx

lemma smooth (h : Ripe f f₀) : ContDiff ℝ ∞ f₀ :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => (h.tends k x).contDiffAt

end

lemma zero : Ripe 0 (0 : X → Y) := ⟨Tame.zero, fun _ => .const _⟩

lemma add (h : Ripe f f₀) (i : Ripe g g₀) : Ripe (f+g) (f₀+g₀) :=
  ⟨h.toTame.add i.toTame, fun x => (h.point x).add (i.point x)⟩

lemma sum {I : Type*} (s : Finset I) {v : Hy (I → X → Y)} {v₀ : I → X → Y}
    (h : ∀ i, Ripe (v i) (v₀ i)) :
    Ripe (∑ i ∈ s, v i) (∑ i ∈ s, v₀ i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma map (h : Ripe f f₀) (L : Y →L[ℝ] Z) :
    Ripe (fun x => L (f x)) (fun x => L (f₀ x)) :=
  ⟨h.toTame.map L, fun x => (h.point x).map_nhds L.continuous.continuousAt⟩

lemma smul {v : Hy (X → ℂ)} {v₀} (h : Ripe v v₀) {c : Hy ℂ} {c₀}
    (hc : c ≈> c₀) : Ripe (c • v) (c₀ • v₀) :=
  ⟨h.toTame.cscale (Budget.of_bound _ (near_bound hc)), fun x => hc.smul (h.point x)⟩

lemma comp [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {u : Hy (Y → Z)} {u₀} (h : Ripe u u₀) (i : Ripe f f₀) :
    Ripe (fun x => u (f x)) (fun x => u₀ (f₀ x)) where
  point x := h.eval (i.point x)
  cd := (h.cd.and i.cd).mono fun t => t.1.comp t.2
  jets x := (i.jets x).comp_left (h.jets _)

lemma slice {u : Hy (Z × X → Y)} {u₀} [FiniteDimensional ℝ Z] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] (h : Ripe u u₀) {z : Hy Z} {z₀} (hz : z ≈> z₀) :
    Ripe (fun x => u (z,x)) (fun x => u₀ (z₀,x)) where
  point x := h.eval (hz.prodMk (.const x))
  cd := h.cd.mono fun d => d.comp (contDiff_const.prodMk contDiff_id)
  jets x := h.toTame.eval (z,x) (by
    simp only [Prod.mk_sub_mk, sub_self]
    exact AllJetAt.zero.prodMk (diff_jet x))

lemma prodMap {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : Hy (Z → W)} {u₀} (h : Ripe f f₀) (i : Ripe u u₀) :
    Ripe (Prod.map f u) (Prod.map f₀ u₀) where
  point p := (h.point _).prodMk (i.point _)
  cd := (h.cd.and i.cd).mono fun t => t.1.prodMap t.2
  jets p := by
    have e := diff_jet (b := .base) p
    exact (h.toTame.eval p.1 e.fst).prodMk (i.toTame.eval p.2 e.snd)

end Ripe

lemma tame_mono {f : Hy (X → Y)} (h : Tame .base f) (β : Budget) : Tame β f :=
  ⟨h.cd, fun x => (h.jets x).mono_budget β.base_le⟩

lemma ripe_std {f : X → Y} (d : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    Ripe f f where
  point x := .const _
  cd := .of_forall d
  jets x := by
    by_cases hx : Ev (x ∈ tsupport f)
    · exact .of_compact c (fun _ _ => d.contDiffAt) hx
    · exact AllJetAt.zero.congr ((ev_not.mpr hx).mono fun h =>
        notMem_tsupport_iff_eventuallyEq.mp h)

/-- Pulling a smooth function back by a smooth chart with bounded jets
and range gives a smooth function of bounded jets. -/
lemma pull_smoothB [ProperSpace Y] {f : X → Y} (h : Ripe f f)
    {v : Y → ℂ} (d : ContDiff ℝ ∞ v) :
    SmoothB (fun x => v (f x)) := by
  have t : Tame .base (fun x => v (f x)) := by
    refine ⟨h.cd.mono fun e => d.comp e, fun x => ?_⟩
    obtain ⟨y, hy⟩ := extract (Budget.bound_base.mp (h.jets x).val)
    exact (h.jets x).comp_left (.of_near d.contDiffAt hy)
  refine ⟨ev_const.mp t.cd, fun k => ?_⟩
  obtain ⟨_, a⟩ := tame_std_cap t k
  exact ⟨_, ev_const.mp a⟩

end Ripe

/-!
## Weak source limits

An active emission uses proper coordinates and fires on a thin patch of the
sky; even a passive input has a narrow smooth density with potentially high
cost. The effective smooth kernels want emitters as *weak functionals*.
In particular, when passing to the limit we must retain the smooth control
of the response, for taking readings and their derivatives, despite these
concentrated sources.

`Dispatch.Regular` is smooth action, not requiring any uniform estimates.
`Dispatch.Weak` additionally assumes convergence of *values* against varying
smooth tests (here with global bounded jets). This suffices: uniform boundedness
on finite-order balls, then the difference trick `Loop.functional`, retain
smooth convergence.
-/

section Dispatch

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

/-- How a sender acts on scalar kernel factors. -/
abbrev Dispatch (X : Type) := (X → ℂ) → ℂ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Dispatch

structure Regular (L : Dispatch X) : Prop where
  sub {f g} : ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    L (f-g) = L f - L g
  scale {f} : ContDiff ℝ ∞ f → ∀ z : ℂ, L (z • f) = z • L f
  lift {F : X × X → ℂ} : ContDiff ℝ ∞ F →
    ContDiff ℝ ∞ (fun x => L (fun y => F (x,y)))

structure Weak (L : Hy (Dispatch X)) (L₀ : Dispatch X) : Prop where
  regular : Ev (Regular L)
  send {f : Hy (X → ℂ)} {f₀} : Ripe f f₀ → L f ≈> L₀ f₀

lemma Regular.smul {L : Dispatch X} (h : Regular L) (c : ℂ) :
    Regular (c • L) where
  sub df dg := by simp only [Pi.smul_apply, h.sub df dg, smul_sub]
  scale df z := by simp only [Pi.smul_apply, h.scale df, smul_comm c z]
  lift d := (h.lift d).const_smul c

lemma Regular.cost {L : Dispatch X} (h : Regular L)
    {k : ℕ} {B : ℝ} (unit : ∀ f, Flat k f 1 → ‖L f‖ ≤ B)
    {f A} (hf : Flat k f A) : ‖L f‖ ≤ B*A := by
  rcases hf.nn.eq_or_lt with e|p
  · subst A
    have z : f = 0 := funext fun x =>
      norm_le_zero_iff.mp ((norm_le_jnorm ..).trans (hf.bound x))
    have hz := h.scale hf.cd 0
    rw [zero_smul, zero_smul] at hz
    simp [z, hz]
  have e : ‖(A:ℂ)⁻¹‖ = A⁻¹ := by simp [abs_of_pos p]
  have hy := hf.smul (A:ℂ)⁻¹
  rw [e, inv_mul_cancel₀ p.ne'] at hy
  have hu := unit _ hy
  rwa [h.scale hf.cd, norm_smul, e, mul_comm, ← div_eq_mul_inv, div_le_iff₀ p] at hu

variable {L : Hy (Dispatch X)} {L₀ : Dispatch X}

lemma Weak.smul (h : Weak L L₀) {c : Hy ℂ} {c₀} (hc : c ≈> c₀) :
    Weak (c • L) (c₀ • L₀) :=
  ⟨h.regular.mono fun r => r.smul c, fun hf => hc.smul (h.send hf)⟩

lemma Weak.uniform (h : Weak L L₀) :
    ∃ k : ℕ, Ev (∀ f, Flat k f 1 → ‖L f‖ ≤ k) := by
  refine uniformize (fun k f => Flat k f 1 → ‖L f‖ ≤ k)
    (.of_forall fun f _ _ le k u => (k (u.down le)).trans (Nat.cast_le.mpr le)) ?_
  intro f
  by_cases hf : ∀ k, Ev (Flat k f 1)
  · obtain ⟨_, rf⟩ := ripe_of_tame (Tame.of_flat fun k => ⟨1, .rfl, hf k⟩)
    obtain ⟨B, _, b⟩ := (h.send rf).bounded
    obtain ⟨k, g⟩ := exists_nat_ge B
    exact ⟨k, b.mono fun b _ => b.le.trans g⟩
  · obtain ⟨k, g⟩ := not_forall.mp hf
    exact ⟨k, (ev_not.mpr g).mono fun g u => (g u).elim⟩

lemma Weak.lift [FiniteDimensional ℝ X] (h : Weak L L₀) {F : Hy (X × X → ℂ)} {F₀}
    (r : Ripe F F₀) :
    Ripe (fun x => L (fun y => F (x,y))) (fun x => L₀ (fun y => F₀ (x,y))) := by
  refine ⟨Tame.of_flat fun j => ?_, fun x => h.send (r.slice (.const x))⟩
  obtain ⟨k, b⟩ := h.uniform
  obtain ⟨A, a⟩ := tame_flat r.toTame (k+j)
  refine ⟨k*A, Budget.of_bound _ (.const _), ?_⟩
  filter_upwards [h.regular, b, a] with _ reg unit f
  exact functional L reg.sub reg.lift (reg.cost unit) f

end Dispatch

open MeasureTheory

/-! ### Sources in parameters

Usually `Y` is smaller than `X`. `via` is push-forward of a (complex)
density by a chart. -/

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasureSpace Y] [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure Y)]
    {Z Z' : Y → ℂ} {c : Y → X}

def Dispatch.via (c : Y → X) (Z : Y → ℂ) : Dispatch X :=
  fun f => ∫ y, f (c y) * Z y

namespace Dispatch

lemma via_smul {A B : Type} [MeasureSpace A] (c : A → B) (Z : A → ℂ) (t : ℂ) :
    via c (t • Z) = t • via c Z := by
  funext f
  simp only [via, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul]

structure Density (Z : Y → ℂ) : Prop where
  cd : ContDiff ℝ ∞ Z
  compact : HasCompactSupport Z

variable (dc : ContDiff ℝ ∞ c)
include dc

lemma Density.int (h : Density Z) {f : X → ℂ} (df : ContDiff ℝ ∞ f) :
    Integrable fun y => f (c y) * Z y :=
  ((df.continuous.comp dc.continuous).mul h.cd.continuous)
    |>.integrable_of_hasCompactSupport (h.compact.mul_left)

lemma via_add (h : Density Z) (h' : Density Z')
    {f : X → ℂ} (df : ContDiff ℝ ∞ f) :
    via c (Z + Z') f = via c Z f + via c Z' f := by
  simp only [via, Pi.add_apply, mul_add]
  exact integral_add (h.int dc df) (h'.int dc df)

lemma Density.regular (h : Density Z) : Regular (via c Z) where
  sub df dg := by
    simp only [via, Pi.sub_apply, sub_mul]
    exact integral_sub (h.int dc df) (h.int dc dg)
  scale _ z := by
    simp only [via, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  lift d := cd_integral
    ((d.comp (contDiff_fst.prodMk (dc.comp contDiff_snd))).mul (h.cd.comp contDiff_snd))
    h.compact.isCompact (fun _ _ hy => by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])

end Dispatch

end Dispatch

/-!
## Weak limit and self bias at a single active node

The self-interaction is short-time and causal; the transmitted
scalar in the limit uses an average of the angular mixed readings,
not necessarily the central reading. Assuming angular low control,
we pass the limit and bound this multiplicative gain error.
Same calculation as in the loop test, here in ultralimit form.

Also derives the weak source limit directly for those actual
emitted densities, given convergence of the averaged signals.
-/

section Active

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

lemma Ripe.eye {v : Hy Strip} {v₀} (h : Ripe v v₀) : eye v ≈> eye v₀ := by
  have t := ((h.slice (.const 0)).tends 2 0).near_jet (.const 0) le_rfl
  exact t.map_nhds (ContinuousMultilinearMap.uniformContinuous_eval_const _).continuous.continuousAt

section Source

lemma density_emit {u : Jack} {y : Strip} {M t : ℝ}
    (r : u.Ready M t) (dy : ContDiff ℝ ∞ y) : Dispatch.Density (u.emit y) :=
  ⟨(r.source dy).cd, .of_support_subset_isCompact (Design.duty_compact ..) (r.support dy)⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {c : Desk → X}

lemma via_push (dc : ContDiff ℝ ∞ c)
    {Z : Strip} (d : Dispatch.Density Z)
    {f} (df : ContDiff ℝ ∞ f) :
    Dispatch.via c Z f = push (fun l => f (c l)) Z :=
  (Design.push_int (d.int dc df)).symm

/-- Scalar (u) sends through the chart-based mixed derivative. -/
def point (c : Desk → X) (u : ℂ) : Dispatch X := fun f => eye (fun l => f (c l)) * u

/-- Actual weak convergence, assuming convergence of the average. -/
lemma weak_emit [FiniteDimensional ℝ X] (rc : Ripe c c)
    {u : Hy Jack} {y : Hy Strip} {t : Hy ℝ} {M A : ℝ} {s : ℂ}
    (ht : t ≈> 0) (r : Ev (u.Ready M t)) (dy : Ev (Soft y A))
    (sig : (u.g : ℂ) * u.avg y ≈> s) :
    Dispatch.Weak (Dispatch.via c (u.emit y)) (point c s) := by
  have cd := rc.smooth
  have d := (r.and dy).mono fun h => density_emit h.1 h.2.cd
  refine ⟨d.mono fun e => e.regular cd, ?_⟩
  intro f f₀ rf
  have comp := rf.comp rc
  obtain ⟨B, b⟩ := tame_flat comp.toTame 3
  have tiny : (8+M)*t*A*B ≈> 0 := by
    simpa only [zero_mul, mul_zero] using
      (((Near.const (8+M)).mul ht).mul (.const A)).mul (.const B)
  refine (comp.eye.mul sig).trans_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ tiny)
  filter_upwards [r, dy, b, d, rf.cd] with _ e h flat dens df
  rw [dist_comm, dist_eq_norm, via_push cd dens df]
  exact (e.err_le Set.univ h flat).trans (by
    have := h.nn
    have := flat.nn
    have := e.eps
    gcongr
    exact e.gain)

lemma point_cd (dc : ContDiff ℝ ∞ c) (u : ℂ) :
    (point c u).Regular where
  sub {f g} df dg := by
    unfold point
    rw [← sub_mul]
    exact congrArg (· * u) (eyeAt_sub (df.comp dc) (dg.comp dc) 0)
  scale {f} df z := by
    unfold point
    rw [smul_eq_mul, ← mul_assoc]
    exact congrArg (· * u) (eyeAt_smul (df.comp dc) z 0)
  lift d := by
    refine ContDiff.mul (contDiff_iff_contDiffAt.mpr fun _ => Design.cd_mixed ?_) contDiff_const
    exact (d.comp (contDiff_fst.prodMk (dc.comp (contDiff_const.prodMk contDiff_snd)))).contDiffAt

lemma point_weak [FiniteDimensional ℝ X] (rc : Ripe c c)
    {u : Hy ℂ} {u₀} (hu : u ≈> u₀) :
    Dispatch.Weak (point c u) (point c u₀) :=
  ⟨.of_forall (point_cd rc.smooth u), fun r => (r.comp rc).eye.mul hu⟩

end Source

section Bias
private lemma absorb {P b err v : ℝ} (p : 0 ≤ P)
    (b0 : 0 ≤ b) (b1 : b ≤ 1/4) (e : 0 ≤ err)
    (h : P ≤ b*P + err + v) :
    b*P + err ≤ 2*b*v + 2*err := by
  have le : P ≤ 2*(err + v) := by
    linarith only [h, p, mul_le_mul_of_nonneg_right b1 p]
  linarith only [mul_le_mul_of_nonneg_left le b0, mul_le_mul_of_nonneg_right b1 e, e]

private lemma receipt {u : Jack} {f y v : Strip} {A B C M t ε : ℝ}
    (r : u.Ready M t) (hy : Soft y A) (hf : Soft f B) (hv : Flat 3 v C)
    (e : y = f + v + u.echo y) (le : 2 * ‖u.bias‖ ≤ ε) :
    ‖u.avg y - eye v‖ ≤ ε * ‖eye v‖ + 2 * (B + C*t + D M*t*A) := by
  obtain ⟨s, hs, hp⟩ := r.peak_max hy.cd
  let P := ‖eyeAt y s‖
  let b := ‖u.bias‖
  let err := B + C*t + D M*t*A
  have g (l : ℝ) (hl : |l| ≤ u.δ) : ‖eyeAt y l - eye v‖ ≤ b*P + err := by
    rw [e, eyeAt_add (f := f + v) (hf.cd.add hv.cd) (r.cd_echo hy.cd), eyeAt_add hf.cd hv.cd,
      add_sub_right_comm, add_sub_assoc]
    have lim : ‖eyeAt v l - eye v‖ ≤ C*t :=
      (hv.eyeAt_lip l).trans (mul_le_mul_of_nonneg_left (hl.trans r.width) hv.nn)
    refine ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (hf.eyeAt_le _) lim))
      (r.peak_echo hy hp l hl))).trans ?_
    exact le_of_eq (by dsimp [err, b, P]; ring)
  have p : P ≤ b*P + err + ‖eye v‖ :=
    (norm_le_norm_sub_add (eyeAt y s) _).trans (add_le_add (g s hs) le_rfl)
  have nn : 0 ≤ err := add_nonneg (add_nonneg hf.nn (mul_nonneg hv.nn r.eps.le))
    (mul_nonneg (mul_nonneg (D_nonneg r.nn) r.eps.le) hy.nn)
  exact ((r.avg_sub_le hy.cd g).trans
    (absorb (norm_nonneg _) (norm_nonneg _) r.small nn p)).trans
    (add_le_add (mul_le_mul_of_nonneg_right le (norm_nonneg _)) le_rfl)

/-- The limit response `x` is the ideal inbound reading with bounded
multiplicative bias. -/
lemma feedback {u : Hy Jack} {f y v : Hy Strip} {A M ε : ℝ} {t B : Hy ℝ}
    {x : ℂ} {v₀ : Strip}
    (ht : t ≈> 0) (r : Ev (u.Ready M t)) (hy : Ev (Soft y A))
    (B0 : B ≈> 0) (hf : Ev (Soft f B)) (hv : Ripe v v₀)
    (e : Ev (y = f + v + u.echo y)) (le : Ev (2*‖u.bias‖ ≤ ε))
    (avg : u.avg y ≈> x) :
    ‖x - eye v₀‖ ≤ ε * ‖eye v₀‖ := by
  obtain ⟨C, c⟩ := tame_flat hv.toTame 3
  have lim := ((Near.const ε).mul hv.eye.norm).add ((Near.const 2).mul
    ((B0.add ((Near.const C).mul ht)).add (((Near.const (D M)).mul ht).mul (.const A))))
  simp only [zero_mul, mul_zero, add_zero] at lim
  refine (avg.sub hv.eye).norm.le lim ?_
  filter_upwards [r, hy, hf, c, e, le] with _ r hy hf hv e le using receipt r hy hf hv e le

end Bias

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon
