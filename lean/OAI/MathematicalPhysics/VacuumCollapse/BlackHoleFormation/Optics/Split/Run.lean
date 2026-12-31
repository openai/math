module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Calibration
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Trials and limits

Also obtain an upper bound and a limiting trip.

To approach the antipode we shorten the great-circle angle by `a^2 * β` for
`0 ≤ β ≤ 1`. The chosen semicircle initially goes in an axial direction
(`Circle.Aligned`). A `Trial` also records a putative winning trip. We study
such trials in the limit of small spin; `Run` packages the basic limiting data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split

open scoped SmoothBranching.RealArith

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

section Limits
variable {ι : Type} {l : Ultrafilter ι}

lemma ultra_compact {X : Type} [TopologicalSpace X] {K : Set X}
    (hc : IsCompact K) {f : ι → X} (h : ∀ᶠ i in l, f i ∈ K) :
    ∃ x ∈ K, Conv l f x :=
  hc.ultrafilter_le_nhds' (l.map f) h

lemma ultra_bound {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    {f : ι → X} {c : ℝ} (h : ∀ᶠ i in l, ‖f i‖ ≤ c) :
    ∃ x, Conv l f x := by
  have b : ∀ᶠ i in l, f i ∈ Metric.closedBall 0 c :=
    h.mono fun i hi => by rwa [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨x, _, hx⟩ := ultra_compact (isCompact_closedBall _ _) b
  exact ⟨x, hx⟩

lemma ultra_unit {f : ι → E} (l : Ultrafilter ι) (h : ∀ i, f i ⬝ᵥ f i = 1) :
    ∃ x, Conv l f x ∧ x ⬝ᵥ x = 1 := by
  obtain ⟨x, hx⟩ := ultra_bound (l := l) (Eventually.of_forall fun i => norm_unit (h i))
  exact ⟨x, hx, tendsto_nhds_unique_of_eventuallyEq (lim_dot hx hx)
    tendsto_const_nhds (Eventually.of_forall h)⟩

lemma eventually_seg {P : ι → ℝ → Prop}
    (h : ∀ (s : ι → ℝ), (∀ i, s i ∈ seg) →
      ∀ x ∈ seg, Conv l s x → ∀ᶠ i in l, P i (s i)) :
    ∀ᶠ i in l, ∀ y ∈ seg, P i y := by
  have choose_bad (i : ι) : ∃ y ∈ seg, P i y → ∀ z ∈ seg, P i z := by
    by_cases a : ∀ z ∈ seg, P i z
    · exact ⟨0, seg_zero, fun _ => a⟩
    push Not at a
    obtain ⟨y, hy, b⟩ := a
    exact ⟨y, hy, fun c => (b c).elim⟩
  choose s hs bad using choose_bad
  obtain ⟨x, hx, lim⟩ := ultra_compact (l := l) isCompact_Icc (Eventually.of_forall hs)
  exact (h s hs x hx lim).mono bad

end Limits

variable [Orbit]
open Orbit (b)

/-- A semicircle starting along (or against) the axial field, not too close to a pole. -/
structure Circle.Aligned (r : Circle) : Prop where
  axial : b • (r.e ⨯₃ r.p) = r.ell • r.v
  large : 3 ≤ |r.ell|

structure Trial (C : ℝ) extends Circle where
  aligned : toCircle.Aligned
  a : ℝ
  β : ℝ
  spin : a ∈ Ioo 0 1
  range : β ∈ seg
  trip : Trip
  wins : trip.Wins G C a e p (arc p v (π - a^2 * β))

variable {C : ℝ}

lemma Trial.angle (i : Trial C) : π - i.a^2 * i.β ∈ Icc 0 π := by
  have h := pow_le_pow_left₀ i.spin.1.le i.spin.2.le 2
  constructor
  · rarith [two_le_pi, h, sq_nonneg i.a * i.range.2]
  · rarith [sq_nonneg i.a * i.range.1]

structure Run (l : Ultrafilter (Trial C)) where
  r : Circle
  β : ℝ
  spin : Conv l.toFilter Trial.a 0
  limβ : Conv l.toFilter Trial.β β
  axis : Conv l.toFilter (fun i => i.e) r.e
  src : Conv l.toFilter (fun i => i.p) r.p
  dir : Conv l.toFilter (fun i => i.v) r.v

namespace Run

variable {l : Ultrafilter (Trial C)} (R : Run l)

lemma exists_of_spin (h : Conv l.toFilter Trial.a 0) : Nonempty (Run l) := by
  obtain ⟨β, _, hβ⟩ := ultra_compact (l := l) isCompact_Icc (Eventually.of_forall Trial.range)
  obtain ⟨e, he, e₁⟩ := ultra_unit l fun i => i.axis
  obtain ⟨p, hp, p₁⟩ := ultra_unit l fun i => i.ortho.pp
  obtain ⟨v, hv, v₁⟩ := ultra_unit l fun i => i.ortho.vv
  have z := tendsto_nhds_unique_of_eventuallyEq (lim_dot hp hv)
    tendsto_const_nhds (Eventually.of_forall fun i => i.ortho.pv)
  exact ⟨⟨⟨e, p, v, e₁, p₁, v₁, z⟩, β, h, hβ, he, hp, hv⟩⟩

lemma ell : Conv l.toFilter (fun i => i.ell) R.r.ell :=
  (lim_dot (lim_cross R.axis R.src) R.dir).const_mul _

lemma aligned : R.r.Aligned :=
  ⟨tendsto_nhds_unique_of_eventuallyEq ((lim_cross R.axis R.src).const_smul b)
      (R.ell.smul R.dir) (Eventually.of_forall fun i => i.aligned.axial),
    ge_of_tendsto R.ell.abs (Eventually.of_forall fun i => i.aligned.large)⟩

lemma target : Conv l.toFilter (fun i => i.trip.n 1) (-R.r.p) := by
  have ang : Conv l.toFilter (fun i => π - i.a^2 * i.β) π := by
    have t := ((R.spin.pow 2).mul R.limβ).const_sub π
    rw [zero_pow (by decide), zero_mul, sub_zero] at t
    exact t
  rw [← arc_pi R.r.p R.r.v]
  exact (lim_arc R.src R.dir ang).congr (fun i => i.wins.targetN.symm)

/-- Upper bound from one family of test trips. -/
def Upper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l.toFilter,
    i.trip.cost ≤ baseline i.a - i.a^2 * R.r.gain i.a i.β + ε*i.a^2

end Run

end

/-!
# Upper bound by explicit competitors

Use the aligned great circle itself and just adjust the angular speed.
In our radial gauge the only necessary first-order correction to the circle
is a *reparametrization*. A smaller speed adjustment enforces endpoints exactly.

All second-order billing is at the **limiting** chosen semicircle of the run.
Meanwhile the actual endpoints and great circle during the run, of course,
use the varying data. There is no need to control their rate of convergence.
-/

noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

variable [Orbit] {C : ℝ}

namespace Test

def radius (i : Trial C) (s : ℝ) : ℝ := horizon i.a * (1-s)

lemma radius_seg (i : Trial C) {s : ℝ} (hs : s ∈ seg) :
    radius i s ∈ Icc 0 (horizon i.a) := by
  unfold radius
  constructor
  · rarith [hs.2 * horizon_pos i.a]
  · rarith [hs.1 * horizon_pos i.a]

lemma radius_deriv (i : Trial C) (s : ℝ) :
    HasDerivAt (radius i) (-horizon i.a) s :=
  (((hasDerivAt_id' s).const_sub 1).const_mul _).congr_deriv (by rarith)

lemma rad_zero (i : Trial C) : radius i 0 = horizon i.a := by unfold radius; rarith
lemma rad_one (i : Trial C) : radius i 1 = 0 := by unfold radius; rarith

section Trip

variable (r : Circle) (i : Trial C) (ε : ℝ)

def adj : ℝ :=
  over i.a + r.ell * prim W (horizon i.a) + i.a * i.β

def angle (s : ℝ) : ℝ :=
  phase (radius i s) - i.a^2 * i.β -
   i.a * (r.ell * prim W (radius i s) - adj r i * (1-s))

def corr (s : ℝ) : ℝ :=
  horizon i.a * (r.ell * W (radius i s)) - adj r i

def speed (s : ℝ) : ℝ :=
  horizon i.a * T (radius i s) + i.a * corr r i s

lemma angle_deriv (s : ℝ) :
    HasDerivAt (angle r i) (speed r i s) s := by
  have hw := radius_deriv i s
  have p := (phase_deriv _).comp s hw
  have q := ((prim_deriv W_cont _).comp s hw).const_mul r.ell
  have u := ((hasDerivAt_id' s).const_sub 1).const_mul (adj r i)
  apply ((p.sub_const _).fun_sub ((q.fun_sub u).const_mul i.a)).congr_deriv
  unfold speed corr
  rarith

lemma angle_zero : angle r i 0 = 0 := by
  rw [angle, rad_zero, adj, phase]
  rarith [over_mul i.a]

lemma angle_one : angle r i 1 = π - i.a^2 * i.β := by
  rw [angle, rad_one, phase_zero, prim_zero]
  rarith

def curve : Trip where
  w := radius i
  n s := arc i.p i.v (angle r i s)
  t s := r.impact i.a * angle r i s + r.bank i.a (radius i s) + ε*i.a^2*s
  dw _ := -horizon i.a
  dn s := speed r i s • vel i.p i.v (angle r i s)
  dt s := r.impact i.a * speed r i s + r.price i.a (radius i s) * (-horizon i.a) + ε*i.a^2

lemma cost : (curve r i ε).cost =
    baseline i.a - i.a^2 * r.gain i.a i.β + ε*i.a^2 := by
  dsimp only [Trip.cost, curve]
  rw [angle_zero, angle_one, rad_zero, rad_one, r.bank_zero, ← r.budget]
  rarith

def atState (s : ℝ) : State := (curve r i ε).state i.a i.e s

lemma good (s : ℝ) (hs : s ∈ seg) : (atState r i ε s).Good :=
  ⟨(radius_seg i hs).1, i.axis, (i.ortho.rotate _).pp⟩

lemma pay (s : ℝ) (hs : 0 ≤ speed r i s) :
    (atState r i ε s).x = i.a * corr r i s ∧
    (atState r i ε s).surplus r = ε * i.a^2 := by
  dsimp only [State.x, State.m, State.surplus, atState, Trip.state, curve]
  rw [mag_of_unit (i.ortho.rotate _).vv hs]
  constructor
  · unfold speed
    rarith
  · rarith

lemma quick (h : ∀ s ∈ seg, 0 < (atState r i ε s).dt ∧ (atState r i ε s).g < 0) :
    (curve r i ε).Quick G i.a i.e i.p (arc i.p i.v (π - i.a^2*i.β)) := by
  have cw : Continuous (radius i) :=
    continuous_iff_continuousAt.mpr fun s => (radius_deriv i s).continuousAt
  have ca : Continuous (angle r i) :=
    continuous_iff_continuousAt.mpr fun s => (angle_deriv r i s).continuousAt
  have cc : Continuous (corr r i) :=
    (continuous_const.mul (continuous_const.mul (W_cont.comp cw))).sub continuous_const
  have cs : Continuous (speed r i) :=
    (continuous_const.mul (T_cont.comp cw)).add (continuous_const.mul cc)
  refine {
    hasT := fun s _ => ?_
    hasW := fun s _ => (radius_deriv i s).hasDerivWithinAt
    hasN := fun s _ =>
      ((arc_deriv _ _ _).scomp s (angle_deriv r i s)).hasDerivWithinAt
    ct := (((continuous_const.mul cs).add
      (((r.price_cont i.a).comp cw).mul continuous_const)).add continuous_const).continuousOn
    cw := continuous_const.continuousOn
    cn := (cs.smul ((vel_cont i.p i.v).comp ca)).continuousOn
    forward := fun s hs => (h s hs).1
    slab := fun _ hs => radius_seg i hs
    unit := fun _ _ => (i.ortho.rotate _).pp
    sourceW := rad_zero i
    targetW := rad_one i
    sourceN := by dsimp only [curve]; rw [angle_zero, arc_zero]
    targetN := by dsimp only [curve]; rw [angle_one]
    out := fun _ _ => neg_neg_of_pos (horizon_pos _)
    timed := fun s hs => (h s hs).2
  }
  exact ((((angle_deriv r i s).const_mul (r.impact i.a)).fun_add
    ((r.bank_deriv i.a _).comp s (radius_deriv i s))).fun_add
    (((hasDerivAt_id' s).const_mul (ε*i.a^2)).congr_deriv (mul_one _))).hasDerivWithinAt

end Trip

variable {l : Ultrafilter (Trial C)}

lemma timely (R : Run l) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l.toFilter, ∀ s ∈ seg,
      0 < (atState R.r i ε s).dt ∧ (atState R.r i ε s).g < 0 := by
  refine eventually_seg ?_
  intro s hs s₀ hs₀ hlim

  have m := lim_horizon R.spin
  let w := (1/2) * (1-s₀)
  have hw : Conv l.toFilter (fun i => radius i (s i)) w :=
    m.mul (hlim.const_sub 1)
  have ha : Conv l.toFilter (fun i => adj R.r i) 0 := by
    have h := ((lim_over R.spin).add
      ((m.post (prim_cont W_cont)).const_mul R.r.ell)).add (R.spin.mul R.limβ)
    rw [Orbit.zero, mul_zero, zero_mul, add_zero, add_zero] at h
    exact h
  have angle_lim : Conv l.toFilter (fun i => angle R.r i (s i)) (phase w) := by
    have hp := (hw.post (prim_cont W_cont)).const_mul R.r.ell
    have h := ((hw.post phase_cont).sub ((R.spin.pow 2).mul R.limβ)).sub
      (R.spin.mul (hp.sub (ha.mul (hlim.const_sub 1))))
    rw [zero_pow (by decide), zero_mul, sub_zero, zero_mul, sub_zero] at h
    exact h
  have corr_lim :
      Conv l.toFilter (fun i => corr R.r i (s i)) ((1/2) * (R.r.ell * W w)) := by
    have h := (m.mul ((hw.post W_cont).const_mul R.r.ell)).sub ha
    rw [sub_zero] at h
    exact h
  have speed_lim : Conv l.toFilter (fun i => speed R.r i (s i)) ((1/2) * T w) := by
    have h := (m.mul (hw.post T_cont)).add (R.spin.mul corr_lim)
    rw [zero_mul, add_zero] at h
    exact h

  let z : State := {
    a := 0
    e := R.r.e
    w := w
    n := R.r.point w
    dt := Orbit.b * ((1/2)*T w) + (H w-1) * (-(1/2)) + ε*0^2
    dw := -(1/2)
    dn := ((1/2)*T w) • R.r.dir w }
  have conv : State.Converges l.toFilter (fun i => atState R.r i ε (s i)) z :=
    ⟨R.spin, R.axis, hw, lim_arc R.src R.dir angle_lim,
     (((R.r.lim_impact R.spin).mul speed_lim).add
       ((R.r.lim_price R.spin hw).mul m.neg)).add ((R.spin.pow 2).const_mul ε),
     m.neg, speed_lim.smul (lim_vel R.src R.dir angle_lim)⟩
  have zm : z.m = 1/2 := neg_neg _
  have model : z.Model R.r := by
    refine ⟨?_, by rarith [zm], rfl, rfl, rfl, ?_, ?_⟩
    · change 0 ≤ (1/2)*(1-s₀)
      rarith [hs₀.2]
    · dsimp only [z, State.u, State.m]
      rarith [bT w]
    · rw [zm]

  have pos : 0 < (1/2) * T w := by rarith [T_pos w]
  have cone := State.upper conv model he
    (ξ := fun i => corr R.r i (s i)) (by rw [zm]; exact corr_lim)
  filter_upwards [speed_lim.eventually (lt_mem_nhds pos), cone] with i h c
  obtain ⟨x, p⟩ := pay R.r i ε _ (le_of_lt h)
  exact c (good _ _ _ _ (hs i)) i.spin.1.ne' x p

end Test

public lemma Run.upper {l : Ultrafilter (Trial C)} (R : Run l) : R.Upper := by
  intro ε he
  filter_upwards [Test.timely R he] with i h
  rw [← Test.cost]
  exact i.wins.wins _ (Test.quick _ _ _ h)

end

/-!
# Compactness of winning trips as spin vanishes

The uniform speed and acceleration bounds in `Trip.Wins` give `C¹` compactness
once we bound costs (use `Run.Upper`). Pass to the limit in the cone and upper
bound; this file does not yet identify the limiting trip.
-/

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

open scoped SmoothBranching.RealLinear

namespace Compact

variable {X : Type} [NormedAddCommGroup X] {ι : Type} {l : Ultrafilter ι}

private def Lip (f : ℝ → X) (a : ℝ) : Prop :=
  ∀ y ∈ seg, ∀ x ∈ seg, ‖f y - f x‖ ≤ a * ‖y - x‖

private lemma lip_nonneg {f : ℝ → X} {a : ℝ} (h : Lip f a) : 0 ≤ a := by
  have e := (norm_nonneg _).trans (h 1 seg_one 0 seg_zero)
  rwa [sub_zero, norm_one, mul_one] at e

private structure PathLim (l : Ultrafilter ι) (F : ι → ℝ → X) (f : ℝ → X) : Prop where
  cont : ContinuousOn f seg
  point : ∀ x ∈ seg, Conv l.toFilter (fun i => F i x) (f x)
  move : ∀ (y : ι → ℝ), (∀ i, y i ∈ seg) → ∀ x ∈ seg, Conv l.toFilter y x →
    Conv l.toFilter (fun i => F i (y i)) (f x)

private lemma lip_limit [ProperSpace X]
    {A B : ι → ℝ} {a b : ℝ} (hA : Conv l.toFilter A a) (hB : Conv l.toFilter B b)
    {F : ι → ℝ → X} (hl : ∀ i, Lip (F i) (A i)) (hn : ∀ i, ∀ x ∈ seg, ‖F i x‖ ≤ B i) :
    ∃ f, PathLim l F f := by
  have ex : ∀ x ∈ seg, ∃ z, Conv l.toFilter (fun i => F i x) z := fun x hx =>
    ultra_bound ((hB.eventually (gt_mem_nhds (show b < b+1 by rarith))).mono
      fun i hi => (hn i x hx).trans (le_of_lt hi))
  choose! f hf using ex
  have lf : Lip f a := fun y hy x hx =>
    le_of_tendsto_of_tendsto' (((hf y hy).sub (hf x hx)).norm) (hA.mul_const _)
      (fun i => hl i y hy x hx)
  have lip : LipschitzOnWith ⟨a, lip_nonneg lf⟩ f seg :=
    .of_dist_le_mul fun y hy x hx => by
      rw [dist_eq_norm, dist_eq_norm]
      exact lf y hy x hx
  refine ⟨f, lip.continuousOn, hf, ?_⟩
  intro y hy x hx hxy
  have h : Conv l.toFilter (fun i => F i (y i) - F i x) 0 := by
    have t := hA.mul (hxy.sub_const x).norm
    rw [sub_self, norm_zero, mul_zero] at t
    exact squeeze_zero_norm (fun i => hl i _ (hy i) x hx) t
  have t := h.add (hf x hx)
  rw [zero_add] at t
  exact t.congr (fun i => sub_add_cancel _ _)

variable [NormedSpace ℝ X]

private def DerPair (f g : ℝ → X) : Prop :=
  ∀ x ∈ seg, HasDerivWithinAt f (g x) seg x

private lemma taylor {f g : ℝ → X} (d : DerPair f g) {a : ℝ} (h : Lip g a)
    {x y : ℝ} (hx : x ∈ seg) (hy : y ∈ seg) :
    ‖f y - f x - (y-x) • g x‖ ≤ (a * ‖y-x‖) * ‖y-x‖ := by
  let K := seg ∩ Metric.closedBall x ‖y-x‖
  have k : Convex ℝ K := (convex_Icc _ _).inter (convex_closedBall _ _)
  have der : ∀ z ∈ K, HasDerivWithinAt
      (fun z => f z - (z-x) • g x) (g z - g x) K z := by
    intro z hz
    have t := (d z hz.1).mono (show K ⊆ seg from inter_subset_left)
    have u := ((hasDerivWithinAt_id z K).sub_const x).smul_const (g x)
    rw [one_smul] at u
    exact t.fun_sub u
  have bound : ∀ z ∈ K, ‖g z - g x‖ ≤ a * ‖y-x‖ :=
    fun z hz => (h z hz.1 x hx).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact hz.2) (lip_nonneg h))
  have est := k.norm_image_sub_le_of_norm_hasDerivWithin_le der bound
    ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
    ⟨hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  rwa [sub_self, zero_smul, sub_zero, sub_right_comm] at est

private lemma pair_limit [ProperSpace X] (F G : ι → ℝ → X)
    {P B A : ι → ℝ} {p b a : ℝ}
    (lp : Conv l.toFilter P p) (lb : Conv l.toFilter B b) (la : Conv l.toFilter A a)
    (der : ∀ i, DerPair (F i) (G i))
    (pos : ∀ i, ∀ x ∈ seg, ‖F i x‖ ≤ P i)
    (vel : ∀ i, ∀ x ∈ seg, ‖G i x‖ ≤ B i)
    (acc : ∀ i, Lip (G i) (A i)) :
    ∃ f g, PathLim l F f ∧ PathLim l G g ∧ DerPair f g := by
  have lip (i : ι) : Lip (F i) (B i) := fun y hy x hx =>
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (der i) (vel i) hx hy
  obtain ⟨f, hf⟩ := lip_limit lb lp lip pos
  obtain ⟨g, hg⟩ := lip_limit la lb acc vel
  refine ⟨f, g, hf, hg, fun x hx => ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have idl : Conv (𝓝[seg] x) (fun y => y) x := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (idl.sub_const x).norm.const_mul a
  rw [sub_self, norm_zero, mul_zero] at lim
  filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds he)] with y hy he'
  have bound := le_of_tendsto_of_tendsto'
    ((((hf.point y hy).sub (hf.point x hx)).sub ((hg.point x hx).const_smul (y-x))).norm)
    ((la.mul_const ‖y-x‖).mul_const ‖y-x‖)
    (fun i => taylor (der i) (acc i) hx hy)
  exact bound.trans (mul_le_mul_of_nonneg_right (le_of_lt he') (norm_nonneg _))

end Compact

variable [Orbit] {C : ℝ} {l : Ultrafilter (Trial C)}

namespace Trial

variable (i : Trial C)

private lemma cost_pos : 0 < i.trip.cost :=
  i.wins.rate 0 seg_zero ▸ i.wins.forward 0 seg_zero

private lemma radial_speed (x : ℝ) (hx : x ∈ seg) : ‖i.trip.dw x‖ ≤ C * i.trip.cost := by
  rlinear [i.wins.speed x hx, norm_nonneg (i.trip.dn x)]

private lemma traverse : horizon i.a ≤ C * i.trip.cost := by
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    i.wins.hasW i.radial_speed seg_zero seg_one
  rw [i.wins.sourceW, i.wins.targetW, sub_zero, norm_one, mul_one] at h
  rlinear [h]

end Trial

namespace Run

variable (R : Run l)

private lemma cost_limit (up : R.Upper) :
    ∃ t, Conv l.toFilter (fun i => i.trip.cost) t ∧ 0 < t ∧ t ≤ baseline 0 := by
  have lim := ((R.spin.post baseline_cont).sub
    ((R.spin.pow 2).mul (R.r.lim_gain R.spin R.limβ))).add ((R.spin.pow 2).const_mul 1)
  rw [zero_pow (by decide), zero_mul, sub_zero, mul_zero, add_zero] at lim
  have hi := up 1 zero_lt_one
  have b : ∀ᶠ i in l.toFilter, ‖i.trip.cost‖ ≤ baseline 0 + 1 := by
    filter_upwards [hi, lim.eventually (gt_mem_nhds (show baseline 0 < baseline 0 + 1 by rarith))]
      with i ui bi
    rw [Real.norm_eq_abs, abs_of_pos i.cost_pos]
    exact ui.trans (le_of_lt bi)
  obtain ⟨t, ht⟩ := ultra_bound b
  refine ⟨t, ht, ?_, le_of_tendsto_of_tendsto ht lim hi⟩
  have p := ge_of_tendsto ht (Eventually.of_forall fun i => i.cost_pos.le)
  have q := le_of_tendsto_of_tendsto' (lim_horizon R.spin) (ht.const_mul C) Trial.traverse
  exact lt_of_le_of_ne p (by intro z; rw [← z, mul_zero] at q; rarith [q])

/-- Limiting trip of the run; we don't require convergence of the time origins. -/
structure Limit (c : Trip) : Prop where
  good : c.Good 0 R.r.p (-R.r.p)
  cheap : c.cost ≤ baseline 0
  move : ∀ (s : Trial C → ℝ), (∀ i, s i ∈ seg) → ∀ x ∈ seg, Conv l.toFilter s x →
    State.Converges l.toFilter
      (fun i => i.trip.state i.a i.e (s i)) (c.state 0 R.r.e x)

lemma Limit.point {R : Run l} {c : Trip} (h : R.Limit c) (x : ℝ) (hx : x ∈ seg) :
    State.Converges l.toFilter (fun i => i.trip.state i.a i.e x) (c.state 0 R.r.e x) :=
  h.move _ (fun _ => hx) _ hx tendsto_const_nhds

lemma Limit.causal {R : Run l} {c : Trip} (h : R.Limit c) (x : ℝ) (hx : x ∈ seg) :
    (c.state 0 R.r.e x).g ≤ 0 :=
  le_of_tendsto (h.point x hx).lim_g (Eventually.of_forall fun i => i.wins.causal x hx)

lemma limit (up : R.Upper) : ∃ c, R.Limit c := by
  obtain ⟨t, ht, tp, tq⟩ := R.cost_limit up
  have hb := ht.const_mul C
  have ha := (ht.pow 2).const_mul C
  have hz := R.spin.post horizon_cont
  obtain ⟨w, dw, hw, hdw, wder⟩ := Compact.pair_limit
    (fun i : Trial C => i.trip.w) (fun i => i.trip.dw)
    hz hb ha (fun i => i.wins.hasW)
    (fun i x hx => by rlinear [i.wins.slab x hx]) Trial.radial_speed
    (fun i x hx y hy => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (i.wins.accel x hx y hy))
  obtain ⟨n, dn, hn, hdn, nder⟩ := Compact.pair_limit
    (fun i : Trial C => i.trip.n) (fun i => i.trip.dn)
    tendsto_const_nhds hb ha (fun i => i.wins.hasN)
    (fun i x hx => norm_unit (i.wins.unit x hx))
    (fun i x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (i.wins.speed x hx))
    (fun i x hx y hy => by
      rw [Real.norm_eq_abs]
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (i.wins.accel x hx y hy))
  let c : Trip := {
    t := fun s => t*s, w := w, n := n,
    dt := fun _ => t, dw := dw, dn := dn }
  have cheap : c.cost ≤ baseline 0 := by
    change t*1 - t*0 ≤ _
    rarith [tq]
  refine ⟨c, ?_, cheap, ?_⟩
  · exact {
      hasT := fun s _ =>
        (((hasDerivAt_id' s).const_mul t).congr_deriv (mul_one t)).hasDerivWithinAt
      hasW := wder
      hasN := nder
      ct := continuousOn_const
      cw := hdw.cont
      cn := hdn.cont
      forward := fun _ _ => tp
      slab := fun s hs =>
        ⟨ge_of_tendsto (hw.point s hs) (Eventually.of_forall fun i => (i.wins.slab s hs).1),
          le_of_tendsto_of_tendsto' (hw.point s hs) hz (fun i => (i.wins.slab s hs).2)⟩
      unit := fun s hs => tendsto_nhds_unique_of_eventuallyEq
        (lim_dot (hn.point s hs) (hn.point s hs)) tendsto_const_nhds
        (Eventually.of_forall fun i => i.wins.unit s hs)
      sourceW := tendsto_nhds_unique_of_eventuallyEq (hw.point 0 seg_zero) hz
        (Eventually.of_forall fun i => i.wins.sourceW)
      targetW := tendsto_nhds_unique_of_eventuallyEq (hw.point 1 seg_one) tendsto_const_nhds
        (Eventually.of_forall fun i => i.wins.targetW)
      sourceN := tendsto_nhds_unique_of_eventuallyEq (hn.point 0 seg_zero) R.src
        (Eventually.of_forall fun i => i.wins.sourceN)
      targetN := tendsto_nhds_unique (hn.point 1 seg_one) R.target
    }
  · intro s hs x hx h
    exact ⟨R.spin, R.axis, hw.move s hs x hx h, hn.move s hs x hx h,
      ht.congr (fun i => (i.wins.rate _ (hs i)).symm),
      hdw.move s hs x hx h, hdn.move s hs x hx h⟩

end Run

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split
