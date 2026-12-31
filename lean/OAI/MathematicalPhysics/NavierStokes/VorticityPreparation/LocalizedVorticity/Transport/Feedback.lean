module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.FluxVolterraEquation
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import Mathlib.Analysis.Complex.Schwarz


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Transport

open Chamber (ViscousTheory)
open scoped FastVector FastVorticity FastNormed

section Closure

variable {L a b s t A g : ℝ} {ν : ℝ → ℂ} {H v w : ℝ → VF} {u : VF}

public theorem Ride.bound (h : Ride L ν v a b u w) (hg : Gain L ν v a b g)
    (hu : SupLe u A) (ht : t ∈ Icc a b) : SupLe (w t) (g * A) :=
  hg.bound_at h.toAdvects (h.start ▸ hu) ht

/-! ## Passive closure -/

public abbrev Converges (a b : ℝ) (ws : ℕ → ℝ → VF) (w : ℝ → VF) :=
  ∀ t ∈ Icc a b, TendstoUniformly (fun n => ws n t) (w t) atTop

structure Route (L : ℝ) (ν : ℝ → ℂ) (vs : ℕ → ℝ → VF) (v : ℝ → VF)
    (a b : ℝ) : Prop where
  course : ∀ n, Course L ν (vs n) a b
  target : Course L ν v a b
  bound : ∃ A, ∀ n, ∀ t ∈ Icc a b, SupLe (vs n t) A
  tendsto : Converges a b vs v

variable {vs ws : ℕ → ℝ → VF}

theorem Converges.ae (h : Converges a b ws w) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc a b)),
      TendstoUniformly (fun n => ws n t) (w t) atTop :=
  (MeasureTheory.ae_restrict_mem measurableSet_Icc).mono fun _ ht => h _ ht

theorem start_lim (ha : ∀ n, ws n a = u) :
    TendstoUniformly (fun n => ws n a) u atTop := by
  simp only [ha]
  exact Metric.tendstoUniformly_iff.mpr (fun _ h => Eventually.of_forall fun _ _ => by simpa)

namespace Route

variable (h : Route L ν vs v a b)
include h

theorem mono (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : Route L ν vs v s t :=
  have sub := Icc_subset_Icc hs ht
  ⟨fun n => (h.course n).mono hs hst ht, h.target.mono hs hst ht,
    h.bound.imp fun _ he n _ hx => he n _ (sub hx), fun _ hx => h.tendsto _ (sub hx)⟩

variable [Chamber.ViscousTheory] [KernelTheory]

theorem move_tendsto (hg : ∀ n, Gain L ν (vs n) a b g) (hu : WellField L u) :
    Converges a b (fun n => move L ν (vs n) a u) (move L ν v a u) := by
  have hw n := (h.course n).ride hu
  obtain ⟨⟨hl, ha⟩, hlim⟩ := Flux.closed .passive h.target.pos h.target.le h.target.visc
    h.target.meas (fun n => (h.course n).meas) h.bound (fun n => (hw n).flux)
    ⟨_, fun n _ ht => (hw n).bound (hg n) (hu.size h.target.pos) ht⟩ h.tendsto.ae
    (start_lim fun n => (hw n).start)
  have he := Flux.unique .passive h.target.pos h.target.le h.target.visc
    h.target.meas (h.target.ride hu).flux hl (vorts_initial.trans ha.symm)
  exact fun t ht => he ht ▸ hlim t ht

theorem gain (hg : ∀ n, Gain L ν (vs n) a b g) : Gain L ν v a b g where
  one_le := (hg 0).one_le
  bound {s t A w} hs hst ht hw hu := by
    have sub := h.mono hs hst ht
    have sg n := (hg n).restrict hs ht
    have hr : Ride L ν v s t (w s) w := ⟨hw, sub.target, rfl⟩
    have hf := hr.slice sub.target.left
    intro x
    rw [hr.eq_move sub.target.right]
    exact le_of_tendsto' ((sub.move_tendsto sg hf t sub.target.right).tendsto_at x).norm
      fun n => ((sub.course n).ride hf).bound (sg n) hu sub.target.right x

end Route

/-! ## Active closure

A flux solution, when data are smooth, supplies the a priori
bound for continuation.
-/

variable [Chamber.ViscousTheory] [KernelTheory]

theorem continue_solution (h : Course L ν H a b) (hu : WellField L u)
    (hw : Flux.Solution L ν (induced L H w) w (Icc a b)) (ha : w a = u)
    (hb : ∀ t ∈ Icc a b, SupLe (w t) A) :
    let c := chamber L ν H 0 a u
    Ride L ν (induced L H c) a b u c ∧ EqOn c w (Icc a b) := by
  intro c
  have eq {t} (ht : t ∈ Icc a b) (hr : Ride L ν (induced L H c) a t u c) :
      EqOn c w (Icc a t) :=
    Flux.unique .active h.pos ht.1 h.visc (h.mono le_rfl ht.1 ht.2).meas hr.flux
      (hw.mono (Icc_subset_Icc_right ht.2)) (hr.start.trans ha.symm)
  have hr := h.chamber_ride hu A fun t ht hr =>
    show SupLe (c t) A from eq ht hr ⟨ht.1, le_rfl⟩ ▸ hb t ht
  exact ⟨hr, eq h.right hr⟩

theorem Route.active_closed {Hs : ℕ → ℝ → VF}
    (h : Route L ν Hs H a b) (hu : WellField L u)
    (hw : ∀ n, Ride L ν (induced L (Hs n) (ws n)) a b u (ws n))
    (hb : ∀ n, ∀ t ∈ Icc a b, SupLe (ws n t) A) :
    let c := chamber L ν H 0 a u
    Ride L ν (induced L H c) a b u c ∧
      Converges a b (fun n => induced L (Hs n) (ws n)) (induced L H c) := by
  intro c
  obtain ⟨⟨hl, ha⟩, hlim⟩ := Flux.closed .active h.target.pos h.target.le h.target.visc
    h.target.meas (fun n => (h.course n).meas) h.bound (fun n => (hw n).flux)
    ⟨_, hb⟩ h.tendsto.ae (start_lim fun n => (hw n).start)
  obtain ⟨hc, he⟩ := continue_solution h.target hu hl ha (fun t ht x =>
    le_of_tendsto' ((hlim t ht).tendsto_at x).norm (fun n => hb n t ht x))
  change EqOn c _ _ at he
  exact ⟨hc, fun t ht => (h.tendsto t ht).add (Flux.bs_tendsto h.target.pos
    (fun n => (hw n).flux.slice t ht) (hc.flux.slice t ht) (he ht ▸ hlim t ht))⟩

end Closure

/-! ## Feedback in chamber computations

In the environment e we're trying to get through the score with datum f.
We have approximate runs J(d), d ranging over a ball around e
(bias in the external velocity). In each corresponding total velocity
V(d), transport f and let Z(d) be the excess over J(d). Suppose BS Z
always lands in a very small part of the bias ball; assume holomorphic
dependence and sup/gain bounds.

We obtain the exact active solution in e, via feeding back d ↦ e + BS Z(d).
Neither completeness of the bias ball nor uniform high regularity is
required. We also compare *any* passenger with that in velocity V(e).
-/

open Metric

section

variable (r : Room) (S : MotionSchedule) (e : Env) (B : Set R3) (u v : ℝ)
  (J : Env → Track) (f : VF) (g η : ℝ)

local notation "ok" => e.Bias r S.I B u v
local notation:max "V " d:max => r.velocity S d (J d)
open SDK (disk)

/-- Criterion for obtaining the exact active solution by feedback
from a family of tracks. Key smallness hypothesis: `charge`. -/
public structure Feedback : Prop where
  pos : 0 < r.L
  le : S.a ≤ S.b
  score : CxRPer ∞ r.L S.H S.I
  base : e.Regular r S.I
  visc : ∃ μ ε, Chamber.Near e.ν univ μ ε
  speed : 0 ≤ u
  grad : 0 ≤ v
  datum : WellField r.L f
  reg {d} : ok d → CxRPer ∞ r.L (J d) S.I
  bound : ∃ A, ∀ ⦃d⦄, ok d → ∀ t ∈ S.I, SupLe (J d t) A
  gain {d} : ok d → Gain r.L d.ν (V d) S.a S.b g
  hol {F} : MapsTo F disk (Set.ofPred ok) → Env.Hol S.I F disk → Track.Hol S.I (J ∘ F) disk
  tiny : 0 < η
  small : η ≤ 1 / 4
  charge {d} : ok d → Gentle B (η * u) (η * v) S.I
    (fun t => biotSavart r.L (move r.L d.ν (V d) S.a f t - J d t))

namespace Feedback

variable {r S e B u v J f g η} {d : Env}
variable (h : Feedback r S e B u v J f g η)
variable {A t : ℝ} {p : VF}

local notation:max "pass " d:max => move r.L e.ν (V d) S.a

include h

theorem center : ok e :=
  (Env.Bias.refl h.base).weaken h.speed h.grad

theorem breeze (hd : ok d) : Course r.L e.ν (S.drift d) S.a S.b :=
  let ⟨_, _, near⟩ := h.visc
  ⟨h.pos, h.le, near.visc, S.drift_regular h.pos h.score hd.regular⟩

theorem amplification (hd : ok d) : Gain r.L e.ν (V d) S.a S.b g :=
  hd.ν ▸ h.gain hd

omit h in
theorem shift (d d' : Env) :
    S.drift d = S.drift d' + (d.w - d'.w) := by
  rw [MotionSchedule.drift, MotionSchedule.drift, add_assoc, add_sub_cancel]

/-! ### Update map T -/

/-- T(d): set the bias to exactly compensate the passive correction. -/
def step (_ : Feedback r S e B u v J f g η) (d : Env) : Env :=
  e.blow fun t => biotSavart r.L (pass d f t - J d t)

local notation "T" => h.step

variable [KernelTheory]

theorem course (hd : ok d) : Course r.L e.ν (V d) S.a S.b :=
  (h.breeze hd).induced' (h.reg hd)

theorem speed_bound : ∃ A, ∀ ⦃d⦄, ok d → ∀ t ∈ S.I, SupLe (V d t) A := by
  obtain ⟨_, hJ⟩ := h.bound
  obtain ⟨A, hH⟩ := (h.breeze h.center).bdd
  refine ⟨_, fun d hd t ht => SupLe.add (A := A + u) ?_ ((hJ hd t ht).bs_chamber h.pos)⟩
  rw [shift d e]
  exact (hH t ht).add (hd.speed t ht)

variable [Chamber.ViscousTheory]

theorem pass_bound (hd : ok d) (hp : WellField r.L p) (hb : SupLe p A) (ht : t ∈ S.I) :
    SupLe (pass d p t) (g * A) :=
  ((h.course hd).ride hp).bound (h.amplification hd) hb ht

theorem pay (hd : ok d) : e.Bias r S.I B (η * u) (η * v) (T d) := by
  have hr := (((h.course hd).ride h.datum).reg.cxRPer h.pos isCompact_Icc).sub (h.reg hd) h.pos
  exact h.base.bias_blow (hr.biotSavart h.pos) (fun t ht => (well_bs (hr.slice t ht) h.pos).div)
    h.pos (hd.ν ▸ h.charge hd)

/-- The passenger from f solves actively with exactly this modified drift. -/
theorem balance (hd : ok d) :
    EqOn (V d) (induced r.L (S.drift e + (d.w - (T d).w)) (pass d f)) S.I := by
  intro t ht
  change S.drift d t + biotSavart r.L (J d t) =
    S.drift e t + (d.w t - (e.w t + biotSavart r.L (pass d f t - J d t))) +
      biotSavart r.L (pass d f t)
  rw [biotSavart_sub (((h.course hd).ride h.datum).slice ht).smooth.continuous
    ((h.reg hd).slice t ht).smooth.continuous (.inl h.pos), ← sub_sub, ← add_sub_assoc,
    sub_add_eq_add_sub, add_sub_assoc, sub_sub_self]
  exact congrArg₂ (· + ·) (congrFun (shift d e) t) rfl

/-! ### Schwarz -/

omit [KernelTheory] [Chamber.ViscousTheory] in
theorem lt : η < 1 := h.small.trans_lt (by norm_num)

theorem maps : MapsTo T (Set.ofPred ok) (Set.ofPred ok) := fun _ hd =>
  (h.pay hd).weaken (mul_le_of_le_one_left h.speed h.lt.le) (mul_le_of_le_one_left h.grad h.lt.le)

theorem iter (n : ℕ) : ok (T^[n] e) := h.maps.iterate n h.center

theorem schwarz (P : Env → C3) (hb : ∀ d, ok d → dist (P d) (P e) ≤ A)
    (hp : ∀ F, MapsTo F disk (Set.ofPred ok) → Env.Hol S.I F disk → DifferentiableOn ℂ (P ∘ F) disk)
    (hd : ok d) :
    dist (P (T d)) (P e) ≤ A * η := by
  obtain ⟨a, s, ha, hn, hs, h0, h1, he⟩ := SDK.dilate_test h.tiny h.lt
  let F z := e.line (T d) (s z)
  have hm : MapsTo F disk (Set.ofPred ok) := by
    intro z hz
    refine ((h.pay hd).line h.pos _).weaken ?_ ?_ <;> rw [← mul_assoc]
    · exact mul_le_of_le_one_left h.speed (he z hz)
    · exact mul_le_of_le_one_left h.grad (he z hz)
  have hf : Env.Hol S.I F disk :=
    SDK.TestEnv.hol_iff.mp (.line .hol_const .hol_const hs)
  have h0 : F 0 = e := by simp [F, h0]
  have h1 : F a = T d := by unfold F; rw [h1]; exact Env.line_one rfl
  have osc : MapsTo (P ∘ F) disk (closedBall ((P ∘ F) 0) A) := by
    rw [Function.comp_apply, h0]; exact fun _ hz => hb _ (hm hz)
  simpa only [Function.comp_apply, h0, h1, dist_zero_right, hn, div_one] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (hp F hm hf) osc ha

/-! ### Holomorphy -/

variable {F : ℂ → Env}

theorem pass_hol (hp : WellField r.L p)
    (hm : MapsTo F disk (Set.ofPred ok)) (hf : Env.Hol S.I F disk) :
    Track.Hol S.I (fun z => pass (F z) p) disk := by
  have hw z (hz : z ∈ disk) := (h.course (hm hz)).ride hp
  refine Flux.hol .passive h.pos h.le ?_ (fun z hz => (hw z hz).flux)
    (fun z hz => (hw z hz).start)
    (fun _ _ => hp.size h.pos) (fun _ => differentiableOn_const _)
  obtain ⟨_, hb⟩ := h.bound
  obtain ⟨_, _, near⟩ := h.visc
  exact {
    isOpen := isOpen_ball
    visc := ⟨_, _, fun _ _ => near⟩
    reg := fun _ hz => (h.course (hm hz)).meas
    bdd_H := h.speed_bound.imp fun _ hV _ hz => hV (hm hz)
    hol_ν := fun _ => differentiableOn_const _
    hol_H := fun t ht x =>
      ((differentiableOn_const _).add (hf.1 t ht x)).add
        (Flux.hol_bs h.pos h.pos isOpen_ball
          (fun _ hz => ((h.reg (hm hz)).slice t ht).of_le bot_le)
          ⟨_, fun _ hz => hb (hm hz) t ht⟩
          (h.hol hm hf t ht) x)
  }

theorem step_hol (hm : MapsTo F disk (Set.ofPred ok)) (hf : Env.Hol S.I F disk) :
    Env.Hol S.I (T ∘ F) disk := by
  refine ⟨fun t ht x => ?_, fun _ => differentiableOn_const _⟩
  obtain ⟨_, hb⟩ := h.bound
  let Z z := pass (F z) f t - J (F z) t
  have hr z (hz : z ∈ disk) : SpatiallyPeriodic 0 r.L (Z z) :=
    ((((h.course (hm hz)).ride h.datum).reg.slice t ht).sub ((h.reg (hm hz)).slice t ht)).of_le bot_le
  exact (differentiableOn_const _).add
    (Flux.hol_bs h.pos h.pos isOpen_ball hr
      ⟨_, fun _ hz => (h.pass_bound (hm hz) h.datum (h.datum.size h.pos) ht).sub
        (hb (hm hz) t ht)⟩
      (fun y => (h.pass_hol h.datum hm hf t ht y).sub (h.hol hm hf t ht y))
      x)

theorem iter_hol (hm : MapsTo F disk (Set.ofPred ok)) (hf : Env.Hol S.I F disk) (n : ℕ) :
    Env.Hol S.I (T^[n] ∘ F) disk := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_assoc]
    exact h.step_hol ((h.maps.iterate n).comp hm) ih

/-! ### Oscillation and closure

Use Schwarz to contract oscillation of the iterates of T: compare
the values at T d and T e by going through the center e.
-/

theorem shrinking (ht : t ∈ S.I) (x : R3) (n : ℕ) :
    ∀ d, ok d → dist ((T^[n] d).w t x) ((T^[n] e).w t x) ≤ u * (1 / 2) ^ n := by
  induction n with
  | zero =>
    intro d hd
    rw [dist_eq_norm, pow_zero, mul_one]
    exact hd.speed t ht x
  | succ n ih =>
    have near {d} := h.schwarz (fun c => (T^[n] c).w t x) ih
      (fun _ hm hf => (h.iter_hol hm hf n).1 t ht x) (d := d)
    intro d hd
    refine (dist_triangle_right ..).trans ((add_le_add (near hd) (near h.center)).trans ?_)
    rw [← mul_add, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.small]) (dist_nonneg.trans (ih d hd))

local notation:max "d[" n "]" => T^[n] e

/-- Along iteration, modified drift converges to the target. -/
theorem residual :
    Route r.L e.ν (fun n => S.drift e + (d[n].w - (T d[n]).w)) (S.drift e) S.a S.b := by
  have hH := h.breeze h.center
  obtain ⟨_, hb⟩ := hH.bdd
  have hd n := (h.maps (h.iter n)).symm.trans (h.iter n)
  exact
    { course := fun n => { hH with
        reg := hH.reg.add ((hd n).regular.reg.sub (hd n).base.reg h.pos) h.pos }
      target := hH
      bound := ⟨_, fun n t ht => (hb t ht).add ((hd n).speed t ht)⟩
      tendsto := by
        intro t ht
        refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
        have lim : Tendsto (fun n : ℕ => u * (1 / 2) ^ n) atTop (𝓝 0) := by
          rw [← mul_zero u]
          exact tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn x
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm,
          ← Function.iterate_succ_apply' T]
        exact (h.shrinking ht x n _ (h.maps h.center)).trans_lt hn }

theorem solve :
    Ride r.L e.ν (wind r S e f) S.a S.b f (run r S e f) ∧
    Route r.L e.ν (fun n => V d[n]) (wind r S e f) S.a S.b := by
  have hv n := h.course (h.iter n)
  have eq n := h.balance (h.iter n)
  obtain ⟨hc, hlim⟩ := h.residual.active_closed h.datum
    (fun n => ((hv n).ride h.datum).congr (eq n).symm)
    (fun n _ => h.pass_bound (h.iter n) h.datum (h.datum.size h.pos))
  exact ⟨hc, hv, hc.course, h.speed_bound.imp (fun _ hb n => hb (h.iter n)), fun t ht =>
    (funext fun n => eq n ht : (fun n => V d[n] t) = _) ▸ hlim t ht⟩

theorem convergence (hp : WellField r.L p) :
    Converges S.a S.b (fun n => pass d[n] p) (probe r S e f p) :=
  h.solve.2.move_tendsto (fun n => h.amplification (h.iter n)) hp

/-! ### Results -/

/-- Obtain uninterrupted solution and gain. -/
public theorem arrive :
    Ride r.L e.ν (wind r S e f) S.a S.b f (run r S e f) ∧
    Gain r.L e.ν (wind r S e f) S.a S.b g :=
  ⟨h.solve.1, h.solve.2.gain fun n => h.amplification (h.iter n)⟩

/-- Convergence (at each time) for passengers. -/
public theorem approximate (hp : WellField r.L p) :
    ∃ ds : ℕ → Env, (∀ n, ok (ds n)) ∧
      Converges S.a S.b (fun n => move r.L (ds n).ν (V (ds n)) S.a p) (probe r S e f p) := by
  refine ⟨_, fun n => h.iter n, ?_⟩
  simp only [(h.iter _).ν]
  exact h.convergence hp

/-- Compare any passenger with its counterpart in the reference velocity V(e). -/
public theorem compare (hp : WellField r.L p) (hb : SupLe p A) (ht : t ∈ S.I) :
    SupLe (probe r S e f p t - pass e p t) (2 * (g * A) * η) := by
  intro x
  let P d := pass d p t x
  have osc d (hd : ok d) : dist (P d) (P e) ≤ 2 * (g * A) := by
    rw [two_mul]
    exact (dist_le_norm_add_norm ..).trans
      (add_le_add (h.pass_bound hd hp hb ht x) (h.pass_bound h.center hp hb ht x))
  have lim := ((h.convergence hp t ht).tendsto_at x).comp (tendsto_add_atTop_nat 1)
  rw [Pi.sub_apply, ← dist_eq_norm]
  refine le_of_tendsto' (lim.dist tendsto_const_nhds) fun n => ?_
  change dist (P d[n + 1]) (P e) ≤ _
  rw [Function.iterate_succ_apply']
  exact h.schwarz P osc (fun _ hm hf => h.pass_hol hp hm hf t ht x) (h.iter n)

end Feedback

end

/-! ## Paying for feedback

For verifying `charge` we need the kernel gradient of a correction.
A convenient form of the logarithmic inequality: even if a rough global
Hölder bound is much larger (by a factor K^1000), for cutoff
radius ≤ K we pay local sup times a log.
-/

public theorem gradient_discount [KernelTheory] {K R m C : ℝ} {f : VF} {x : R3}
    (hc : 1 ≤ C) (hC : singularC 3 newtonC ≤ C)
    (hK : 1 ≤ K) (hr : 0 < R) (hR : R ≤ K)
    (ha : ∀ y ∈ closedBall x R, ‖f y‖ ≤ m)
    (hh : HolderJetOn 0 (9 / 10) 1 f univ (K ^ 1000 * m)) :
    ‖fderiv ℝ (biotSavart R f) x‖ ≤ C * 10000 * (1 + Real.log K) * m := by
  have hd y := hh.dist_le zero_lt_one (mem_univ x) (mem_univ y)
  simp only [div_one] at hd
  rw [biotSavart_eq_conv]
  refine (bsKernel_bound.log_bound hh.jetOn.contDiff.continuous (.self hr)
    (by pay [hK, hr] : 0 < R / K ^ 2000) (by pay [hK, hr]) ha
    (by norm_num : (0 : ℝ) < 9 / 10) (fun y _ => hd y)).2.trans ?_
  rw [div_div_eq_mul_div, mul_comm R, mul_div_cancel_right₀ _ hr.ne', Real.log_pow]
  pay [hC, hc, hK, hR, hr, Real.log_nonneg hK, ha x (mem_closedBall_self hr.le)]

end VorticityPreparation.LocalizedVorticity.Transport

end

end OAI.MathematicalPhysics.NavierStokes
