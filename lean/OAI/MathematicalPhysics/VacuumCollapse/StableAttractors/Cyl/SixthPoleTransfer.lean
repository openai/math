module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleLines
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Tether -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthDecay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# North–south dynamics and slow lines transfer (V B3, C8)

Three components, to be used in order:

1. `persist_poles`: Actual poles close to given reference paths. We use
   `Tether`: every sufficiently long span carries a tube to itself,
   contractively; fixed points give the poles. For global north–south use
   one seam (every angle there not close to the source goes to the sink
   basin in the frozen model). In actual periodic geometry, a trajectory
   not going to the sink must be close to the source at every return,
   hence on the source by backwards contraction.
2. `persist_lines`: Invariant lines in the angular tangent quotient at the
   source. Here specialize to axial freezes. As in V C8.4 we have
   projective contraction by separated frozen rates; again apply
   `Tether.span` and `Tether.periodic_point`. We use fixed cones in fixed
   coordinates: mapping a large cone to a tiny one implies Lipschitz
   contraction on a smaller cone by elementary projective geometry.
   Lines track the frozen eigenlines by looking back through a sufficiently
   long but finite span (at each window); look back relative to the
   time direction contracting projectively near that line. The rate
   increments `step` are additive and limit to the expected ones in each
   window (`HorFreeze.step_cv`, assuming spin comparison).
3. `HasLines.mark`: After averaging and verifying ordering, lift to a mark
   (cf. V C8.4; we need actual modes in scaled phase space). The lines give
   eigenvectors modulo radial momentum in the scaled variational equation;
   radial momentum has multiplier 1, distinct, so we can lift exactly.
   This doesn't affect position components; so the `shadow` slope control
   passes to the modes.

File order 1, 3 (deterministic; does not use axial freezes), 2.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Real Filter Topology Metric Ray
open Tether -- internal

/-! ## Pole persistence and basins -/

-- begin internal

/-! ### Lifting periodic angles to orbits -/

def directions (g : GField) : Process (Phase 3) :=
  ⟨Flows g 0, dflow g⟩

theorem regular_directions (g : GField) : Tether.Regular (directions g) where
  join f := ⟨Flows.dtrans f, Flows.dchange f⟩
  trans f := Flows.dflow_trans f
  diff f := Flows.diff_dflow f
  chain f f' := ContinuousLinearMap.ext (Flows.ddflow_trans f f')

theorem orbit_of_direction {g : GField} {L} (pos : 0 < L) (p : Periodic g L)
    {x} (traj : Trajectory (directions g) x) (per : Function.Periodic x L) :
    ∃ N, IsOrbit g L N ∧ ∀ t, dir (N.p t) = x t := by
  let z := x 0
  let f := factor g 0 L z
  have flows (t) : Flows g 0 0 t z := (traj 0 t).1
  have ret : dflow g 0 L z = z :=
    (traj 0 L).2.trans (by simpa only [zero_add] using per 0)
  have hz := (flows L).freq_dflow
  rw [ret] at hz
  refine ⟨⟨fun t => flow g 0 0 t z, -(Real.log f/L)⟩,
    ⟨sol_flow.mono (fun t _ => flows t), ?_⟩, fun t => (traj 0 t).2⟩
  intro t
  have lp : 0 < f := (flows L).factor_pos
  have fl : flow g 0 L (t+L) = flow g 0 0 t := by
    simpa only [zero_add] using p.flow 0 t
  dsimp only
  rw [neg_neg, div_mul_cancel₀ _ pos.ne', Real.exp_log lp,
    ← (flows L).flow_change (flows (t+L)), fl,
    (flows L).flow_eq_dil, ret, hz, mul_one, (flows t).flow_dil lp]

-- end internal

/-- Lifting periodic angles to orbits. -/
public theorem HorCycle.orbit {s : Side} {g : GField} {L : ℝ} {h : Horizon}
    (cy : HorCycle s g L h) (n : ℝ → X 3) (hn : ∀ t, n t ∈ shell 3)
    (hp : Function.Periodic n L)
    (hf : ∀ t u, horFlow s g h t u (n t) = n u) :
    ∃ N, IsOrbit g L N ∧ N.On s h ∧ N.ang = n := /-impl-/ by
  let z := fun t => horLift s h t (n t)
  have ne t := ne_zero_of_mem_shell (hn t)
  have traj : Trajectory (directions g) z := fun a b =>
    ⟨(cy.liftSeg a b (ne a)).2.flows, (cy.h2.dflow_lift cy.g2 a b (ne a)).trans (by rw [hf])⟩
  obtain ⟨N, o, h⟩ := orbit_of_direction cy.pos cy.periodic traj
    (by intro a; unfold z; rw [hp _, cy.horPeriodic.lift])
  have e : N.ang = n := by
    funext t
    change ang (dir (N.p t)).1 = n t
    rw [h]
    exact (cy.h2.ang_lift (mem_univ _) (ne t)).trans (ang_of_mem (hn t))
  refine ⟨N, o, fun t => ?_, e⟩
  rw [e]
  exact ⟨hn t, h t⟩

-- begin internal

/-! ### Basin criterion from one good seam -/

section Seam

variable {g : GField} {h : Horizon} {L : ℝ}

def Hyperbolic (g : GField) (h : Horizon) (d : Side) (P : Orbit) :=
  ∃ b < (0 : ℝ), ∃ B : ℝ, ∀ t u, 0 ≤ d.sign*(u-t) →
    ‖fderiv ℝ (horFlow .inner g h t u) (P.ang t)‖ ≤ B*exp (b*(d.sign*(u-t)))

structure StablePole (g : GField) (L : ℝ) (h : Horizon) (d : Side)
    (P : Orbit) (ρ : ℝ) : Prop where
  orbit : IsOrbit g L P
  on : P.On .inner h
  hyper : Hyperbolic g h d P
  basin : ∀ ε > (0 : ℝ), ∃ D : ℝ, ∀ t u θ, dist θ (P.ang t) < ρ →
    D ≤ d.sign*(u-t) → dist (horFlow .inner g h t u θ) (P.ang u) < ε

/-- At the seam time every angle is either near B or can reach near A. -/
def Sees (g : GField) (h : Horizon) (A B : Orbit) (r s : ℝ) :=
  ∀ θ ∈ shell 3, dist θ (B.ang 0) < s ∨
    ∃ u, dist (horFlow .inner g h 0 u θ) (A.ang u) < r

theorem global_basin (cy : HorCycle .inner g L h)
    {A B : Orbit} {d e : Side} {r s : ℝ}
    (pa : StablePole g L h d A r)
    (pb : StablePole g L h e B s)
    (sees : Sees g h A B r s)
    {l : Filter ℝ} (lim : Tendsto (fun u => d.sign*u) l atTop)
    (t) (θ) (m : θ ∈ shell 3) (ne : θ ≠ B.ang t) :
    Tendsto (fun u => dist (horFlow .inner g h t u θ) (A.ang u)) l (𝓝 0) := by
  obtain ⟨D, hD⟩ := pb.basin _ (dist_pos.mpr ne)
  -- a seam where B-basin membership would give too much contraction
  obtain ⟨k, hk⟩ : ∃ k : ℤ, D ≤ e.sign*(t-k*L) := by
    obtain ⟨k, h⟩ := long_echo e (D-e.sign*t) cy.pos
    refine ⟨-k, ?_⟩
    rwa [Int.cast_neg, neg_mul, sub_neg_eq_add, mul_add, ← sub_le_iff_le_add']
  rcases sees _ (cy.ok.mem t (k*L) m) with small | ⟨u, enters⟩
  · have eB := pb.orbit.ang_periodic.zsmul k 0
    rw [zsmul_eq_mul, zero_add] at eB
    rw [← eB] at small
    have h := hD _ _ _ small hk
    rw [cy.ok.symm _ _ m] at h
    exact False.elim (lt_irrefl _ h)
  have p := periodic_sub_z (cy.horPeriodic.hor_flow cy.periodic .inner)
    (k*L) (u+k*L) k
  rw [sub_self, add_sub_cancel_right] at p
  have eA := pa.orbit.ang_periodic.zsmul k u
  rw [zsmul_eq_mul] at eA
  have ne := ne_zero_of_mem_shell m
  rw [p, cy.ok.trans _ _ _ ne, ← eA] at enters
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨T, hT⟩ := pa.basin ε hε
  filter_upwards [lim.eventually (eventually_ge_atTop (T+d.sign*(u+k*L)))] with b hb
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg,
    ← cy.ok.trans t (u+k*L) b ne]
  exact hT _ _ _ enters (by rwa [mul_sub, le_sub_iff_add_le])

theorem from_seam (cy : HorCycle .inner g L h)
    {N S : Orbit} {r s : ℝ}
    (pn : StablePole g L h .inner N r)
    (ps : StablePole g L h .outer S s)
    (ne : N.ang 0 ≠ S.ang 0)
    (f : Sees g h S N s r) (b : Sees g h N S r s) :
    NorthSouth g L h N S := by
  refine {
    north := pn.orbit
    south := ps.orbit
    liftN := pn.on
    liftS := ps.on
    distinct := fun t he => ne (by rw [← pn.orbit.hor pn.on t 0, he, ps.orbit.hor ps.on])
    hyperN := ?_
    hyperS := ?_
    emanate := global_basin cy pn ps b (by
      simp only [Side.sign, neg_mul, one_mul]; exact tendsto_neg_atBot_atTop)
    arrive := global_basin cy ps pn f (by simp only [Side.sign, one_mul]; exact tendsto_id)
  }
  · simpa only [Hyperbolic, Side.sign, neg_mul, one_mul, neg_sub, sub_nonneg] using pn.hyper
  · simpa only [Hyperbolic, Side.sign, one_mul, sub_nonneg] using ps.hyper

/-! ### Stable poles from tracked angles -/

def angles (g : GField) (h : Horizon) : Process (X 3) :=
  ⟨fun _ _ θ => θ ≠ 0, horFlow .inner g h⟩

theorem HorCycle.regular_angles (cy : HorCycle .inner g L h) :
    Tether.Regular (angles g h) where
  join ne := ⟨fun _ => ne, fun _ => ne_zero_of_mem_shell (cy.h2.flow_mem cy.g2 _ _ ne)⟩
  trans ne _ := cy.ok.trans _ _ _ ne
  diff ne := cy.ok.diff _ _ ne
  chain ne _ := cy.ok.diff_trans _ _ _ ne

theorem stable_pole (cy : HorCycle .inner g L h)
    {d : Side} {x} (traj : Trajectory (angles g h) x) (per : Function.Periodic x L)
    {ρ v B} (pos : 0 < ρ) (neg : v < 0) (bp : 0 < B)
    (basin : Basin d (angles g h) x ρ v B) :
    ∃ P, StablePole g L h d P ρ ∧ P.ang = x := by
  have go (a b) : horFlow .inner g h a b (x a) = x b := (traj a b).2
  obtain ⟨P, o, on, rfl⟩ := cy.orbit x
    (fun a => by rw [← go a a]; exact cy.h2.flow_mem cy.g2 _ _ (traj a a).1) per go
  have self (t) := mem_closedBall_self (x := P.ang t) pos.le
  refine ⟨P, ⟨o, on, ⟨v, neg, B, fun t u l => (basin t u l _ (self _)).2⟩, ?_⟩, rfl⟩
  intro ε ep
  obtain ⟨D, late⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and
    (eventually_small_exp neg B (div_pos ep pos)))
  refine ⟨D, ?_⟩
  intro t u θ m l
  obtain ⟨le, lt⟩ := late _ l
  rw [← go t u]
  exact ((basin t u le).lip cy.regular_angles m.le (self t)).trans_lt
    ((mul_le_mul_of_nonneg_left m.le (mul_pos bp (exp_pos _)).le).trans_lt
      ((lt_div_iff₀ pos).mp lt))

end Seam

/-! ### Pole persistence -/

section Persistence

variable {g : ℋ GField} {h : ℋ Horizon} {L : ℋ ℝ}
  {n : ℋ (ℝ → X 3)} {d : Side}

/-- Comparison to moving hyperbolic poles. -/
def PoleTests (g : ℋ GField) (h : ℋ Horizon) (d : Side) (n : ℋ (ℝ → X 3)) :=
  ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ x, Cv (t-c) x) ∧
    ∃ g₀ L₀ h₀, HorFreeze .inner g h c g₀ L₀ h₀ ∧
      ∃ P : Orbit, IsOrbit g₀ L₀ P ∧ P.On .inner h₀ ∧
        Hyperbolic g₀ h₀ d P ∧ RefPole n c P

theorem PoleTests.guide (cmp : PoleTests g h d n) (cy : Ev (HorCycle .inner g L h)) :
    Guide d (angles g h) n 1 := by
  refine ⟨.all zero_lt_one, cy.mono fun cy => cy.regular_angles, ?_⟩
  intro t
  obtain ⟨c, center, g₀, L₀, h₀, f, P, o, on, ⟨v, neg, B, bound⟩, rp⟩ := cmp t
  obtain ⟨_, tr⟩ := f.trace
  obtain ⟨D, late⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and
    (eventually_small_exp neg B (by norm_num : (0 : ℝ) < 0.5)))
  refine ⟨c, center, D, ?_⟩
  intro a b x y ca cb _
  have ne := ne_zero_of_mem_shell (on x).1
  constructor
  · apply tighter_one.mpr
    have cv := (tr.flow ca cb (rp ca) ne).val
    rw [o.hor on] at cv
    rw [← dist_self (P.ang y)]
    exact cv.dist (rp cb)
  · intro θ near
    have cv : Cv θ (P.ang x) :=
      (rp ca).congr_dist ((tighter_one.mp near).congr_ev (.all (dist_comm ..)))
    refine ⟨cv.ev (eventually_ne_nhds ne), _, (tr.flow_diff ca cb cv ne).norm, fun far => ?_⟩
    obtain ⟨le, lt⟩ := late _ far
    exact (bound x y le).trans_lt lt

theorem PoleTests.persist (cmp : PoleTests g h d n)
    (cy : Ev (HorCycle .inner g L h))
    (per : Ev (Function.Periodic n L)) :
    ∃ ρ > (0 : ℝ), ∃ P : ℋ Orbit, Ev (StablePole g L h d P ρ) ∧
      ∀ t : ℋ ℝ, Cv (dist (P.ang t) (n t)) 0 := by
  have guide := cmp.guide cy
  obtain ⟨x, traj, near⟩ := guide.track (L := L) (by
    evt [cy, per]
    exact ⟨cy.pos, per, cy.horPeriodic.hor_flow cy.periodic _⟩)
  obtain ⟨ρ, pos, v, neg, B, bp, bound⟩ := guide.stable near
  have ex : Ev (∃ P, StablePole g L h d P ρ ∧ P.ang = x) := by
    evt [cy, traj, bound]
    rw [mul_one] at bound
    exact stable_pole cy traj.1 traj.2 pos neg bp bound
  obtain ⟨P, pole⟩ := Ev.exists_iff.mp ex
  refine ⟨ρ, pos, P, pole.mono And.left, fun t => ?_⟩
  exact (tighter_one.mp (near t)).congr_ev (pole.mono fun h => by rw [h.2])

theorem Sees.persist {g₀ : GField} {L₀ : ℝ} {h₀ : Horizon}
    (seam : HorFreeze .inner g h 0 g₀ L₀ h₀)
    {r s : ℝ} {A B : ℋ Orbit} {A₀ B₀ : Orbit}
    {l : Filter ℝ} [l.NeBot]
    (arrive : ∀ θ ∈ shell 3, θ ≠ B₀.ang 0 →
      Tendsto (fun u => dist (horFlow .inner g₀ h₀ 0 u θ) (A₀.ang u)) l (𝓝 0))
    (ca : ∀ u : ℝ, Cv (A.ang u) (A₀.ang u))
    (cb : Cv (B.ang 0) (B₀.ang 0)) (rp : 0 < r) (sp : 0 < s) :
    Ev (Sees g h A B r s) := by
  unfold Sees
  refine Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun m => ?_
  obtain ⟨θ₀, m₀, hθ⟩ := exists_cv_mem (isCompact_shell 3) m
  by_cases he : θ₀ = B₀.ang 0
  · exact (cv_lt (hθ.dist cb) (by rwa [he, dist_self])).mono fun h => Or.inl h
  obtain ⟨u, hu⟩ := ((arrive θ₀ m₀ he).eventually (gt_mem_nhds rp)).exists
  obtain ⟨_, tr⟩ := seam.trace
  have c (x : ℝ) : Cv (x-0) x := by rw [sub_zero]; exact cv_const
  have f := (tr.flow (c 0) (c u) hθ (ne_zero_of_mem_shell m₀)).val
  exact (cv_lt (f.dist (ca u)) hu).mono fun h => Or.inr ⟨u, h⟩

end Persistence

-- end internal

/-- North–south persistence from pole comparisons. `n` and `s` are
reference angle paths, periodic (unit length as customary; the latter
assumption isn't needed). The local windows need only match hyperbolic
poles; one window fixed at time zero should match a full north–south
system. Obtain true poles, close at every time. -/
public theorem persist_poles {g : ℋ GField} {L : ℋ ℝ} {h : ℋ Horizon}
    (cy : Ev (HorCycle .inner g L h))
    (n s : ℋ (ℝ → X 3))
    (_unit : Ev (∀ t, n t ∈ shell 3 ∧ s t ∈ shell 3))
    (period : Ev (Function.Periodic n L ∧ Function.Periodic s L))
    (freezes : ∀ t : ℋ ℝ, ∃ (c : ℋ ℝ) (a : ℝ), Cv (t-c) a ∧
      ∃ g₀ L₀ h₀, HorFreeze .inner g h c g₀ L₀ h₀ ∧
      ∃ N S, HyperPair g₀ L₀ h₀ N S ∧ RefPole n c N ∧ RefPole s c S)
    (seam : ∃ g₀ L₀ h₀, HorFreeze .inner g h 0 g₀ L₀ h₀ ∧
      ∃ N S, NorthSouth g₀ L₀ h₀ N S ∧ RefPole n 0 N ∧ RefPole s 0 S) :
    ∃ N S : ℋ Orbit, Ev (NorthSouth g L h N S) ∧
      ∀ t : ℋ ℝ, Cv (N.ang t - n t) 0 ∧ Cv (S.ang t - s t) 0 := /-impl-/ by
  -- Track each reference path.
  have tn : PoleTests g h .inner n := by
    intro t
    obtain ⟨c, a, ht, g₀, L₀, h₀, f, N, S, p, rn, _⟩ := freezes t
    refine ⟨c, ⟨a, ht⟩, g₀, L₀, h₀, f, N, p.north, p.liftN, ?_, rn⟩
    simpa only [Hyperbolic, Side.sign, neg_mul, one_mul, neg_sub, sub_nonneg] using p.hyperN
  have ts : PoleTests g h .outer s := by
    intro t
    obtain ⟨c, a, ht, g₀, L₀, h₀, f, N, S, p, _, rs⟩ := freezes t
    refine ⟨c, ⟨a, ht⟩, g₀, L₀, h₀, f, S, p.south, p.liftS, ?_, rs⟩
    simpa only [Hyperbolic, Side.sign, one_mul, sub_nonneg] using p.hyperS
  obtain ⟨rn, np, N, pn, near_n⟩ := tn.persist cy (Ev.and_iff.mp period).1
  obtain ⟨rs, sp, S, ps, near_s⟩ := ts.persist cy (Ev.and_iff.mp period).2

  -- Globalize using one good seam.
  obtain ⟨g₀, L₀, h₀, f, N₀, S₀, ns, refn, refs⟩ := seam
  have c (x : ℝ) : Cv (x-0) x := by rw [sub_zero]; exact cv_const
  have cn (x : ℝ) : Cv (N.ang x) (N₀.ang x) :=
    (refn (c x)).congr_dist ((near_n x).congr_ev (.all (dist_comm ..)))
  have cs (x : ℝ) : Cv (S.ang x) (S₀.ang x) :=
    (refs (c x)).congr_dist ((near_s x).congr_ev (.all (dist_comm ..)))
  have see_f := Sees.persist f (ns.arrive 0) cs (cn 0) sp np
  have see_b := Sees.persist f (ns.emanate 0) cn (cs 0) np sp
  have ne := cv_gt ((cn 0).dist (cs 0)) (dist_pos.mpr (ns.distinct 0))
  refine ⟨N, S, ?_, fun t => ?_⟩
  · evt [cy, pn, ps, ne, see_f, see_b]
    exact from_seam cy pn ps (dist_pos.mp ne) see_f see_b
  · constructor <;> apply tendsto_iff_dist_tendsto_zero.mpr
    · simpa only [dist_zero_right, ← dist_eq_norm] using near_n t
    · simpa only [dist_zero_right, ← dist_eq_norm] using near_s t

/-! ## From lines to marks -/

section Increments
variable {g : GField} {L : ℝ} {h : Horizon} {N S : Orbit} {W : Lines}

public theorem IsOrbit.red_add (o : IsOrbit g L N) (t u v : ℝ) :
    red g N t u + red g N u v = red g N t v := /-impl-/ by
  have a := (o.flows t u).to_dir
  have b := (o.flows t v).to_dir
  have h := a.factor_trans (a.dchange b)
  rw [o.dflow] at h
  rw [red, red, red, ← h, Real.log_mul (o.flows u v).to_dir.factor_pos.ne' a.factor_pos.ne']
  exact (neg_add_rev _ _).symm

public theorem IsOrbit.red_period (o : IsOrbit g L N) (t : ℝ) :
    red g N t (t+L) = N.κ * L := /-impl-/ by
  rw [red, o.log_period, neg_mul, neg_neg]

-- begin internal

/-! ### Tangent quotient chart -/

theorem slope_factor {θ : X 3} (m : θ ∈ shell 3) (ok : θ 0 ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 3 → F} (diff : DifferentiableAt ℝ f θ)
    (radial : ∀ x, f (ang x) = f x) (v : X 3) :
    fderiv ℝ f θ (X.cons 0 (slopeCoord θ v)) = fderiv ℝ f θ v := by
  have kill : fderiv ℝ f θ θ = 0 := by
    have diff' : DifferentiableAt ℝ f (ang θ) := by rwa [ang_of_mem m]
    rw [← funext radial, fderiv_chain diff' (differentiableAt_ang (ne_zero_of_mem_shell m)),
      fderiv_ang_of_mem m, tanPart, dot_of_mem_shell m, one_smul, sub_self, map_zero]
  have v' : X.cons 0 (slopeCoord θ v) = v - (v 0 / θ 0) • θ := by
    apply X.ext_tail
    · rw [X.cons_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ok, sub_self]
    · rw [X.tail_cons, X.tail_sub, X.tail_smul]
      rfl
  rw [v', map_sub, map_smul, kill, smul_zero, sub_zero]

theorem jacobi_linear (g h N t u) : IsLinearMap ℝ (jacobi g h N t u) := by
  constructor
  · intro x y
    have e : X.cons 0 (x+y) = X.cons 0 x + X.cons 0 y := by rw [← X.cons_add, zero_add]
    unfold jacobi slopeCoord
    rw [e, map_add, X.tail_add, Pi.add_apply, add_div, add_smul, add_sub_add_comm]
  · intro c x
    have e : X.cons 0 (c • x) = c • X.cons 0 x := by rw [← X.cons_smul, mul_zero]
    unfold jacobi slopeCoord
    rw [e, map_smul, X.tail_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      mul_smul, smul_sub]

structure ChartPole (g : GField) (L : ℝ) (h : Horizon) (N : Orbit) : Prop where
  cy : HorCycle .inner g L h
  orbit : IsOrbit g L N
  on : N.On .inner h
  focused : ∀ t, ‖(N.p t).1 - focus‖ < 0.01

namespace ChartPole

variable (cp : ChartPole g L h N)
include cp

theorem ne (t) : N.ang t ≠ 0 := ne_zero_of_mem_shell (cp.on t).1

theorem ok (t) : N.ang t 0 ≠ 0 := by
  intro e
  have p := congrFun (len_smul_ang (N.p t).1) 0
  change len (N.p t).1 • N.ang t 0 = _ at p
  rw [e, smul_zero] at p
  have small := (norm_le_pi_norm ((N.p t).1 - focus) 0).trans_lt (cp.focused t)
  rw [Pi.sub_apply, ← p, focus, X.cons_zero, zero_sub, norm_neg, Real.norm_eq_abs] at small
  norm_num at small

theorem jc_trans (a b c y) :
    jacobi g h N b c (jacobi g h N a b y) = jacobi g h N a c y := by
  have d := cp.cy.ok.diff_trans a b c (cp.ne a)
  rw [cp.orbit.hor cp.on] at d
  unfold jacobi
  rw [slope_factor (cp.on b).1 (cp.ok b) (cp.cy.ok.diff _ _ (cp.ne b))
    (cp.cy.h2.flow_ang _ _), ← d]
  rfl

theorem jc_per (t u) :
    jacobi g h N (t+L) (u+L) = jacobi g h N t u := by
  funext y
  rw [jacobi, jacobi, cp.cy.horPeriodic.hor_flow cp.cy.periodic,
    cp.orbit.ang_periodic, cp.orbit.ang_periodic]

theorem stretch_trans (l : HasLines g L h N W) (t u v i) :
    stretch g h N W t u i * stretch g h N W u v i = stretch g h N W t v i := by
  change _ = jacobi g h N t v (W i t) i
  rw [← cp.jc_trans t u v, l.invariant i t u, (jacobi_linear ..).map_smul, Pi.smul_apply]
  rfl

theorem stretch_self (l : HasLines g L h N W) (t i) :
    stretch g h N W t t i = 1 := by
  apply mul_left_cancel₀ (l.pos i t t).ne'
  rw [cp.stretch_trans l, mul_one]

end ChartPole

theorem HasLines.spin_cont (l : HasLines g L h N W) (o : IsOrbit g L N) :
    Continuous (fun t => spin g t (N.p t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨ht, _⟩ := good_null.mp (o.sol.good t (mem_univ _))
  exact (spin_cAt (k := 1) ht.smooth ht.temporal (l.neg t).ne).continuousAt.comp
    (f := fun x => (x, N.p x))
    (continuousAt_id.prodMk ((continuousOn_univ.mp o.sol.continuousOn).continuousAt))

theorem HasLines.spinInc_eq (l : HasLines g L h N W) (o : IsOrbit g L N) (a b) :
    spinInc g a b (dir (N.p a)) = ∫ t in a..b, spin g t (N.p t) := by
  unfold spinInc
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [o.dflow]
  exact spin_dil g t (l.neg t).ne (inv_pos.mpr (o.freq_pos t))

-- end internal

/-- Full additivity of all four rate increments. -/
public theorem HasLines.step_add (l : HasLines g L h N W)
    (cy : HorCycle .inner g L h) (o : IsOrbit g L N) (ho : N.On .inner h)
    (t u v : ℝ) :
    step g h N W t u + step g h N W u v = step g h N W t v := /-impl-/ by
  have cp : ChartPole g L h N := ⟨cy, o, ho, l.focused⟩
  have log (i) :
      Real.log (stretch g h N W t u i) + Real.log (stretch g h N W u v i) =
        Real.log (stretch g h N W t v i) := by
    rw [← Real.log_mul (l.pos i t u).ne' (l.pos i u v).ne', cp.stretch_trans l]
  unfold step
  simp only [l.spinInc_eq o]
  funext i
  fin_cases i
  · exact o.red_add t u v
  · exact log 0
  · exact log 1
  · have c := l.spin_cont o
    exact intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable t u) (c.intervalIntegrable u v)

-- begin internal

/-! ### Lifting the slow Floquet modes to scaled full phase space -/

variable {κ : ℝ} {z : ℝ → Phase 3}

/-- Correct an eigenvector mod radial by addition of a radial vector.
Position components along the flow are unchanged. -/
theorem Scaled.correct (s : Scaled g L κ z) (v : Phase 3) {r : ℝ} (ne : r ≠ 1)
    (err : fderiv ℝ dir (z 0) (jump g κ z 0 L v - r • v) = 0) :
    ∃ w, jump g κ z 0 L w = r • w ∧
      ∀ t, (jump g κ z 0 t w).1 = (jump g κ z 0 t v).1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, jump g κ z 0 L v - r • v = a • radialMap (z 0) :=
    ⟨_, radial_of_fderiv_dir_eq_zero (s.ne 0) err⟩
  let c := a/(r-1)
  have e : r*c = a+c := by
    rw [← sub_eq_iff_eq_add, ← sub_one_mul, mul_comm]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  refine ⟨v + c • radialMap (z 0), ?_, fun t => ?_⟩
  · have p : z L = z 0 := by simpa only [zero_add] using s.periodic 0
    rw [map_add, map_smul, s.jump_radial, p, smul_add, smul_smul, e, add_smul,
      sub_eq_iff_eq_add'.mp ha, add_assoc]
  · rw [map_add, map_smul, s.jump_radial, radialMap_eq, Prod.fst_add, Prod.smul_fst,
      smul_zero, add_zero]

theorem narrow_smul {a : ℝ} (pos : 0 < a) {x : X 2} {i j : Fin 2}
    (h : |x j| < 0.1 * x i) : |(a • x) j| < 0.1 * (a • x) i := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos pos, mul_left_comm 0.1]
  exact mul_lt_mul_of_pos_left h pos

/-- Lift angular tangent vectors in the quotient chart to phase space. -/
def frontLift (h : Horizon) (N : Orbit) (t : ℝ) (y : X 2) :=
  fderiv ℝ (horLift .inner h t) (N.ang t) (X.cons 0 y)

namespace ChartPole

variable (cp : ChartPole g L h N)
include cp

theorem liftDiff (t) : DifferentiableAt ℝ (horLift .inner h t) (N.ang t) :=
  (cp.cy.h2.reg_lift (j := 1) le_rfl (mem_univ t) (cp.ne t)).right.diff1

theorem frontLift_fst (t y) :
    X.tail (frontLift h N t y).1 = shadow h N t y := by
  have e := (cp.liftDiff t).hasFDerivAt.fst.fderiv
  change fderiv ℝ (horPos h t) (N.ang t) = _ at e
  rw [shadow, e]
  rfl

theorem lift_move (a t y) :
    fderiv ℝ (dflow g a t) (dir (N.p a)) (frontLift h N a y) =
      frontLift h N t (jacobi g h N a t y) := by
  rw [frontLift, frontLift, jacobi,
    slope_factor (cp.on t).1 (cp.ok t) (cp.liftDiff t) (cp.cy.h2.lift_ang t),
    (cp.on a).2, cp.cy.h2.diff_dflow_lift cp.cy.g2 a t (cp.ne a),
    cp.orbit.hor cp.on]

variable (l : HasLines g L h N W) (s : Scaled g L κ z)
    (dir_eq : ∀ t, dir (z t) = dir (N.p t))

include l s dir_eq

/-- A vector projecting correctly for all time (hence a monodromy
eigenvector modulo radial momentum). -/
theorem projected (i) :
    ∃ v, ∀ t, fderiv ℝ dir (z t) (jump g κ z 0 t v) =
      stretch g h N W 0 t i • frontLift h N t (W i t) := by
  refine ⟨dilMap (freq (z 0)) (frontLift h N 0 (W i 0)), fun t => ?_⟩
  rw [← s.ddflow, ← ContinuousLinearMap.comp_apply, ← s.ddflow_dir,
    dir_eq, cp.lift_move, l.invariant]
  unfold frontLift
  rw [← map_smul, ← X.cons_smul, mul_zero]

theorem lifted_mode (i) (ne : stretch g h N W 0 L i ≠ 1) :
    ∃ w, jump g κ z 0 L w = stretch g h N W 0 L i • w ∧
      ∀ t, X.tail (jump g κ z 0 t w).1 =
        stretch g h N W 0 t i • shadow h N t (W i t) := by
  obtain ⟨v, hv⟩ := cp.projected l s dir_eq i
  obtain ⟨w, e, p⟩ := s.correct v ne (by
    have zero := hv 0
    rw [jump_self, cp.stretch_self l, one_smul] at zero
    have last := hv (0+L)
    unfold frontLift at last
    rw [s.periodic, cp.cy.horPeriodic.lift, cp.orbit.ang_periodic, l.periodic, zero_add] at last
    rw [map_sub, map_smul, zero, last, frontLift, sub_self])
  refine ⟨w, e, fun t => ?_⟩
  rw [p, ← fderiv_dir_fst (s.ne t), hv, Prod.smul_fst, X.tail_smul, cp.frontLift_fst]

/-- Scale the lifted mode to normalize the initial position component,
then take out exponential growth at the mean rate. -/
theorem periodic_mode (i) (b : ℝ) (pos : 0 < b)
    (rate : b = L⁻¹ * Real.log (stretch g h N W 0 L i)) :
    ∃ y : ℝ → Phase 3, Function.Periodic y L ∧
      (∀ t, HasDerivAt y (fderiv ℝ (drive g κ t) (z t) (y t) - b • y t) t) ∧
      (y 0).1 i.succ = 1 ∧
      ∀ j : Fin 2, j ≠ i → ∀ t, |(y t).1 j.succ| < 0.1 * (y t).1 i.succ := by
  have e : stretch g h N W 0 L i = exp (b*L) := by
    rw [rate, mul_right_comm, inv_mul_cancel₀ cp.cy.pos.ne', one_mul,
      exp_log (l.pos i 0 L)]
  obtain ⟨w, hw, tail⟩ := cp.lifted_mode l s dir_eq i (by
    rw [e]; exact (one_lt_exp_iff.mpr (mul_pos pos cp.cy.pos)).ne')
  rw [e] at hw
  let c := shadow h N 0 (W i 0) i
  have hc : 0 < c := by
    obtain ⟨j, ne⟩ := exists_ne i
    exact pos_of_mul_pos_right ((abs_nonneg _).trans_lt (l.shadow i j ne 0)) (by norm_num)
  have mode := s.reduced cp.cy.periodic (a := 0) (b := b) (w := w) (by rwa [zero_add]) c⁻¹
  simp only [sub_zero] at mode
  refine ⟨_, mode.1, mode.2, ?_, ?_⟩
  · change X.tail (_ • jump g κ z 0 0 w).1 i = 1
    rw [Prod.smul_fst, X.tail_smul, tail, cp.stretch_self l, one_smul,
      Pi.smul_apply, mul_zero, exp_zero, mul_one]
    exact inv_mul_cancel₀ hc.ne'
  · intro j ne t
    change |X.tail (_ • jump g κ z 0 t w).1 j| < 0.1 * X.tail (_ • jump g κ z 0 t w).1 i
    rw [Prod.smul_fst, X.tail_smul, tail, smul_smul]
    exact narrow_smul (mul_pos (mul_pos (inv_pos.mpr hc) (exp_pos _)) (l.pos ..))
      (l.shadow i j ne t)

end ChartPole

theorem HasLines.scaled (l : HasLines g L h N W) (o : IsOrbit g L N) :
    ∃ z, Scaled g L N.κ z ∧ (z 0).2 0 = -1 ∧
      (∀ t, dir (z t) = dir (N.p t)) ∧
      (∀ t, ‖(z t).1 - focus‖ < 0.01) ∧
      (∀ t, (z t).2 0 < 0) ∧
      ∀ t, spin g t (z t) = spin g t (N.p t) := by
  let c := -((N.p 0).2 0)⁻¹
  let a := fun t => c * exp (N.κ*t)
  have pos (t) : 0 < a t :=
    mul_pos (neg_pos.mpr (inv_neg''.mpr (l.neg 0))) (exp_pos _)
  refine ⟨fun t => dil (a t) (N.p t), ⟨?_, ?_, ?_⟩, ?_,
    fun t => dir_dil (pos _) _, l.focused, ?_,
    fun t => spin_dil g t (l.neg t).ne (pos _)⟩
  · exact fun t => (o.sol.good t (mem_univ _)).to_dil (pos t)
  · intro t
    have dz := (o.sol.deriv t (mem_univ _)).hasDerivAt univ_mem
    have da : HasDerivAt a (N.κ * a t) t := by
      simpa only [sub_zero] using exponent_scale_der c N.κ 0 t
    exact dil_rhs_der dz da (pos _)
  · intro t
    dsimp only [a]
    rw [o.shift, ← dil_mul, mul_assoc, ← exp_add, mul_add, neg_mul N.κ, add_neg_cancel_right]
  · change (c * exp (N.κ*0)) * (N.p 0).2 0 = -1
    rw [mul_zero, exp_zero, mul_one]
    exact (neg_mul ..).trans (congrArg Neg.neg (inv_mul_cancel₀ (l.neg 0).ne))
  · exact fun t => mul_neg_of_pos_of_neg (pos t) (l.neg t)

theorem HasLines.angle (l : HasLines g L h N W) (o : IsOrbit g L N)
    (cy : HorCycle .inner g L h) :
    ∃ a : ℝ → ℝ, Function.Periodic a L ∧ a 0 = 0 ∧
      ∀ t, HasDerivAt a (spin g t (N.p t) - (meanRates g L h N W).ω) t := by
  let f := fun t => spin g t (N.p t)
  let ω := (meanRates g L h N W).ω
  have eq : ω * L = ∫ t in (0 : ℝ)..L, f t := by
    change (L⁻¹ * spinInc g 0 L (dir (N.p 0))) * L = _
    rw [mul_right_comm, inv_mul_cancel₀ cy.pos.ne', one_mul, l.spinInc_eq o]
  have p : Function.Periodic f L := by
    intro t
    unfold f
    rw [cy.periodic.spin, o.shift, spin_dil g t (l.neg t).ne (exp_pos _)]
  have c : Continuous f := l.spin_cont o
  refine ⟨fun t => (∫ u in (0 : ℝ)..t, f u) - ω*t, ?_, ?_, fun t => ?_⟩
  · intro t
    dsimp only
    rw [p.intervalIntegral_add_eq_add _ _ c.intervalIntegrable, zero_add, ← eq,
      mul_add, add_sub_add_right_eq_sub]
  · simp only [intervalIntegral.integral_same, mul_zero, sub_self]
  · exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter ..) c.continuousAt).sub
      (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω)

theorem NorthSouth.replace {P : Orbit} (ns : NorthSouth g L h N S)
    (o : IsOrbit g L P) (dir_eq : ∀ t, dir (P.p t) = dir (N.p t)) :
    NorthSouth g L h P S := by
  have e : P.ang = N.ang := by
    funext t
    change ang (dir (P.p t)).1 = _
    rw [dir_eq]
    rfl
  exact {
    north := o
    south := ns.south
    liftN := fun t => by rw [e, dir_eq]; exact ns.liftN t
    liftS := ns.liftS
    distinct := by rw [e]; exact ns.distinct
    hyperN := by rw [e]; exact ns.hyperN
    hyperS := ns.hyperS
    emanate := by rw [e]; exact ns.emanate
    arrive := by rw [e]; exact ns.arrive
  }

theorem HorCycle.markDomain (cy : HorCycle .inner g L h) : MarkDomain g L :=
  ⟨cy.pos, cy.periodic, fun x m => (cy.good.good x
    (tube_mem.mpr ((tube_mem.mp m).trans (by norm_num)))).of_le (by decide)⟩

-- end internal

/-- Build a mark from oriented lines. -/
public theorem HasLines.mark (l : HasLines g L h N W)
    (cy : HorCycle .inner g L h)
    (ns : NorthSouth g L h N S)
    (ord : (meanRates g L h N W).Ordered) :
    ∃ m : Mark, IsMark g L m ∧ m.v = meanRates g L h N W ∧
      NorthSouth g L h m.orbit S ∧
      ∀ t, dir (m.orbit.p t) = dir (N.p t) := /-impl-/ by
  let v := meanRates g L h N W
  have cp : ChartPole g L h N := ⟨cy, ns.north, ns.liftN, l.focused⟩
  have k : v.κ = N.κ := by
    change L⁻¹ * red g N 0 L = _
    have r := ns.north.red_period 0
    rw [zero_add] at r
    rw [r, mul_comm N.κ, inv_mul_cancel_left₀ cy.pos.ne']
  have b (i) : v.b i = L⁻¹ * Real.log (stretch g h N W 0 L i) := by
    fin_cases i <;> rfl
  obtain ⟨z, s, nz, dir_eq, focus, neg, spin_eq⟩ := l.scaled ns.north
  rw [← k] at s
  choose y py dy ny slope using fun i =>
    cp.periodic_mode l s dir_eq i (v.b i) (ord.bottom i) (b i)
  obtain ⟨a, pa, na, da⟩ := l.angle ns.north cy
  let m : Mark := ⟨v, fun t => (z t, (fun i => y i t), a t)⟩
  have mark : IsMark g L m := by
    refine ⟨?_, ?_, nz, ny, na, focus, neg, slope, ord⟩
    · intro t
      exact Prod.ext (s.periodic t) (Prod.ext (funext fun i => py i t) (pa t))
    · intro t
      have d : HasDerivAt a (spin g t (z t) - v.ω) t := by rw [spin_eq]; exact da t
      exact (s.deriv t).prodMk ((hasDerivAt_pi.mpr fun i => dy i t).prodMk d)
  have eq (t) : dir (m.orbit.p t) = dir (N.p t) :=
    (dir_dil (exp_pos _) _).trans (dir_eq t)
  exact ⟨m, mark, rfl, ns.replace (mark.orbit cy.markDomain) eq, eq⟩

end Increments

/-! ## Constructing invariant lines -/

-- begin internal

/-! ### Projective cones -/

section Cones

variable {i : Fin 2} {x : X 2}

def basePt (i : Fin 2) : X 2 := Pi.single i 1

/-- Slope section in a cone. -/
def face (i : Fin 2) (r : ℝ) := {x : X 2 | x i = 1} ∩ closedBall (basePt i) r

theorem face_compact (i r) : IsCompact (face i r) :=
  (isCompact_closedBall ..).inter_left
    (isClosed_eq (continuous_apply _) continuous_const)

theorem face_mono {r t} (le : r ≤ t) : face i r ⊆ face i t :=
  fun _ h => ⟨h.1, closedBall_subset_closedBall le h.2⟩

theorem widen : face i 0.25 ⊆ face i 2 := face_mono (by norm_num)

theorem face_of_coord {r : ℝ} (rp : 0 ≤ r) (one : x i = 1)
    (small : ∀ j, j ≠ i → |x j| ≤ r) : x ∈ face i r := by
  refine ⟨one, (dist_pi_le_iff rp).mpr fun j => ?_⟩
  by_cases h : j = i
  · rw [h, one, basePt, Pi.single_eq_same, dist_self]
    exact rp
  · rw [basePt, Pi.single_eq_of_ne h, Real.dist_0_eq_abs]
    exact small _ h

theorem coord_of_face {r} (m : x ∈ face i r) {j} (ne : j ≠ i) :
    |x j| ≤ r := by
  have l := (dist_le_pi_dist _ _ j).trans (mem_closedBall.mp m.2)
  rwa [basePt, Pi.single_eq_of_ne ne, Real.dist_0_eq_abs] at l

def slopeVec (i : Fin 2) (v : X 2) : X 2 := (v i)⁻¹ • v

variable {v : X 2}

theorem slope_one (pos : 0 < v i) : slopeVec i v i = 1 :=
  inv_mul_cancel₀ pos.ne'

theorem slope_eq (pos : 0 < v i) : v i • slopeVec i v = v :=
  smul_inv_smul₀ pos.ne' _

theorem slope_smul {a : ℝ} (ne : a ≠ 0) (v : X 2) :
    slopeVec i (a • v) = slopeVec i v := by
  rw [slopeVec, slopeVec, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
    inv_smul_smul₀ ne]

theorem slope_cv {v : ℋ (X 2)} {w} (cv : Cv v w) (pos : 0 < w i) :
    Cv (slopeVec i v) (slopeVec i w) :=
  ((cv.apply_nhds i).inv₀ pos.ne').smul cv

/-- Large cone goes into small cone with positive sign. -/
def Pinch (i : Fin 2) (J : X 2 → X 2) :=
  ∀ x ∈ face i 2, 0 < J x i ∧ slopeVec i (J x) ∈ face i 0.25

theorem face_near {x y} (mx : x ∈ face i 0.25) (my : y ∈ face i 0.25) :
    dist x y ≤ 0.5 :=
  (dist_triangle_right _ _ _).trans
    ((add_le_add (mem_closedBall.mp mx.2) (mem_closedBall.mp my.2)).trans (by norm_num))

/-- Central projection maps a segment to a segment. From the lower
denominator end extend the segment a fixed distance, still in the big
cone. The extension has *at least* its share of projected length. -/
theorem Pinch.lip {J} (p : Pinch i J) (lin : IsLinearMap ℝ J)
    {x y} (mx : x ∈ face i 0.25) (my : y ∈ face i 0.25) :
    dist (slopeVec i (J x)) (slopeVec i (J y)) ≤ 0.5 * dist x y := by
  wlog le : J x i ≤ J y i generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this my mx (le_of_not_ge le)
  by_cases he : x = y
  · rw [he, dist_self, dist_self, mul_zero]
  have dp := dist_pos.mpr he
  let t := (dist x y)⁻¹
  have tp : 0 < t := inv_pos.mpr dp
  let z := x + t • (x-y)
  have mz : z ∈ face i 2 := by
    refine ⟨show z i = 1 from ?_, mem_closedBall.mpr ((dist_triangle z x _).trans ?_)⟩
    · have ox : x i = 1 := mx.1
      have oy : y i = 1 := my.1
      unfold z
      rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ox, oy, sub_self, smul_zero, add_zero]
    · have d : dist z x = 1 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg tp.le,
          ← dist_eq_norm, inv_mul_cancel₀ dp.ne']
      rw [d]
      exact (add_le_add le_rfl (mem_closedBall.mp mx.2)).trans (by norm_num)
  -- `z` is in the domain of pinching too. Compute the projected extension.
  obtain ⟨xp, xm⟩ := p _ (widen mx)
  obtain ⟨yp, _⟩ := p _ (widen my)
  obtain ⟨zp, zm⟩ := p _ mz
  let s := slopeVec i
  have j : J z = J x + t • (J x - J y) := by
    unfold z; rw [lin.map_add, lin.map_smul, lin.map_sub]
  have ji : J z i = J x i + t * (J x i - J y i) := by rw [j]; rfl
  have zy : J z i ≤ J y i := by
    rw [ji]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp.le
      (sub_nonpos.mpr le))).trans le
  have eq : J z i • (s (J z) - s (J x)) =
      t • (J y i • (s (J x) - s (J y))) := by
    unfold s
    rw [smul_sub, slope_eq zp, ji, add_smul, mul_smul, sub_smul, slope_eq xp,
      smul_sub (J y i), slope_eq yp, j, add_sub_add_left_eq_sub, ← smul_sub,
      sub_sub_sub_cancel_left]
  -- Take norms; the projected extension has length at most 0.5.
  have e := congrArg Norm.norm eq
  simp only [norm_smul, Real.norm_of_nonneg tp.le, Real.norm_of_nonneg zp.le,
    Real.norm_of_nonneg yp.le, ← dist_eq_norm] at e
  rw [mul_comm, ← inv_mul_le_iff₀ dp]
  apply le_of_mul_le_mul_left _ yp
  rw [mul_left_comm, ← e]
  exact mul_le_mul zy (face_near zm xm) dist_nonneg yp.le

variable {g : GField} {h : Horizon} {L : ℝ} {N : Orbit}
    (cp : ChartPole g L h N) {a b c : ℝ}

structure Coherent (g : GField) (L : ℝ) (h : Horizon) (N : Orbit)
    (i : Fin 2) (x : ℝ → X 2) : Prop where
  periodic : Function.Periodic x L
  mem : ∀ a, x a ∈ face i 0.25
  pos : ∀ a b, 0 < jacobi g h N a b (x a) i
  slope : ∀ a b, slopeVec i (jacobi g h N a b (x a)) = x b

include cp

theorem project_trans (i : Fin 2) (a b c) (x) :
    jacobi g h N b c (slopeVec i (jacobi g h N a b x)) =
      (jacobi g h N a b x i)⁻¹ • jacobi g h N a c x := by
  rw [slopeVec, (jacobi_linear ..).map_smul, cp.jc_trans]

theorem Pinch.trans (p : Pinch i (jacobi g h N a b)) (q : Pinch i (jacobi g h N b c)) :
    Pinch i (jacobi g h N a c) := by
  intro x m
  obtain ⟨pos, m'⟩ := p _ m
  have h := q _ (widen m')
  rw [project_trans cp, slope_smul (inv_pos.mpr pos).ne', Pi.smul_apply,
    smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr pos)] at h
  exact h

/-- Get an oriented invariant line, staying in the small cone. -/
theorem coherent_line (d : Side) (D : ℝ)
    (pinch : ∀ a b, D ≤ d.sign*(b-a) → Pinch i (jacobi g h N a b)) :
    ∃ x, Coherent g L h N i x := by
  let f := fun a b x => slopeVec i (jacobi g h N a b x)
  obtain ⟨x, p, m, move⟩ := periodic_point d D (fun _ => face i 0.25) f cp.cy.pos
    (fun _ => rfl) (fun a b => by unfold f; rw [cp.jc_per])
    (fun _ => ⟨basePt i, Pi.single_eq_same .., mem_closedBall_self (by norm_num)⟩)
    (fun _ => (face_compact ..).isComplete)
    (fun a b h _ m => (pinch a b h _ (widen m)).2)
    (fun a b h _ m _ n => (pinch a b h).lip (jacobi_linear ..) m n)
    (by
      intro a b c ab _ x m
      unfold f
      rw [project_trans cp, slope_smul (inv_pos.mpr (pinch a b ab _ (widen m)).1).ne'])
  have short (a b) : 0 < jacobi g h N a b (x a) i ∧ f a b (x a) = x b := by
    obtain ⟨t, ta, tb⟩ := earlier d D a b
    have pos := inv_pos.mpr (pinch _ _ ta _ (widen (m t))).1
    rw [← move _ _ ta]
    unfold f
    rw [project_trans cp, Pi.smul_apply, slope_smul pos.ne']
    exact ⟨mul_pos pos (pinch _ _ tb _ (widen (m t))).1, move _ _ tb⟩
  exact ⟨x, p, m, fun a b => (short a b).1, fun a b => (short a b).2⟩

omit cp in
theorem HasLines.coherent {W} (l : HasLines g L h N W) (i) :
    Coherent g L h N i (W i) := by
  refine ⟨l.periodic i, fun a => face_of_coord (by norm_num) (l.norm i a)
    (fun j ne => (l.slope i j ne a).le.trans (by norm_num)), l.pos i, fun a b => ?_⟩
  unfold slopeVec
  change (stretch _ _ _ _ _ _ _)⁻¹ • _ = _
  rw [l.invariant, inv_smul_smul₀ (l.pos i a b).ne']

omit cp

/-! ### Pinching in a frozen model -/

def sideLine (i : Fin 2) : Side := if i = 0 then .inner else .outer

variable {w : Fin 2 → X 2} {b₀ : X 2}
  (ax : Axial g h N w b₀)

include ax

theorem Axial.weight_gap {j} (ne : j ≠ i) :
    (b₀ j - b₀ i) * (sideLine i).sign < 0 := by
  fin_cases i <;> fin_cases j
  · exact False.elim (ne rfl)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr ax.gap) (neg_neg_of_pos zero_lt_one)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr ax.gap) zero_lt_one
  · exact False.elim (ne rfl)

theorem Axial.good (i) : w i ∈ face i 0.1 :=
  face_of_coord (by norm_num) (ax.norm i) fun j ne => (ax.slope i j ne).le

theorem Axial.leading {j} (ne : j ≠ i) (m : x ∈ face i 2) :
    0 < 1 - w j i * x j := by
  apply sub_pos.mpr
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_mul (ax.slope j i ne.symm).le (coord_of_face m ne)
    (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)

/-- Frozen eigenlines: the leading term of the rescaled return map.
Multiply by a fixed determinant (positive). -/
theorem Axial.leading_term {j} (ne : j ≠ i) (m : x ∈ face i 2) (t u) :
    (exp (-(b₀ i * (u-t))) * (1 - w j i * w i j)) • Cyl.jacobi g h N t u x =
      (1 - w j i * x j) • w i +
      ((x j - w i j) * exp ((b₀ j - b₀ i) * (u-t))) • w j := by
  have split : (1 - w j i * w i j) • x =
      (1 - w j i * x j) • w i + (x j - w i j) • w j := by
    have either (k : Fin 2) : k = i ∨ k = j := by omega
    have one : x i = 1 := m.1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases either k with rfl | rfl
    · rw [one, ax.norm]; ring
    · rw [ax.norm]; ring
  have lin := jacobi_linear g h N t u
  rw [mul_smul, ← lin.map_smul, split, lin.map_add, lin.map_smul, lin.map_smul,
    ax.jacobi, ax.jacobi, smul_add]
  simp only [smul_smul]
  rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one,
    mul_left_comm (exp _), ← exp_add, sub_mul (b₀ j), neg_add_eq_sub]

/-- On a long frozen span the leading term dominates and gives the projective limit. -/
theorem axial_long (i) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, ∀ t u, D ≤ (sideLine i).sign*(u-t) → ∀ x ∈ face i 2,
      0 < jacobi g h N t u x i ∧ dist (slopeVec i (jacobi g h N t u x)) (w i) < ε := by
  refine Eventually.exists (f := atTop) (eventually_of_follows fun D top => ?_)
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro t u le x m
  obtain ⟨j, ne⟩ := exists_ne i
  have long : Follows ((sideLine i).sign*(u-t)) atTop := tendsto_atTop_mono' _ le top
  have e : Cv (exp ((b₀ j - b₀ i) * (u-t))) 0 := by
    have c : Cv (exp (((b₀ j - b₀ i) * (sideLine i).sign) *
        ((sideLine i).sign*(u-t)))) 0 :=
      tendsto_exp_atBot.comp (long.const_mul_atTop_of_neg (ax.weight_gap ne))
    simpa only [mul_assoc, Side.sign_cancel] using c
  obtain ⟨x₀, m₀, hx⟩ := exists_cv_mem (face_compact _ _) m
  let r : ℋ ℝ := exp (-(b₀ i * (u-t))) * (1 - w j i * w i j)
  have rp : Ev (0 < r) := .all (mul_pos (exp_pos _)
    (ax.leading ne (face_mono (by norm_num) (ax.good i))))
  let k := 1 - w j i * x₀ j
  have kp : 0 < k := ax.leading ne m₀
  have cv : Cv (r • jacobi g h N t u x) (k • w i) := by
    have hxj := hx.apply_nhds j
    have raw : Cv _ _ :=
      (((hxj.const_mul (w j i)).const_sub 1).smul_const (w i)).add
        (((hxj.sub_const (w i j)).mul e).smul_const (w j))
    rw [mul_zero, zero_smul, add_zero] at raw
    exact raw.congr_ev (m.mono fun h => (ax.leading_term ne h t u).symm)
  have pos' : 0 < (k • w i) i := by rwa [Pi.smul_apply, ax.norm, smul_eq_mul, mul_one]
  have s := slope_cv cv pos'
  rw [slope_smul kp.ne', slopeVec, ax.norm, inv_one, one_smul] at s
  evt [rp, cv_gt (cv.apply_nhds i) pos', s.ev (Metric.ball_mem_nhds _ pos)] with rp lead small
  rw [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left rp] at lead
  rw [slope_smul rp.ne'] at small
  exact ⟨lead, small⟩

end Cones

-- end internal

/-! ### Persistent lines and increments -/

section Slow
variable {g : ℋ GField} {L : ℋ ℝ} {h : ℋ Horizon} {N : ℋ Orbit}
  (cy : Ev (HorCycle .inner g L h))
  (north : Ev (IsOrbit g L N ∧ N.On .inner h))

include cy north

section LocalFreeze
variable {c : ℋ ℝ} {g₀ : GField} {L₀ : ℝ} {h₀ : Horizon} {N₀ : Orbit}
  (hf : HorFreeze .inner g h c g₀ L₀ h₀)
  (on₀ : IsOrbit g₀ L₀ N₀ ∧ N₀.On .inner h₀)
  (refpole : RefPole N.ang c N₀)

include hf on₀ refpole

-- begin internal

omit hf on₀ refpole in
theorem north_seg (t u : ℋ ℝ) : Ev (Seg g t u (dir (N.p t))) := by
  evt [cy, north]
  rw [(north.2 t).2]
  exact cy.liftSeg t u (ne_zero_of_mem_shell (north.2 t).1)

-- end internal

-- `cy` here for uniform API of the three limit results.

set_option linter.unusedSectionVars false in
public theorem HorFreeze.dir_cv {t : ℋ ℝ} {a : ℝ} (ht : Cv (t-c) a) :
    Cv (dir (N.p t)) (dir (N₀.p a)) := /-impl-/ by
  obtain ⟨_, tr⟩ := hf.trace
  rw [(on₀.2 a).2]
  have lift := tr.liftCv (hf.cycle.h2.of_le (by decide)) ht (refpole ht)
    (ne_zero_of_mem_shell (on₀.2 a).1)
  exact lift.congr_ev (north.mono fun h => (h.2 t).2.symm)

public theorem HorFreeze.red_cv {t u : ℋ ℝ} {a b : ℝ}
    (ht : Cv (t-c) a) (hu : Cv (u-c) b) :
    Cv (red g N t u) (red g₀ N₀ a b) := /-impl-/ by
  have seg := north_seg cy north t u
  obtain ⟨s, _, cv⟩ := hf.rays.ray ht hu (hf.dir_cv cy north on₀ refpole ht)
    (seg.mono fun h => h.1) (seg.mono fun h => h.2)
  exact (cv.log s.flows.factor_pos.ne').neg

-- begin internal

section
open Extensions

variable {w : Fin 2 → X 2} {b : X 2} (ax : Axial g₀ h₀ N₀ w b)
include ax
omit cy north

theorem jacobi_cv {t u : ℋ ℝ} {t₀ u₀ : ℝ} (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀)
    {x : ℋ (X 2)} {x₀} (hx : Cv x x₀) :
    Cv (jacobi g h N t u x) (jacobi g₀ h₀ N₀ t₀ u₀ x₀) := by
  obtain ⟨_, tr⟩ := hf.trace
  have a := refpole hu
  have ne : N₀.ang u₀ 0 ≠ 0 := by rw [ax.axis, X.cons_zero]; exact one_ne_zero
  have v := (tr.flow_diff ht hu (refpole ht)
    (ne_zero_of_mem_shell (on₀.2 t₀).1)).clm_apply
      ((tendsto_const_nhds (x := (0 : ℝ))).xcons hx)
  exact v.xtail.sub (((v.apply_nhds 0).div (a.apply_nhds 0) ne).smul a.xtail)

theorem cone_late (i : Fin 2) {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℝ, ∀ {t u : ℋ ℝ} {t₀ u₀ : ℝ}, Cv (t-c) t₀ → Cv (u-c) u₀ →
      D ≤ (sideLine i).sign*(u₀-t₀) →
      Ev (∀ x ∈ face i 2, 0 < jacobi g h N t u x i ∧
        dist (slopeVec i (jacobi g h N t u x)) (w i) < ε) := by
  obtain ⟨D, hD⟩ := axial_long ax i pos
  refine ⟨D, ?_⟩
  intro t u t₀ u₀ ht hu long
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun m => ?_
  obtain ⟨x₀, m₀, hx⟩ := exists_cv_mem (face_compact ..) m
  obtain ⟨lead, small⟩ := hD _ _ long _ m₀
  have cv := jacobi_cv hf on₀ refpole ax ht hu hx
  exact (cv_gt (cv.apply_nhds i) lead).and
    (cv_lt ((slope_cv cv lead).dist tendsto_const_nhds) small)

theorem pinch_window (i : Fin 2) :
    ∃ D : ℝ, ∀ {t u : ℋ ℝ} {t₀ u₀ : ℝ}, Cv (t-c) t₀ → Cv (u-c) u₀ →
      D ≤ (sideLine i).sign*(u₀-t₀) → Ev (Pinch i (jacobi g h N t u)) := by
  obtain ⟨D, hD⟩ := cone_late hf on₀ refpole ax i (by norm_num : (0 : ℝ) < 0.05)
  refine ⟨D, ?_⟩
  intro t u t₀ u₀ ht hu long
  evt [hD ht hu long] with h
  intro x m
  obtain ⟨p, s⟩ := h x m
  exact ⟨p, slope_one p,
    (dist_triangle _ _ _).trans ((add_le_add s.le (mem_closedBall.mp (ax.good i).2)).trans
      (by norm_num))⟩

theorem line_cv {i} {x : ℋ (ℝ → X 2)} (coh : Ev (Coherent g L h N i x))
    {u : ℋ ℝ} {u₀} (hu : Cv (u-c) u₀) :
    Cv (x u) (w i) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨D, hD⟩ := cone_late hf on₀ refpole ax i e
  obtain ⟨a, le, _⟩ := earlier (sideLine i) D u₀ u₀
  have ha : Cv ((a+c)-c) a := by simp only [add_sub_cancel_right]; exact cv_const
  change Ev (dist (x u) (w i) < ε)
  evt [coh, hD ha hu le] with coh h
  rw [← coh.slope (a+c) u]
  exact (h _ (widen (coh.mem _))).2

omit cy north refpole in
theorem shadow_axis (a : ℝ) (v : X 2) :
    ∃ r > (0 : ℝ), shadow h₀ N₀ a v = r • v := by
  have m := (on₀.2 a).1
  have ne := ne_zero_of_mem_shell m
  let hh := hf.cycle.h2
  have cp : ChartPole g₀ L₀ h₀ N₀ := ⟨hf.cycle, on₀.1, on₀.2, ax.focused⟩
  have nz : (horLift .inner h₀ a (N₀.ang a)).1 ≠ 0 := hh.pos_ne (mem_univ _) ne
  have tail (w) : X.tail (tanPart (N₀.ang a) w) = X.tail w := by
    rw [tanPart, X.tail_sub, X.tail_smul, ax.axis, X.tail_cons, smul_zero, sub_zero]
  have e := congrArg X.tail (hh.diff_ang_lift le_rfl (mem_univ a) ne (X.cons 0 v))
  have p := len_pos.mpr nz
  rw [fderiv_ang nz, hh.ang_lift (mem_univ _) ne, ang_of_mem m, fderiv_ang_of_mem m,
    X.tail_smul, tail, tail, X.tail_cons, inv_smul_eq_iff₀ p.ne'] at e
  rw [← cp.frontLift_fst]
  exact ⟨_, p, e⟩

theorem shadow_cv {t : ℋ ℝ} {a} (ht : Cv (t-c) a)
    {x : ℋ (X 2)} {x₀} (hx : Cv x x₀) :
    ∃ r > (0 : ℝ), Cv (shadow h N t x) (r • x₀) := by
  obtain ⟨_, tr⟩ := hf.trace
  have jet := tr.lift ht (refpole ht) (ne_zero_of_mem_shell (on₀.2 a).1)
  have pos : CvJet 1 (horPos h t) (N.ang t) (horPos h₀ a) (N₀.ang a) :=
    jet.fst.right
  obtain ⟨r, p, eq⟩ := shadow_axis hf on₀ ax a x₀
  refine ⟨r, p, ?_⟩
  rw [← eq]
  unfold shadow
  exact ((pos.fderiv_cv le_rfl).clm_apply
    ((tendsto_const_nhds (x := (0 : ℝ))).xcons hx)).xtail

include cy north

theorem local_position {t : ℋ ℝ} {a} (ht : Cv (t-c) a) :
    Ev (‖(N.p t).1 - focus‖ < 0.01 ∧ (N.p t).2 0 < 0) := by
  have neg : (dir (N₀.p a)).2 0 < 0 := by
    have p := hf.cycle.h2.lift_sign (by decide) (mem_univ a)
      (ne_zero_of_mem_shell (on₀.2 a).1)
    rw [← (on₀.2 a).2, Side.sign, neg_mul, one_mul, neg_pos, ax.axis] at p
    simpa only [X.dot_tail, X.cons_zero, X.tail_cons, mul_one, dotProduct_zero, add_zero] using p
  have dirc := hf.dir_cv cy north on₀ refpole ht
  refine (cv_lt (dirc.fst_nhds.sub_const focus).norm (ax.focused a)).and ?_
  have n := cv_lt (dirc.snd_nhds.apply_nhds 0) neg
  evt [north, n]
  exact lt_of_not_ge fun ge => n.not_ge (mul_nonneg (inv_pos.mpr (north.1.freq_pos t)).le ge)

omit cy north

theorem local_slope {i} {x : ℋ (ℝ → X 2)} (coh : Ev (Coherent g L h N i x))
    {u : ℋ ℝ} {u₀} (hu : Cv (u-c) u₀) {j} (ne : j ≠ i) :
    Ev (|x u j| < 0.1 ∧
      |shadow h N u (x u) j| < 0.1 * shadow h N u (x u) i) := by
  have cv := line_cv hf on₀ refpole ax coh hu
  obtain ⟨_, p, sh⟩ := shadow_cv hf on₀ refpole ax hu cv
  refine (cv_lt (cv.apply_nhds j).abs (ax.slope i j ne)).and ?_
  apply Filter.Tendsto.eventually_lt (sh.apply_nhds j).abs ((sh.apply_nhds i).const_mul _)
  apply narrow_smul p
  rw [ax.norm, mul_one]
  exact ax.slope i j ne

end

-- end internal

/-- Step limit when the frozen poles are axial. -/
public theorem HorFreeze.step_cv {w : Fin 2 → X 2} {b : X 2} (ax : Axial g₀ h₀ N₀ w b)
    (sp : SpinCmp g c g₀ N₀)
    {W : ℋ Lines} (lines : Ev (HasLines g L h N W))
    {t u : ℋ ℝ} {t₀ u₀ : ℝ} (ht : Cv (t-c) t₀) (hu : Cv (u-c) u₀) :
    Cv (step g h N W t u)
      ![red g₀ N₀ t₀ u₀, b 0 * (u₀-t₀), b 1 * (u₀-t₀),
        spinInc g₀ t₀ u₀ (dir (N₀.p t₀))] := /-impl-/ by
  have seg := north_seg cy north t u
  have ed := hf.dir_cv cy north on₀ refpole ht
  have spin := sp ht hu ed (seg.mono fun h => h.1) (seg.mono fun h => h.2)
  have st (i) : Cv (Real.log (stretch g h N W t u i)) (b i * (u₀-t₀)) := by
    have cv := line_cv hf on₀ refpole ax (lines.mono fun h => h.coherent i) ht
    have sc := (jacobi_cv hf on₀ refpole ax ht hu cv).apply_nhds i
    rw [ax.jacobi, Pi.smul_apply, ax.norm, smul_eq_mul, mul_one] at sc
    rw [← Real.log_exp (b i * (u₀-t₀))]
    exact sc.log (exp_pos _).ne'
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hf.red_cv cy north on₀ refpole ht hu
  · exact st 0
  · exact st 1
  · exact spin

end LocalFreeze

/-- Given an orbit tracking axial frozen poles, find oriented invariant lines. -/
public theorem persist_lines
    (freeze : ∀ t : ℋ ℝ, ∃ (c : ℋ ℝ) (a : ℝ), Cv (t-c) a ∧
      ∃ g₀ L₀ h₀, HorFreeze .inner g h c g₀ L₀ h₀ ∧
      ∃ N₀ : Orbit, IsOrbit g₀ L₀ N₀ ∧ N₀.On .inner h₀ ∧ RefPole N.ang c N₀ ∧
      ∃ w b, Axial g₀ h₀ N₀ w b) :
    ∃ W : ℋ Lines, Ev (HasLines g L h N W) := /-impl-/ by
  have pos : Ev (∀ t, ‖(N.p t).1 - focus‖ < 0.01 ∧ (N.p t).2 0 < 0) := by
    rw [Ev.forall_iff]
    intro t
    obtain ⟨c, a, ht, g₀, L₀, h₀, hf, N₀, o, on, rp, w, b, ax⟩ := freeze t
    exact local_position cy north hf ⟨o, on⟩ rp ax ht
  have cp : Ev (ChartPole g L h N) := by
    evt [cy, north, pos]
    exact ⟨cy, north.1, north.2, fun t => (pos t).1⟩
  -- Upgrade window pinching to all long spans and take a periodic point.
  have lines : Ev (∀ i, ∃ x, Coherent g L h N i x) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨D, _, pinch⟩ := Tether.span (sideLine i) (fun a b => Pinch i (jacobi g h N a b))
      (cp.mono fun cp _ _ _ => Pinch.trans cp) (by
        intro t
        obtain ⟨c, a, ht, g₀, L₀, h₀, hf, N₀, o, on, rp, w, b, ax⟩ := freeze t
        exact ⟨c, ⟨a, ht⟩, pinch_window hf ⟨o, on⟩ rp ax i⟩)
    evt [cp, pinch]
    exact coherent_line cp _ _ pinch
  obtain ⟨W, coh⟩ := Ev.exists_iff.mp (show Ev (∃ W : Lines, ∀ i, Coherent g L h N i (W i))
    from lines.mono fun h => Classical.skolem.mp h)
  -- Now that we have persistent lines, compare slopes on each window.
  have slope : Ev (∀ i j, j ≠ i → ∀ t, |W i t j| < 0.1 ∧
      |shadow h N t (W i t) j| < 0.1 * shadow h N t (W i t) i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine Ev.imp_iff.mpr fun ne => Ev.forall_iff.mpr fun t => ?_
    obtain ⟨c, a, ht, g₀, L₀, h₀, hf, N₀, o, on, rp, w, b, ax⟩ := freeze t
    exact local_slope hf ⟨o, on⟩ rp ax (coh.mono fun h => h i) ht (Ev.const_iff.mp ne)
  refine ⟨W, ?_⟩
  evt [pos, coh, slope]
  refine {
    focused := fun t => (pos t).1
    neg := fun t => (pos t).2
    norm := fun i t => ((coh i).mem t).1
    slope := fun i j ne t => (slope i j ne t).1
    periodic := fun i => (coh i).periodic
    invariant := ?_
    pos := fun i => (coh i).pos
    shadow := fun i j ne t => (slope i j ne t).2
  }
  intro i t u
  conv => rhs; rw [← (coh i).slope t u]
  exact (slope_eq ((coh i).pos t u)).symm

end Slow

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
