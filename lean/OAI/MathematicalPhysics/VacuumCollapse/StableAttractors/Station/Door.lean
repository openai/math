module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRelayData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelAerial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exit times and echo covariance

Geometric preparation for kernel integrals along emitting rays
([V] I3). Recall `Exit` (`Trace`): the integration endpoint is an
exterior time on the ray, reached through the clear set.

1. Along a route (`Route`) through that set, the emitted beam is
   smooth in both ray and time.
2. Every outlet has an exit. More: we can choose such a time
   smoothly in the port, on the whole set admitting an exit.
   Indeed the possible times form an interval by the horizon
   barrier. We did not ask for an echo-compatible choice; for
   the kernel limit, choice won't matter.
3. Echoes preserve the exit relation and beam values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive
open Kernel Ray ER Cyl Set Filter Topology Veil
open scoped Manifold

variable {c : Source.Config} {s : Station c}
variable {p : Port} {T t u : ℝ}
variable (hs : s.Good)

/-! ## Routes -/

namespace Route
variable (h : Route s p t)
include h

lemma change_leg (g : Route s p u) :
    Segment s.glass t u (wing s p t) s.clear := h.leg.change g.leg

lemma through (g : Route s p u) :
    s.land t (wing s p t) u = p.hit s.glass u := by
  unfold land wing
  rw [h.leg.flows.flow_trans (h.change_leg g).flows]
  rfl

lemma tangent (ξ : Pt) :
    ξ ⬝ᵥ Ray.event 1 (rhs s.glass 0 t (wing s p t)) = 0 ↔
      ξ ⬝ᵥ p.l s.glass t = 0 := by
  rw [h.ok.base, dotProduct_smul, smul_eq_zero, or_iff_right h.ok.tick_pos.ne', vel]

private lemma emit : CAt ⊤ (Function.uncurry (emission s.glass)) (p, t) := by
  have k := h.glass_reg
  have d := (temporal_clear h.stop).temporal.lorentz.det
  have g := temporal_clear h.start
  have m := (g.temporal.lapse_reg.comp (f := s.glass) p.1 g.smooth).comp
    (f := fun z => z.1.1) (p, t) contDiffAt_fst.fst
  have v := (k.det.abs d).sqrt (abs_ne_zero.mpr d)
  have e : CAt ⊤ (fun z : Port × ℝ => Real.exp (2 * (z.2-z.1.time))) (p, t) :=
    (contDiffAt_const.mul (contDiffAt_snd.sub (contDiffAt_pi.mp contDiffAt_fst.fst 0))).exp
  have r := ((m.pow 2).mul e).div ((contDiffAt_pi.mp h.l_reg 0).mul v)
    (mul_ne_zero h.l_pos.ne' (Real.sqrt_pos.mpr (abs_pos.mpr d)).ne')
  let q := Function.uncurry (Port.q s.glass)
  refine r.smul (g := fun y => pack (fun i j => q y i * q y j)) (contDiffAt_pi.mpr ?_)
  rintro ⟨i, j⟩
  have h := contDiffAt_pi.mp h.hitQ.2
  exact contDiffAt_const.mul (((h i).mul (h j)).add ((h j).mul (h i)))

omit h in
lemma gain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z}
    {g f : X → Ten ℝ} (hg : CAt ⊤ g z) (hf : CAt ⊤ f z) (h : Temporal (unpack (g z))) :
    CAt ⊤ (fun y => toAccel (g y) (f y)) z :=
  (accel_cAt h.lorentz.det (left_ne_zero_of_mul_eq_one (mul_normalizer h)) _).comp
    (f := fun y => (g y, f y)) z (hg.prodMk hf)

lemma beam : CAt ⊤ (Function.uncurry s.beam) (p, t) := by
  have a := (Console.clear_pull _ h.stop).comp (f := Function.uncurry (Port.hit s.glass)) _
    h.hitQ.1
  exact gain a h.emit (temporal_clear h.stop).temporal

end Route

/-! ## Exits -/

lemma route (h : s.Exit p T) (ht : t ∈ Icc p.time T) : Route s p t :=
  ⟨h.1, h.2.2.1.mono (by rwa [uIcc_of_le h.2.1.le])⟩

lemma last (h : s.Exit p T) : Route s p T := ⟨h.1, h.2.2.1⟩

variable [c.Ready]
include hs

lemma outer (f : Route s p t) (g : Route s p u) (htu : t ≤ u)
    (hg : 0 < s.airGap (p.hit s.glass t)) :
    0 < s.airGap (p.hit s.glass u) := by
  have a := (f.change_leg g).subset clear_subset_tube
  have b := hs.euler_segment.mpr a
  have w := hs.sideTwo.of_le (j := 1) (by decide)
  have e := le_segment w.regular htu b
  rw [← hs.euler_land a, f.through g, hs.event_euler] at e
  have k := (hs.horTwo.of_le (j := 1) (by decide)).barrier_strict w e
  simp only [Side.sign, neg_mul, one_mul, Left.neg_neg_iff] at k
  exact k hg

private lemma convex (p : Port) : Convex ℝ {t | s.Exit p t} := by
  apply Set.OrdConnected.convex
  constructor
  intro t (ht : s.Exit p t) u (hu : s.Exit p u) v hv
  have l := ht.2.1.trans_le hv.1
  have r := route hu (t := v) ⟨l.le, hv.2⟩
  exact ⟨ht.1, l, r.leg, outer hs (last ht) r hv.1 ht.2.2.2⟩

omit [c.Ready] in
lemma near (h : s.Exit p t) : ∀ᶠ q in 𝓝 p, s.Exit q t := by
  have f := last h
  have a := f.near.and (f.hitQ.1.continuousAt.eventually
    (hs.airGap_outer_open.mem_nhds h.2.2.2))
  have g : ContinuousAt Port.time p := by unfold Port.time; fun_prop
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually a,
    g.eventually (gt_mem_nhds h.2.1)] with q h l
  exact ⟨h.1.ne, l, h.1.leg, h.2⟩

/-- Smooth selection by partition of unity on the open set of ports admitting exits. -/
lemma finish (hp : ∃ t, s.Exit p t) : s.Exit p (s.finish p) ∧ CAt ⊤ s.finish p := by
  classical
  let U : TopologicalSpace.Opens Port :=
    ⟨{p | ∃ t, s.Exit p t}, isOpen_iff_mem_nhds.mpr fun p ⟨_, h⟩ =>
      (near hs h).mono fun _ h => ⟨_, h⟩⟩
  have : LocallyCompactSpace U := U.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, Port)
    (n := ⊤) (t := fun p : U => {t | s.Exit p t})
    (fun p => convex hs _) (fun p => by
      obtain ⟨t, h⟩ := p.2
      exact ⟨t, continuous_subtype_val.continuousAt.eventually (near hs h)⟩)
  let f (z) := if h : z ∈ U then g ⟨z, h⟩ else 0
  have hf (z) (h : ∃ t, s.Exit z t) : s.Exit z (f z) ∧ CAt ⊤ f z := by
    have hx (p : U) : f p = g p := dite_eq_left p.2
    let q : U := ⟨z, h⟩
    change s.Exit q (f q) ∧ _
    rw [hx q]
    refine ⟨hg q, contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_subtype_iff (x := q)).mp ?_)⟩
    rw [funext hx]
    exact g.contMDiff q
  exact Classical.epsilon_spec (p := fun f => ∀ z, (∃ t, s.Exit z t) →
    s.Exit z (f z) ∧ CAt ⊤ f z) ⟨f, hf⟩ p hp

lemma outlet {R} (hl : s.Lobby R) (h : s.Outlet R p) :
    s.Exit p (s.finish p) := by
  have hp : p.1 ∈ tube R := h.rad.le
  have pilot := hl.aim_pilot hs hp h.ne
  have hc : s.airCross p.time (s.aim p) ≠ s.mark.orbit.ang 0 := by
    rw [hl.cross_eq hs hp]
    exact fun e => h.cross (e.symm ▸ hs.north_pole)
  -- Pick a time just past horizon crossing.
  obtain ⟨u, seg, later⟩ := (((pilot.through hs hc).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (s.airTime p.time (s.aim p))))).and self_mem_nhdsWithin).exists
  have outer : 0 < s.airGap (p.hit s.glass u) :=
    lt_of_not_ge fun e => (not_lt_of_ge ((pilot.land_le hs (seg.subset clear_subset_tube)).mp e)) later
  exact (finish hs ⟨_, h.ne, (pilot.time_gt hs).trans later, seg, outer⟩).1

/-! ## Covariance -/

variable (n : ℤ)

lemma glass_echo : Periodic s.glass (n*s.L) := hs.glass_periodic.int_mul n

lemma pull_echo (x : Pt) : s.orbit.pull (x + X.cons (n*s.L) 0) = s.orbit.pull x := by
  rw [← pack_unpack (s.orbit.pull (x + X.cons (n*s.L) 0)), ← pack_unpack (s.orbit.pull x)]
  exact congrArg pack (glass_echo hs n x)

lemma clear_fwd {x : Pt} (hx : x ∈ s.clear) : x + X.cons (n*s.L) 0 ∈ s.clear := by
  let d := X.cons (n*s.L) (0 : X 3)
  rw [clear, mem_interior_iff_mem_nhds] at hx ⊢
  have f (y) : s.glass y = s.glass (y-d) := by simpa [d] using glass_echo hs n (y-d)
  have c : Tendsto (fun y => y-d) (𝓝 (x+d)) (𝓝 x) := by
    simpa using (continuousAt_id (x := x+d)).sub_const d
  filter_upwards [c.eventually hx] with y hy
  obtain ⟨(h : y-d ∈ tube 1), ne, g⟩ := hy
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · change y ∈ tube 1
    simpa [d, tube, rad, X.tail_sub] using h
  · simpa [d, X.tail_sub] using ne
  · rw [funext f]
    exact g.smooth.comp (f := fun z => z-d) y (by fun_prop)
  · filter_upwards [(continuousAt_id.sub_const d).eventually g.eventually_temporal] with z hz
    rwa [f z]

lemma clear_shift (x : Pt) : x + X.cons (n*s.L) 0 ∈ s.clear ↔ x ∈ s.clear := by
  refine ⟨fun hx => ?_, clear_fwd hs n⟩
  have e : X.cons ((↑(-n) : ℝ)*s.L) (0 : X 3) = -X.cons (n*s.L) 0 := by simp [← X.cons_neg]
  simpa only [e, add_neg_cancel_right] using clear_fwd hs (-n) hx

lemma beam_echo : s.beam (p.shift (n*s.L)) (t+n*s.L) = s.beam p t := by
  unfold Station.beam
  rw [Port.hit_shift (glass_echo hs n), pull_echo hs n, emission_shift _ (glass_echo hs n)]

lemma echo (h : s.Exit p t) : s.Exit (p.shift (n*s.L)) (t+n*s.L) := by
  have g := glass_echo hs n
  refine ⟨h.1, by rw [Port.shift_time]; exact add_lt_add_left h.2.1 _, ?_, ?_⟩
  · rw [Port.shift_time, Port.phase_shift g]
    exact h.2.2.1.periodic g (fun _ => clear_fwd hs n)
  · change 0 < s.airGap _
    rw [Port.hit_shift g, hs.airGap_periodic.int_mul n]
    exact h.2.2.2

omit hs [c.Ready] in
lemma unit (h : s.Exit p t) : s.Exit p.unit t := by
  refine ⟨ne_zero_of_mem_shell (ang_mem h.1), h.2.1, ?_, ?_⟩
  · simpa [Port.unit] using h.2.2.1
  · rw [Port.hit_unit]
    exact h.2.2.2

omit hs [c.Ready] in
lemma beam_unit : s.beam p.unit = s.beam p := by
  funext t
  rw [beam, Port.hit_unit, emission_unit]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door
