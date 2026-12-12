module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Systems
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Comparison
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

/-!
# A single auxiliaryLift at an exists_legendre edge

A port compares that edge to the deformation. We get:
transport via the target ticket; inertia and period limit.
Up and inertia for power-of-parameter change follow by square
naturality like FlagGeneration.CurveDetection.BoundaryMap.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

open Tangent FlagGeneration.CurveDetection Jacobi.Dyadic
open scoped unitInterval

variable {H M U : Hall}

lemma Painted.send {j : H.Pt → B.X} (p : Painted B.shell.M H j)
    {f g : Hom M H} (e : f = g)
    {a b : M.Pt} {x y w z : H.Pt} {i k : B.dom}
    (h h' l l')
    (u : B.π i = j x) (v : B.π k = j y) (t : B.π i = j w) (s : B.π k = j z)
    (r : M.Route a b) :
    p.ride u v (f.send h h' r) = p.ride t s (g.send l l' r) := by
  subst g x y w z; rfl

namespace Scene

variable {E sng k} (r : Scene E sng k)
  {e : Edge M.A U.A} {g : Pass M r.X.H} {j : Pass U r.L.V.H}
  {n : ℕ} (u : Port r.D r.σ r.L.openPart e g.toHom j.toHom n)

variable {x y : M.Mark}
  (a : MarkedRay U e (M.eval x)) (b : MarkedRay U e (M.eval y))

omit [DomainLaws] [PureDomainLaws] in
lemma streak_ne {i} (h : 0 < i) : a.ray.point i e.t ≠ 0 := by
  rw [a.loc i h]
  exact (e.loc_unit.map (U.eval (a.lift i))).ne_zero

lemma auxiliaryLift_start :
    (a.ray.point 0).comp u.ambient = (r.foot (g.lift x)).toRingHom := by
  rw [a.runs.start, RingHom.comp_assoc,← u.face,← RingHom.comp_assoc]
  unfold foot
  rw [g.loc_lift]
  rfl

lemma auxiliaryLift_path (i) (h : 0 < i) :
    (a.ray.point i).comp u.ambient =
      (r.inStar (u.k.pt (U.loc (a.lift i)))).toRingHom := by
  rw [a.loc i h,RingHom.comp_assoc,← u.loc]
  rfl

lemma auxiliaryLift_lies (z) :
    B.π (r.L.mast (j.lift z)) =
      r.L.big (r.proj.pt (u.k.pt (U.loc z))) := by
  rw [r.L.mast_loc,j.loc_lift]
  exact congrArg (fun f => r.L.big (f.pt (U.loc z))) u.proj.symm

def auxiliaryLift : r.Thread (g.lift x) :=
  r.threadOf (g.lift x) (u.k.pt ∘ U.loc ∘ a.lift) (fun i => n * a.ray.z i)
    (r.L.mast ∘ j.lift ∘ a.lift)
    (u.k.pt.continuous.comp_continuousOn (U.loc.continuous.comp_continuousOn a.cont))
    (continuousOn_const.mul (a.runs.arg.mono fun _ i => streak_ne a i))
    (r.L.mast.continuous.comp_continuousOn (j.lift.continuous.comp_continuousOn a.cont)) (by
      refine Sol.isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun t => ?_)
      have h := (continuous_points.mp a.runs.cont (u.ambient t)).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
      have start := RingHom.congr_fun (r.auxiliaryLift_start u a) t
      rw [RingHom.comp_apply] at start
      rw [start] at h
      exact h.congr' (eventually_nhdsWithin_of_forall fun i p =>
        RingHom.congr_fun (r.auxiliaryLift_path u a i p) t))
    (by
      intro i p
      have h := RingHom.congr_fun (r.auxiliaryLift_path u a i p) r.D.t
      rw [RingHom.comp_apply,u.power,map_pow,← a.runs.exp i (streak_ne a p)] at h
      rw [e_nat]; exact h)
    (fun _ _ => r.auxiliaryLift_lies u _)

lemma sends : (u.sq r.σt).Sends a.ray (r.auxiliaryLift u a).ray where
  point i := by
    change (a.ray.point i).comp u.ambient = ((r.auxiliaryLift u a).point i).toRingHom
    rw [Thread.point]
    split
    · exact r.auxiliaryLift_path u a _ ‹_›
    · obtain rfl : i = 0 := le_antisymm (le_of_not_gt ‹_›) bot_le
      exact r.auxiliaryLift_start u a
  arg i _ := mul_comm _ _

/-- Passenger transport on lifted markings of V. -/
def fareV (z w) := r.L.painted_big.ride (r.L.mast_loc z) (r.L.mast_loc w)

lemma auxiliaryLift_markedTransport (p : U.Route (U.loc (a.lift 1)) (U.loc (b.lift 1))) :
    r.markedTransport (r.auxiliaryLift u a).hit (r.auxiliaryLift u b).hit (u.k.send rfl rfl p) =
      r.fareV _ _ (j.sendLift _ _ p) := by
  erw [markedTransport, fareV, Pass.sendLift, ← Hom.comp_send]
  exact r.L.painted_big.send u.proj ..

variable [Current]
lemma auxiliaryLift_fare (p : M.Route (M.loc x) (M.loc y)) :
    (r.auxiliaryLift u a).fare (r.auxiliaryLift u b) (g.sendLift _ _ p) =
      r.fareV _ _ (j.sendLift _ _ (a.up b p)) := by
  rw [← r.auxiliaryLift_markedTransport u a b]

  exact congrArg (r.markedTransport (r.auxiliaryLift u a).hit (r.auxiliaryLift u b).hit) ((u.sq r.σt).send_up a.runs b.runs
    (r.auxiliaryLift u a).runs (r.auxiliaryLift u b).runs
    (congrArg Sol.toRingHom (g.loc_lift _).symm)
    (congrArg Sol.toRingHom (g.loc_lift _).symm)
    rfl rfl (r.sends u a) (r.sends u b) p).symm

lemma auxiliaryLift_cmp (p : M.Route (M.loc x) (M.loc y)) :
    sng.I (r.monodromyAction _ _ (g.sendLift _ _ p)) * (r.auxiliaryLift u a).liftComparison =
      (r.auxiliaryLift u b).liftComparison * emb _ (r.fareV _ _ (j.sendLift _ _ (a.up b p))) := by
  rw [← r.auxiliaryLift_fare u a b p,← Thread.cmp]

lemma auxiliaryLift_inertia :
    (r.auxiliaryLift u a).liftComparison.val * (emb _ (r.fareV _ _ (j.sendLift _ _ a.inertia))).val =
      sng.E.f (-n) * (r.auxiliaryLift u a).liftComparison.val := by
  have h : (u.sq r.σt).Sends (a.ray.turn 1) ((r.auxiliaryLift u a).ray.turn n) := by
    refine ⟨(r.sends u a).point, fun i hi => ?_⟩
    unfold Tangent.Ray.turn
    dsimp
    rw [(r.sends u a).arg i hi,add_mul,Int.cast_one,one_mul,Int.cast_natCast]; rfl

  have eq : u.k.send rfl rfl a.inertia = r.edge.inertia (r.auxiliaryLift u a).runs ^ n := by
    refine ((u.sq r.σt).send_up a.runs (a.runs.turn 1)
      (r.auxiliaryLift u a).runs ((r.auxiliaryLift u a).runs.turn n)
      (congrArg Sol.toRingHom (g.loc_lift _).symm)
      (congrArg Sol.toRingHom (g.loc_lift _).symm)
      rfl rfl (r.sends u a) h (.refl _)).trans ?_
    have := Algebra.FiniteType.isNoetherianRing E r.X.A
    erw [send_refl]; exact (Edge.inertia_pow ..).symm
  erw [← r.auxiliaryLift_markedTransport u a a,eq]
  exact Thread.inertia_pow ..

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
