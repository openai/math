module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Entitlement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Canvas
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Spinner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clinical

/-!
# Trials on both journeys

Match the replies, reservoir and lag trips of the capsule with
the vertical trials of Clinical. Their angular fast year already
includes our extra-angle index.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter
open Ketch
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {Y : UFrame I} {V : UFrame J}
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
variable {hs : h.size < g.d.N} (c : Cumulus W S h hs)

open Chandler VTraj _root_.Topology
variable (d : Chandler W) (ha : d.d.p ∉ S) (v : Voyage Y V)
variable {M : Type} {R : UFrame M} (w : Winter Y V R)

section
omit [VelocityKit] [Reamp]

private lemma projection (i : I) :
    Tendsto Sigma.fst ((v.morning c.U).over i).f (v.b.over i).f :=
  ((AddAngle.branch V c.U).intoAfter (v.b.over i)).tendsto

variable {c} in
private lemma thins (thin : w.Thin) (i : I) :
    Tendsto (fun j => (w.voyage.d j.1).1) ((w.voyage.morning c.U).over i).f (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(thin.small i).comp (projection c w.voyage i),
    Eventually.of_forall fun _ => (w.voyage.d _).2⟩

end

variable {c}
variable [RankQuotients.{0}] [W.Reception] [W.Installed]
variable [(W.T.levelLock S).CanFold] [W.T.SecantLaws]

lemma long_horizontal :
    d.Bright ha (d.outbound v c.U (px h hs) (py h hs)) false
      (d.whisk S _ (d.morning v c.U (px h hs)).k) := by
  rw [d.whisk_rx]
  refine Eventually.of_forall fun i => ?_
  exact W.long_trial_false d.d d.away S ha (h.next hs)
    (AddAngle.frame V c.U) ((v.morning c.U).over i)
    (v.ν ∘ Sigma.fst) (v.ratio ∘ Sigma.fst)
    (v.d ∘ Sigma.fst) (fun _ => v.depth _) (px h hs) (py h hs)

omit [W.T.SecantLaws] in
lemma Capsule.long_vertical (a : c.Capsule) {m} (long : v.Long m) :
    d.Bright ha (d.outbound v c.U (px h hs) (py h hs)) true
      (c.raise d ha v) := by
  refine Eventually.of_forall fun i => ?_
  exact W.long_trial_true d.d d.away S ha (h.next hs)
    (AddAngle.frame V c.U) ((v.morning c.U).over i)
    (v.ν ∘ Sigma.fst) (v.ratio ∘ Sigma.fst)
    (v.d ∘ Sigma.fst) (fun _ => v.depth _) (px h hs) (py h hs)
    (a.prediction d.d d.away ha) a.register.ready.sky.long
    ((long.large i).comp (projection c v i))

variable [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat]

lemma Capsule.thin_horizontal (a : c.Capsule) (thin : w.Thin) :
    d.Answers ha w c.U (c.rudder R) false (d.near hs w c.U) := by
  rw [near, d.whisk_rx]
  refine Eventually.of_forall fun i => ?_
  exact W.thin_trial_false d.d d.away S ha h
    (AddAngle.frame V c.U) ((w.voyage.morning c.U).over i)
    (w.voyage.ν ∘ Sigma.fst) (w.voyage.ratio ∘ Sigma.fst)
    (w.voyage.d ∘ Sigma.fst) (fun _ => w.voyage.depth _)
    hs c.k a.axes (thins w thin i) w.move

omit [W.T.SecantLaws] in
lemma Capsule.thin_vertical (a : c.Capsule) (thin : w.Thin) :
    d.Answers ha w c.U (c.rudder R) true (c.lower d ha w) := by
  refine Eventually.of_forall fun i => ?_
  exact W.thin_trial_true d.d d.away S ha h
    (AddAngle.frame V c.U) ((w.voyage.morning c.U).over i)
    (w.voyage.ν ∘ Sigma.fst) (w.voyage.ratio ∘ Sigma.fst)
    (w.voyage.d ∘ Sigma.fst) (fun _ => w.voyage.depth _)
    hs c.k a.axes (thins w thin i) w.move
    (a.prediction d.d d.away ha) a.register.ready.sky.weather

/-- Firm comparisons for packed donor at this capsule, provided also
that the polar legacy has light. -/
public theorem Capsule.trips (a : c.Capsule) (b : d.Packed ha)
    (pole : ∀ {M : Type} (R : UFrame M), (c.pole R).Lamp) :
    c.Trips d ha where
  bump v _ long :=
    Quota.bump (b.coach_quota _) (long_horizontal d ha v)
      (a.long_vertical d ha v long) (a.rise_hit d ha v)
  brush w thin :=
    Quota.brush (b.holder _ _ (pole _)) thin rfl a.fuel
      (a.thin_horizontal d ha w thin) (a.thin_vertical d ha w thin)
      (in_west (b.rides _) (a.heel w)) (a.dive_hit d ha w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
