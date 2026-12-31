module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Parallax
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays.Twist
import OAI.NumberTheory.Langlands.LatticeModifications.ClearTone
public import OAI.NumberTheory.Langlands.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGoodPull

/-! Thermal archive for the dulcimer. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable (sh : Shell g)

open EN Compression

variable [HorizontalLockAPI] [Pirouette] [AuthenticPolicy g T.K] [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}]
include hf hs

private lemma thermal (w : PosReal) (M : Lab finiteKit)
    (x : State (f.sky.gen.pull (R w)) M) (y : ∀ G, RayBeam (State G (R w M)))
    (h : f.sky.height (repeated x) = 0)
    (he : ∀ (p : Nat.Primes) [(B.prime p).Central] (e : (B.prime p).Eval) u, 0 ≤ u →
        f.sky.fiberSun e (dilate u (repeated x)) = (y (f.sky.fiber e)).point u) :
    ∃ z : (T.levelLock S).unary.Flag (f.rep.wire (R w M)),
      Pit.fixed (KF T.K g.i) z ∧
      ∀ d ∈ crowdK T f g sh S, d.r.still.flag z = d.hears (y d.geo) := by
  have := hf.lift
  obtain ⟨z,hz,fix⟩ := copper (allows T g hs) ((horizontal T hf g).clear h) 1
  refine ⟨z,fix,?_⟩
  rintro _ ⟨d,_,_,_,s,hc,r,hr⟩
  obtain ⟨k,_,_,_,_,port,e⟩ := hc.twirl
  have tw := (twins T g hs f.lift).stable (GalCompact.artin T.K g.split k) |>.clear h
  exact dist_le_zero.mp (hr.twist_bound port e f.lift (swivel.archive tw hz) (y _)
    (by intro u hu; rw [he _ _ u hu, dist_self, zero_mul]))

lemma anchors (M : Lab finiteKit) (w : PosReal) :
    ∃ z : (T.levelLock S).unary.Flag (f.rep.wire (R w M)),
      Pit.fixed (KF T.K g.i) z ∧
      ∀ d ∈ crowdK T f g sh S, d.r.still.flag z = d.hears ((RayBeam.anchors R d.geo M).take w) := by
  have := hf.blue
  let N := f.sky.pull (R w)
  refine thermal T hf g hs sh w M (anchor N.gen M 1)
    (fun G => (RayBeam.anchors R G M).take w) ?_ ?_
  · exact WorldLaw.height_anchor (N.world Empty.elim) M 1
  · intro p _ e u hu
    exact image_dilate_anchors (N.fiberSun e) M hu

lemma hums [LightAPI] [ThermalNaturalAPI] [ThermalAPI]
    (m : Micro) (ι : Type) [Fintype ι] (w : PosReal) :
    ∃ z : (T.levelLock S).unary.Flag (f.rep.wire (R w (m.spareLab ι))),
      Pit.fixed (KF T.K g.i) z ∧
      ∀ d ∈ crowdK T f g sh S, d.r.still.flag z = d.hears ((m.hum ι).take w) := by
  have := hf.blue
  let N := f.sky.pull (R w)
  have hN : Bright N w := ⟨w.2,hf.rate w⟩
  refine thermal T hf g hs sh w _ (m.clearTone ι N.gen)
    (fun _ => (m.hum ι).take w) ?_ ?_
  · exact le_antisymm (m.clearTone_mem ι N.snow hN.gen.toBasic)
      (WorldLaw.height_nonneg (W := N.world Empty.elim) (m.clearTone ι N.gen))
  · intro p _ e u hu
    exact m.image_dilate_clearTone ι N.snow hN.gen.toBasic ((hf.ready p).calibrated.choir e)
      (N.fiberSun e) (LightAPI.fiber N e) hu

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
