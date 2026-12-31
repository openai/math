module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Funded.GalaInputs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Good.BoothProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.VenueProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Valid.TourProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReflectProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Tour.DialProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Ready.PlayValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Ready.PressSound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Festival

/-!
# Core arithmetic realization from inputs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Node

theorem festival [VerticalSystem] [TestAPI]
    [Funded] [ShowAPI]
    [EvalRank] [EvalExtreme] [LMS.JTheory.{0}] [LMS.DichotomyAPI.{0}]
    [QAPI]
    (group : ∀ R : Arith, Full R → R.Grouping ∧ R.GroupingEval)
    (reg : ∀ (B : Base) [B.Regular] [Full B.R] [Trimmed B.R] (R : Arith) [Full R] (m : Map B.R R),
      Trimmed R → m.Strong → (B.push m).Regular) :
    Festival := by
  constructor
  intro _
  obtain ⟨S,cmp⟩ := Funded.funded
  refine ⟨S, ?_⟩
  intro B _ _ _ _ _ f _ T a d ready host u h E hE
  have good : d.Good E S :=
    ⟨ready,ready.sound _,⟨_,hE⟩,ready.valid (cmp B f d ready E hE)⟩
  refine ⟨good.sound, ?_⟩
  intro L _ W hw
  obtain ⟨c,hb⟩ := good.booth hw
  have shows {v : Venue c.booth} (hv : v.Valid S) (t : v.Tour) :
      ∃ a', Gala.Show (g := (Soiree.mk c v t).gala) S T h a a' := by
    obtain ⟨gu,ge⟩ := group B.R inferInstance
    obtain ⟨hu,he⟩ := group v.home.R inferInstance
    have reg' : v.home.Regular := reg B v.R v.m hv.trimmed hv.strong
    refine ShowAPI.exists_show ?_ _
    exact ⟨host,hv,reg',t.valid hv T host.levels,good.nonempty,fun _ => reflects _⟩
  constructor
  · obtain ⟨v,hv,sp⟩ := hb.spacious ample
    obtain ⟨t⟩ := hv.tour
    exact ⟨_,⟨sp,fun p _ => t.ownership ready sp p⟩,shows hv t⟩
  · intro κ hk hr
    obtain ⟨v,hv,size⟩ := hb.small ample hk hr
    obtain ⟨t⟩ := hv.tour
    exact ⟨_,size,shows hv t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
