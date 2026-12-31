module
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Horizontal era seats

One uniform seat for an entire itinerary, the width-wise rooms not
being part of the data. Era stamp rules need not be defined until a
particular purchase or itinerary has been given.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Theme Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {I : Type} {U : UFrame I}

structure Seat (W : Palace S) (X : WireSys W.bg.N) (U : UFrame I) where
  dress : RankDress X.op W.M
  deck : Deck U
  m : ((W.bg.script S X).theme I).Records
  f : Face
  A : ((W.bg.script S X).theme I).Patch
  sched : I → Schedule S.clock

namespace Seat
variable {W : Palace S} {X : WireSys W.bg.N} (P : Seat W X U)

variable [Reamp.{0}]
abbrev look := W.hall.look P.dress
abbrev years : Years W.bg.N.op ((W.bg.script S X).theme I) :=
  fun _ => W.hall.year P.look
abbrev buttons : P.years.Buttons := fun _ => W.hall.buttons P.look

abbrev age (f : Face) : Prop :=
  P.years.Age U P.buttons (fun _ => S.clock.totalDim) P.deck f P.m

structure Seated : Prop where
  keyed : W.hall.Keyed P.look
  under : P.deck.Under P.f
  ok : P.A.OK P.deck P.m
  fueled : P.A.Fueled U (W.bg.fuel S) P.sched
  age {f : Face} : f.Nonempty → P.deck.Covers f → P.age f
  fluid {f : Face} : f.Nonempty → P.deck.Covers f → 
    ∃ vol, Positive U P.m.kit f P.m.scale (P.years.machine P.m).book
      (fun i => (P.years.lamp P.m i).cost) vol ∧ ∀ w, f.White w → 0 < vol (fun c => w c)

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
