module
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Step
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.AirPlug

/-!
# Baked routes are era steps

At an airborne era of baked routes to a new look, we can use the sticker
advancement comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Couture Supply Emission WireSys Stereo

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N} [Reamp.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}]

abbrev lookCareer (h : Hallway M g) (V : UFrame J) (w : J → Look M Y)
    (f : Face) (n : ((B.script S Y).theme J).Records) :
    Career h.shop V (fun _ => Y) where
  studio j := ⟨(w j).y,(w j).v⟩
  m := n
  f := f

variable {h : Hallway M g} {d : RankDress X.op M}
    {b : U.Branch V} {w : J → Look M Y} {p : Route I J X Y}

lemma done_step [RankQuotients.{0}]
    (a : h.Done d b w p) {v z s f m n r}
    (air : (h.shift d b w p).Air v z s f m n r) :
    Stereo.Step (lookCareer h U (fun _ => h.look d) f m)
      (lookCareer h V w f n)
      ((h.shift d b w p).calendar.harbor f m n)
      (fun i => facet (b.over i) (p i)) where
  plugged := air_plug air
  valid := a.mono fun _ e =>
    Crystal.valid (RankDress.course_passive _ _ _ _ e.crystal)
  via := a.mono fun i e ok =>
    ⟨h.tour d (b.over i) w (p i),RankDress.course_cursor ..,
      e.printed.ticket _ _ ok⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
