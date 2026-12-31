module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Overture
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Performer.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Marquee

/-!
# Lighting the stationary years

At any static ground in an actual Episode we may invoke all-year
credentials. Use sufficient apertures, invoking Persona, Anchor
and Overture on this static Shore datum. Then reign gives the
full Choreo encore.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
open LatticeModifications Crest Rush Lander Supply Emission Anchor Stereo Cuisine Tide Oasis

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} {h : m.Warranty s l H}
  [Serre.Available.{0}]
  [Theme.GrowLaw] [Coast] [Solver] [Quest.StoryKit] [Quest.KitFlow] [Bonanza]
  [Persona.CareerLaw] [Quest.AnnualAnchor]

theorem footlight {D : Daylight S} (sx : h.tape.Slot H)
    (movie : Movie s) {board : BoxOffice.Board} (mail : h.tape.Mail H board)
    (reign : ∀ {a} (g : Dial l a), Reign D (rig h) g)
    (music : ∀ {a} (g : Dial l a), Overture h D g) :
    StagePass D (rig h).hut sx := by
  have warm := mail.mailbox.warm
  apply marquee movie warm reign
  intro a J V e g j pos i b
  let x : Shore h D (g.dial j) frame :=
    ⟨_,_,_, b.licensed warm pos, sx.booth b.wide, rfl, b.wide,
      (b.playing warm sx).high, (b.playing warm sx).deep⟩
  have k := x.play.performer mail x.ci
  refine ⟨k.shines j, k.anchor, ?_⟩
  exact ((music _).duet (reign _) x).mono
    (fun q w => ((Tune.high_wide_iff b.pair j q).mp w).2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
