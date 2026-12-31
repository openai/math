module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Diadem.Wear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Onyx
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Sonar

/-! # Static pairings of the X and Y aglets -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Clearance Stereo Supply Latitude Mountain Cuisine Emission VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {G : GGov g K} {I J : Type} {U : UFrame I} {V : UFrame J}

open PIT

namespace Diadem
variable {c : Diadem g} {D : Dress G U}
  {d : Deck U} {m : (G.script.theme I).Records}


/-- Independent of dresses. -/
structure Rhyme (c : Diadem g) (U : UFrame I) {T : Theme I} (m : T.Records)
    (a b : Aglet I) : Prop where
  xUsage : Usage U m.kit c.faces.fx (fun _ => c.k.X.rolesSeed) a.w
  xWidth : HasWidth U c.faces.fx a.w a.width
  x : a.width = c.ξ
  yUsage : Usage U m.kit c.faces.fy (fun _ => c.k.Y.rolesSeed) b.w
  yWidth : HasWidth U c.faces.fy b.w b.width
  y : b.width = c.ζ

theorem Rhyme.tandem (w : c.Wear D)
    {a b : Aglet I} (r : c.Rhyme U m a b) {X : K} (fit : Shell.Fits D.x.years c.game U X) :
    (c.shell D m).Tandem X a b := by
  refine ⟨⟨r.xUsage, r.xWidth⟩, r.x, ⟨?_, r.yWidth⟩, r.y, fit⟩
  have e := congrArg (fun L : D.x.years.Layouts => fun i => (L i).rolesSeed) w.same
  exact Eq.mp (congrArg (fun V => Usage U m.kit c.faces.fy V b.w) e) r.yUsage

end Diadem

class RhythmLaw : Prop where
  exists_here {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {G : GGov g K} {I : Type} {U : UFrame I}
    {c : Diadem g} {D : Dress G U} {d : Deck U} {m : (G.script.theme I).Records} :
    c.Wear D → c.faces.fy.supports c.ζ → Here c.b G d m → ∃ a b, c.Rhyme U m a b
  raise {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {G : GGov g K} {I : Type} {U : UFrame I}
    {c : Diadem g} {D : Dress G U} {d e : Deck U} {m n : (G.script.theme I).Records}
    {a b : Aglet I} :
    c.Wear D → Rise c.b G d m e n → c.Rhyme U m a b → c.Rhyme U n a b
  echo {F : Type} [Field F] [NumberField F] {g : Config F}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {c : Diadem g} {T : Theme I} {m : T.Records} {a b : Aglet I}
    (f : J → I) :
    Tendsto f V.f U.f → c.Rhyme U m a b →
    c.Rhyme V (m.pull f) (echoMoon f a) (echoMoon f b)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
