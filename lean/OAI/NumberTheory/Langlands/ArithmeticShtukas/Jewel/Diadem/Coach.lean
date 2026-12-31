module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Diadem.Wear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Dispatch

/-! # Two Year wagon rides -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Clearance Stereo Supply Latitude Mountain Cuisine Emission VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {G : GGov g K} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Diadem
variable {c : Diadem g} {D : Dress G U}
  {d : Deck U} {m : (G.script.theme I).Records}


theorem Wear.board (w : c.Wear D) (r : D.poll.Rising c.b c.t)
    {e n} (s : Here c.b G d m) (t : Here c.b G e n) (j : Rise c.b G d m e n) :
    Cache.Gear.Board (w.placed s).listed (w.placed t).listed :=
  ⟨Rise.incl w.awake j c.fx, Rise.incl w.awake j c.fy,
    r j c.i w.cut.aperture, (w.active t).switching⟩

variable {E : Dress G V} {r : U.Branch V}

structure Launch (c : Diadem g) (D : Dress G U) (E : Dress G V)
    (k : Shift D.x.years r E.x.years) : Prop where
  rises : D.poll.Rolls E.poll c.b c.t k
  air {d : Deck U} {m : (G.script.theme I).Records} (s : Here c.b G d m)
    {f} (v : Visible c.b f) :
    k.Air D.p E.p (sequence g) f m (fun j => m (r.base j)) 1
  adjusts : k.Adjusts D.x.streets E.x.streets
  closed {m : (G.script.theme I).Records} :
    ∀ᶠ i in U.f, ∀ e, ((k.calendar.scope m (fun j => m (r.base j))).foot i e).lens.Closed

theorem Wear.fly (w : c.Wear D) (z : c.Wear E)
    {k : Shift D.x.years r E.x.years} (l : c.Launch D E k) (s : Here c.b G d m) :
    Cache.Gear.Fly (w.placed s).listed (z.placed (Here.play s r.playback)).listed k where
  X := w.cut.sound.x.air l.adjusts (l.air s c.fx)
  Y := l.air s c.fy
  Z := w.cut.sound.next.x.air l.adjusts (l.air s c.fx)
  closed := l.closed
  cross := l.rises s c.i w.cut.aperture

end Diadem
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
