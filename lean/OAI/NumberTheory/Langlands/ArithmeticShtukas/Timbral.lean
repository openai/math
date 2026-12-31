module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.PlaceActual
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Backstage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Warm
public import OAI.NumberTheory.Langlands.Cabin

/-! Bundle theaters over annuli. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Display Showroom LatticeModifications

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable [GenericKit.{0}]

structure Timbral (d : Place.Actual B p) where
  M : Type
  V : UFrame M
  slots : Slots d.A (chart p) V
  pod : Pod d.A (chart p)
  slide (a) : Slide slots a
  theater (a) : Theater (slide a) d.R
  back (a) : (theater a).Back
  complete (a) {I : Type} (U : UFrame I) [U.CI] :
    LengthComplete (((slide a).rig U).actor.C)

attribute [instance] Timbral.complete

namespace Timbral
variable {d : Place.Actual B p} (t : Timbral d)

structure Valid : Prop where
  valid (a) : (t.slide a).Valid t.pod
  warm : t.pod.Warm

variable (a : Band (chart p)) (m : Cabin)

abbrev actor := ((t.slide a).rig m.V).actor
abbrev scene := (t.theater a).scene m.V

abbrev Demb : TFun B.N (t.actor a m).N := d.emb.seq (m.V.bconst d.A)
abbrev Dcast := (t.Demb a m).seq (t.scene a m).act.F
abbrev Drep : KitRep B.K (FB (t.scene a m).act.C) := B.rep.seq (t.Dcast a m).core

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
