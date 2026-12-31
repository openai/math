module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Gratuity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.OnDuty

/-!
# Era wages after soundness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable (c : Cumulus W S h hs)

def ShiftPay (x : Estate W.street) (d : Donor W.T.K)
    (hd : d.p ∉ g.S₀) (ha : d.p ∉ S) : Prop :=
  Service.Reader.OnDuty (G := W.G S (h.next hs)) (W.widePort d hd) c.drawer
    (c.reader d hd ha) .direct (px h hs) (py h hs) c.U (x.a d hd)

def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Generous (x : Estate W.street) : Prop :=
  ∀ S h hs (c : Cumulus W S h hs), c.Capsule → c.v.Sound →
    ∀ d hd ha, c.ShiftPay x d hd ha

variable {c}
variable {x : Estate W.street} {d : Donor W.T.K}
variable {hd : d.p ∉ g.S₀} {ha : d.p ∉ S}

lemma ShiftPay.gratuity_pays (r : c.ShiftPay x d hd ha) :
    (c.gratuity x d hd ha).Pays :=
  r.pays

lemma ShiftPay.gratuity_replays (r : c.ShiftPay x d hd ha) (hc : c.Capsule) :
    (c.gratuity x d hd ha).Replays c.U c.replay :=
  r.replays (hc.recorded d hd ha)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
