module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Quota
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Quay

/-!
# Authorization at an Estate

The entitlement uses the world weather license through lamps;
single-donor preparedness adds horizontal rides and regular light.
These let us make all three comparisons.

-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes}

open Ketch

namespace Ketch.Chandler

variable [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (ha : c.d.p ∉ S)

/-- Single donor authorization in the given range. -/
def Owed : Prop :=
  ∀ (s : Stage g.d.N) (z : Skipper W S s), z.Lamp → c.Quota ha z

/-- Ready to make all comparisons. -/
structure Packed : Prop where
  holder : c.Owed ha
  rides (s : Stage g.d.N) : (c.ride S s).Ready
  coach (s : Stage g.d.N) : (Ketch.coach W S s).Lamp

variable {c ha}

lemma Packed.coach_quota (b : c.Packed ha) (s : Stage g.d.N) :
    c.Quota ha (Ketch.coach W S s) :=
  b.holder s _ (b.coach s)

end Ketch.Chandler

def Estate.Entitled (x : Estate W.street) : Prop :=
  ∀ [W.Reception] (S : Finset Nat.Primes) [(W.T.levelLock S).CanFold],
    g.S₀ ⊆ S →
    ∀ (d : Donor W.T.K) hd hp (ha : d.p ∉ S), (x.chandler d hd hp).Owed ha

end OAI.NumberTheory.Langlands.ArithmeticShtukas
