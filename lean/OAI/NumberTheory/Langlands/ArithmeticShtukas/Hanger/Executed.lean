module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Grow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.FaceValue

/-!
# Horizontal year execution

Full year contract on a Hanger used in downstream applications
including the horizontal episodes. This bundles:

* cheers on eligible decks in both horizontal governments
* angle bakes in licensed horizontal and width moves
* actual services standing and nominal
* the street sunny, including radiance and final-shift credentials
* upgrade coherence to higher subtotals.

No other assumption is represented here (contexts may have
additional constraints, such as passive passports).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

structure Executed : Prop where
  grow : W.Grow
  «seal» : W.Seal
  standing (d hd) : (W.Q d hd).Standing d (W.bg.fuel g.setup)
  value (d hd) : (W.Q d hd).FaceValue g W.street.D
  sunny : W.street.Sunny
  upgrade {S S' : Finset Nat.Primes} (ss : g.S₀ ⊆ S) (inc : S ⊆ S') (s : Stage g.d.N) :
    (W.upgrade S S' s inc).OK S' (W.traffic S s) (W.traffic S' s)

variable {W}

lemma Executed.rUp (h : W.Executed) :
    RUp W.Rgov (W.bg.fuel g.setup) :=
  h.sunny.rUp

lemma Executed.gUp (h : W.Executed) {S} (ss : g.S₀ ⊆ S) (s : Stage g.d.N) :
    GUp (W.G S s) (W.bg.fuel g.setup) s :=
  (h.sunny.gen ss s).gUp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
