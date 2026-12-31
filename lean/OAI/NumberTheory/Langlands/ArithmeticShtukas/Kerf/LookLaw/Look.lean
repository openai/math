module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact.Beacon

/-!
# The crossfire law in Vertical Era

Compare **every** pair of annual Year widths, with no small-width
qualifier and no margin shrinkage of the palette domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS
open Filter

def LookLaw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs) (b : Spark g) (P : Pact W S (h.next hs)),
    c.d.Ready → P.Floats b c.d → P.Rings b c.d →
      ∀ {I : Type} {U : UFrame I} {e : Deck U} {m}, Here b (W.G S (h.next hs)) e m →
        ∀ ι {a}, 0 < a → ∀ {u v : SpanWidth} (le : u ≤ v),
          Cross ((c.diary I).regular U le) m (xy b ι).face (strait b ι P.t a).Wide
            ((P.v c.d U fun _ => v).recipe m ι a)
            ((P.v c.d U fun _ => u).recipe m ι a)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
