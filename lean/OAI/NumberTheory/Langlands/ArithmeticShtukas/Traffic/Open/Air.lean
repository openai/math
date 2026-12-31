module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Trade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tune

/-!
# Open air

Beyond rig-only laws: goes (passage/rate) between eligible twined
patches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

namespace Traffic

structure Open (u : Traffic R G s) (S : Finset Nat.Primes) : Prop
    extends u.Trade S where
  weave {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {h d x y} :
    g.Weave s V h → g.Twine s b h x y → g.DriftTo s V h 0 d →
    g.Variegated s U x → g.Variegated s V y →
    (u.weave b h).Goes (G.gPatch x) (G.gPatch y) x.shape (slotScale (g.clock.vol d))
  fly {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {h d x y c} :
    g.Flight S s b h c → g.Twine s b h x y → g.DriftTo s V h c.r d →
    g.Variegated s U x → (County.long c).Eligible V y →
    (u.fly b h).Goes (G.gPatch x) (R.rPatch (.long c) y) x.shape (slotScale (g.clock.vol d))

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
