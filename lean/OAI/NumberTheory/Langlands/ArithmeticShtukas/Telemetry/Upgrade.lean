module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains

/-!
# Inter-government generic level upgrade

Increasing the level prime set equivariantly (compatible with flight
over each common motion).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology
open Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {R : RGov g K L} {G : GGov g L} {s : Stage g.d.N}

structure Upgrade (G₀ G : GGov g L) where
  inc {I : Type} (U : UFrame I) : Shift (G₀.years I) (.id U) (G.years I)

structure Upgrade.OK {G₀ : GGov g L} (q : Upgrade G₀ G) (S : Finset Nat.Primes)
    (u₀ : Traffic R G₀ s) (u : Traffic R G s) : Prop where
  ignited {I : Type} (U : UFrame I) :
    (q.inc U).Ignited (G₀.coupon I) (G.coupon I)
  goes {I : Type} (U : UFrame I) {x} :
    g.Variegated s U x →
    (q.inc U).Goes (G₀.gPatch x) (G.gPatch x) x.shape (fun _ => 1)
  chains {I J : Type} {U : UFrame I} {V : UFrame J} (b : U.Branch V) h :
    g.Flyable S s b h →
    (q.inc U).Chains (u.fly b h) (u₀.fly ((.id U : U.Branch U).trans b) h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
