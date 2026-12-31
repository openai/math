module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main

/-!
Closure obstruction: no spark witness at main tempo.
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

variable {D : Depot L}

def Tips.Silent (a : Tips D G) : Prop :=
  ∀ (c : Multiplier) (p : Spark g) (i : G.Pad mainU),
    p.Short → G.GApt (p.ramp _) i → i.tempo = mainTempo → a.read (fun _ => c) p i = 0

end OAI.NumberTheory.Langlands.ArithmeticShtukas
