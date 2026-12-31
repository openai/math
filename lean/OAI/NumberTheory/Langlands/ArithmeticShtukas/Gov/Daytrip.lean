module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade

/-!
# Charged regular-side transportation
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

namespace Gov

structure Daytrip (R : RGov g K L) (D : Depot L) (q : Fuel) : Prop extends R.Drive D q where
  law : D.Law
  rad {I : Type} {U : UFrame I} {c : County g K I} :
    c.OK U → R.Radiant D U c.district

lemma Daytrip.bright {q : Fuel} (w : R.Daytrip D q) {c} (ok : County.OK (g := g) (K := K) c U) :
    R.Bright D U q c.district :=
  ⟨w.rush ok, w.rad ok⟩

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
