module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There

/-!
# Coordinates at the main frame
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

variable {x y : Palette g.clock mainU} {n : ℕ} {i j : R.Pad mainU} {q : Fuel}
variable {p p' : AbsPlan g K} {v : Vista g K}

abbrev AbsPlan.zone (p : AbsPlan g K) (I : Type) :=
  (County.absolute (I := I) p).district

namespace Gov

abbrev absThrough (R : RGov g K L) (D : Depot L) (p : AbsPlan g K) (n : ℕ)
    (x y : Palette g.clock mainU) (i j : R.Pad mainU) :=
  R.through D (p.zone _) n x y i j

omit [Serre.Available]

lemma Salaried.here (h : R.Salaried p n x i) :
    R.Here (p.zone _) n mainTempo x i :=
  ⟨h.toAt, h.tempo⟩

lemma Here.salaried (h : R.Here (p.zone _) n mainTempo x i) (ok : p.OK) :
    R.Salaried p n x i :=
  ⟨h.toAt, ok, h.time⟩

lemma Salaried.sync (hi : R.Salaried p n x i) (hj : R.Salaried p n y j) :
    i.tempo = j.tempo := hi.here.sync hj.here

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
