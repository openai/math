module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Inc

/-!
# Polygonal path through entries

Paths through horizontal stations at the same speed, polarizations
connected by adding or removing names.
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

open _root_.CategoryTheory
variable {W : Type}

inductive ByRoad (H : Gov g W L) (D : Depot L) (d : District g W I) (n : ℕ) :
    (x y : Palette g.clock U) → (i j : H.Pad U) →
      ((H.hub D x.shape i).C ⟶ (H.hub D y.shape j).C) → Prop
| inc {x y i j} (a : H.At d n x i) (b : H.At d n y j) (l : x ≤ y) (t : i.tempo = j.tempo)
    (p : IsIso (H.inc D d x y i j)) :
    ByRoad H D d n x y i j (H.inc D d x y i j)
| trans {x y z i j k f h} :
    ByRoad H D d n x y i j f → ByRoad H D d n y z j k h →
    ByRoad H D d n x z i k (f ≫ h)
| symm {x y i j} {f} [IsIso f] :
    ByRoad H D d n x y i j f → ByRoad H D d n y x j i (inv f)

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
