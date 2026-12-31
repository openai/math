module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab

/-!
# ParadeRhythm scan
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open Travel

variable {r : ParadeRhythm X V U} {n : ℕ} {x y : Palette g.clock U} {i j : H.Pad U}

abbrev stalls (H : Gov g W L) (D : Depot L) (r : ParadeRhythm X V U) (A : Face) (i : H.Pad U)
    (k : M) :=
  H.hub D A (r.pad H i k)

abbrev scan (H : Gov g W L) (D : Depot L) (r : ParadeRhythm X V U) (A : Face) (i : H.Pad U) :=
  D.scan (H.years I) r.f A i.data

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
