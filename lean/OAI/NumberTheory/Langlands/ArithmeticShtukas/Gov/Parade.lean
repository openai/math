module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour

/-!
# Palette parade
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

structure Bright (H : Gov g W L) (D : Depot L) (U : UFrame I) (q : Fuel)
    (d : District g W I) : Prop extends H.RushHour D U q d, H.Radiant D U d

structure Parade (H : Gov g W L) (D : Depot L) (q : Fuel)
    (d : District g W I) (e : ∀ k, District g W (J k))
    (f : (X.bind V).Reindex U) : Prop extends H.Glance d e f where
  law : D.Law
  bright : H.Bright D U q d
  rows : ∀ᶠ k in X.f, H.Bright D (V k) q (e k)

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
