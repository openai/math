module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Here
public import OAI.NumberTheory.Langlands.LatticeModifications.Reunion

/-!
# ParadeRhythm: tempos for sampling

Uniform shorthand for sampling pad, palette and data.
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

structure ParadeRhythm (X : UFrame M) (V : ∀ k, UFrame (J k)) (U : UFrame I) where
  f : (X.bind V).Reindex U
  t : Tempo U
  beat : ∀ k, Tempo (V k)

namespace ParadeRhythm

variable (r : ParadeRhythm X V U)

/-- Synchrony; bijectivity and countable incompleteness requested in parade, not here. -/
structure Steady : Prop where
  valid : r.t.Valid
  good : ∀ᶠ k in X.f, (r.beat k).Valid
  sync : ∀ᶠ k in X.f, r.t.Sync (r.f.piece k) (r.beat k)

abbrev row (k) : J k → I := r.f.piece k

abbrev pal (x : Palette g.clock U) (k) :=
  x.reindex (V k) (r.row k)

abbrev pad (H : Gov g W L) (i : H.Pad U) (k) : H.Pad (V k) :=
  i.piece (r.row k) (r.beat k)

end ParadeRhythm
end OAI.NumberTheory.Langlands.ArithmeticShtukas
