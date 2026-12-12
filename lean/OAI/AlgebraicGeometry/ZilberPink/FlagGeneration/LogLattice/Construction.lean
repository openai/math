module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Existence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitLattices
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Shrinking
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Unipotent

/-!
# Split logarithmic lattice construction
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Plain.Generics

theorem kitProof : Kit where
  side s V δ good mon sep test :=
    ((test _ (generic_injective _)).ready good ⟨generic_injective _,mon,sep⟩).complete
  central {E ι n} _ _ _ _ {P} s t V δ good mon sep m dvd ne test := by
    have h := (test _ (generic_injective P)).central good
      ⟨generic_injective _,mon,sep⟩ dvd m ne
    obtain ⟨Q,p⟩ := h.and (shrink P)
    have a := (p Q .refl).2
    exact ⟨Q,a,fun R b f e => ((p R b).1 (b.trans a) f e).equipped⟩
