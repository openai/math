module

public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.Basic

/-! Dimension of invariants, shorthand for Hom-dimension from 1. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} {G : Type*} [Field k] [Group G]

/-- Dimension of invariants. -/
abbrev h0 (X : FRep k G) : ℕ := (1 : FRep k G).homDim X

theorem Iso.h0 {X Y : FRep k G} (i : X.Iso Y) : X.h0 = Y.h0 :=
  (Iso.refl 1).homDim i

end OAI.NumberTheory.Langlands.FRep
