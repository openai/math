module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG

variable {k : Type} [CommRing k] {X : Space k}

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A subbundle embedding into a trivial bundle. -/
structure Model (U : Bundle X ι) (j : Matrix κ ι X.Fn) : Prop where
  mem : j ∈ U.hom (.free X κ)
  mono : ∃ r : Matrix ι κ X.Fn, r * j = 1

end

/-- Raw data for presenting a bundle of shape `ι`. The bundle itself
needn't enter in the data. -/
structure Presentation (X : Space k) (ι : Type) where
  /-- Presenting bundle coordinates -/
  m : Type
  [fm : Fintype m]
  [dm : DecidableEq m]
  /-- Trivial ambient bundle coordinates -/
  n : Type
  [fn : Fintype n]
  [dn : DecidableEq n]
  U : Bundle X m
  j : Matrix n m X.Fn
  p : Matrix ι m X.Fn

namespace Presentation

attribute [instance] fm dm fn dn

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `D` presents `V`: its arrows are bundle homs; j split mono, p split epi
(raw matrices). -/
structure Presents (D : Presentation X ι) (V : Bundle X ι) : Prop where
  model : Model D.U D.j
  mem : D.p ∈ D.U.hom V
  epi : ∃ s : Matrix D.m ι X.Fn, D.p * s = 1

instance : Nonempty (Presentation X ι) :=
  ⟨⟨Unit, Unit, .free _ _, 0, 0⟩⟩

/-- One choice, for determinacy. -/
def core (V : Bundle X ι) : Presentation X ι :=
  Classical.epsilon (Presents · V)

end Presentation

/-- Every vector bundle on X can be presented through a trivial bundle. -/
def Presentable (X : Space k) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] [DecidableEq ι] (V : Bundle X ι),
    ∃ D : Presentation X ι, D.Presents V

theorem Presentable.core (h : Presentable X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Bundle X ι) : (Presentation.core V).Presents V :=
  Classical.epsilon_spec (h V)

end OAI.NumberTheory.BSD.RADCOM.C11
