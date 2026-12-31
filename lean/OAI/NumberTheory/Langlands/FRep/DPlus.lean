module

public import OAI.NumberTheory.Langlands.FRep.H0
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.PlacesGalois
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-! Invariants at infinity -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {F k : Type} [Field F] [NumberField F] [Field k]

/-- Sum of dimensions of local invariants at the infinite places. -/
def dPlus (X : FRep k (AbsGal F)) : ℕ :=
  ∑ v : NumberField.InfinitePlace F, (X.galRes v.loc).h0

theorem Iso.dPlus {X Y : FRep k (AbsGal F)} (e : X.Iso Y) : X.dPlus = Y.dPlus :=
  Finset.sum_congr rfl fun v _ => (e.galRes v.loc).h0
