module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase

/-!
# Auxiliary markings for spindle construction

Typical example: physical and literal archives. A pool describes the
possible choices of a system, more precisely its marking.
`Gathers` asks to be able to retain **some** choice on passage,
not necessarily unique. No cardinality bound on a system or on
the collection of systems is needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Cardinal

variable [LMS.RevalueAPI.{0}]

abbrev Pool (B : Base) := Set (Marking B)

namespace Pool

variable {B : Base}

def Carries (P : Pool B) {I : Type} {U : UFrame I} (r : B.Home U) : Prop :=
  ∀ m : I → Marking B, (∀ i, m i ∈ P) → ∃ m' ∈ P, Marking.Lifts r m m'

def Gathers (P : Pool B) : Prop :=
  ∀ {I : Type} (U : UFrame I) [U.CI], #I ≤ 𝔠 →
    ∃ r : B.Home U, r.p.T.IsDense ∧ P.Carries r

def Spools (P : Pool B) (T : PlaceTower) : Prop :=
  ∃ m ∈ P, ∃ s : Spindle B.R, ∃ d : Flow B s,
    s.Valid B.pal Set.univ 1 ∧ d.Good T ∧ Marking.Joint (d.marking T ⊔ m)

end Pool

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
