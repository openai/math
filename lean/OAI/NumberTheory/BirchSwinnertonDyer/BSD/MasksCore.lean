module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Split

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Masks.Table
open P2

variable {P : Pencil} {a : ℚ} {I : Type} [Fintype I]

/-- Admissible at some pole. -/
@[expose] def Valid (T : Table P a I) : Prop := ∃ c, T.Admissible c

/-- A lower-cost option for a single (typically coarse) mask. -/
structure Pays (T : Table P a I) (A : Set I) (c : Pole) : Prop where
  valid : T.Valid
  nonneg : 0 ≤ c
  affordable (y : AbsPlace) : T.Affordable y.abs A (c (.inl y))

variable {T : Table P a I} {c : Pole}

lemma Admissible.valid (h : T.Admissible c) : T.Valid := ⟨_, h⟩

lemma Admissible.pays (h : T.Admissible c) (A : Set I) : T.Pays A c :=
  ⟨h.valid, h.nonneg, fun y => h.affordable y A⟩

end BSD.P4.Masks.Table

namespace BSD.P2.Realization
open P4.Masks SharedCat

/-- Interpolation selector. Laws in `API`. -/
noncomputable def mask (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
    {I : Type} [Finite I] (T : Table s.P s.a I) (A : Set I) :
    Motion (R.sWire x) (R.sWire x) := by
  exact R.jetSplit x ((T.deck s).job Aᶜ) ((T.deck s).job A)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
