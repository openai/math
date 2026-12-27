module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Frobenius

/-!
# Relative inertia and Frobenius at finite places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField
open scoped Pointwise

namespace BSD.FPlace

variable (K : Type) [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (w : FPlace L)

/-- Relative decomposition subgroup. -/
def decompOver : Subgroup Gal(L/K) :=
  MulAction.stabilizer Gal(L/K) w.asIdeal

/-- Relative inertia subgroup. -/
def inertiaOver : Subgroup Gal(L/K) :=
  w.asIdeal.inertia Gal(L/K)

instance : Finite (𝓞 L ⧸ w.asIdeal) :=
  w.asIdeal.finiteQuotientOfFreeOfNeBot w.toPrime.ne_bot

omit [NumberField K] in
lemma inertiaOver_le : w.inertiaOver K ≤ w.decompOver K :=
  w.asIdeal.inertia_le_stabilizer

variable [IsGalois K L]

/-- Arithmetic Frobenius (relative to `K`). -/
def frobOver : Gal(L/K) := arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal

lemma frobOver_spec : IsArithFrobAt (𝓞 K) (w.frobOver K) w.asIdeal :=
  IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal

lemma frobOver_mem : w.frobOver K ∈ w.decompOver K :=
  (w.frobOver_spec K).mem_stabilizer

end BSD.FPlace

end OAI.NumberTheory.BirchSwinnertonDyer
