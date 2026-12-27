module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Jets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference

/-! Restriction of the pencil family. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open H

variable {ι κ : Type} {P : ι → Pencil}

def Table.restrict {X : Type*} (s : Table P X) (f : κ ↪ ι) :
    Table (P ∘ f) X :=
  ⟨s.cut, fun i => s.jet (f i)⟩

/-- Table models on all finite subfamilies. -/
def Table.Valid {X : Type*} [CompleteLattice X] [MetricSpace X]
    [SharedCat.LengthLattice X] [CompleteSpace X]
    (s : Table P X) (u : Factorial) (a : ι → ℚ) (w : ℝ) :=
  ∀ {κ : Type} [Finite κ] (f : κ ↪ ι),
    (s.restrict f).Models (reference u (P ∘ f) (a ∘ f)) w

namespace Tape.Jets
variable {A : Arith} {T : Tape A}

def restrict (J : T.Jets P) (f : κ ↪ ι) : T.Jets (P ∘ f) where
  jet w i := J.jet w (f i)

/-- Tape section laws on all finite subfamilies. -/
def Valid (J : T.Jets P) (u : Factorial) (a : ι → ℚ) :=
  ∀ {κ : Type} [Finite κ] (f : κ ↪ ι),
    (J.restrict f).Models (reference u (P ∘ f) (a ∘ f))

lemma Valid.table {J : T.Jets P} {u : Factorial} {a : ι → ℚ}
    (h : J.Valid u a) (w) : (J.table w).Valid u a w :=
  fun f => (h f).tables w

end Tape.Jets
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
