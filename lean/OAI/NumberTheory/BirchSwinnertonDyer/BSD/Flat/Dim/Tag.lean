module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Sim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BV

/-!
### Tag tape predicate

A tag tape has a sending and a receiving array and an address at the
receiving side for each slot. Valid iff addresses bijective and each
received word equals the addressed sent word.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

abbrev TagTape (g w : ℕ) :=
  (Fin (2^g) → Fin (2^g)) × (Fin (2^g) → BitVec w) × (Fin (2^g) → BitVec w)

variable {g w : ℕ}

namespace TagTape

abbrev addr (t : TagTape g w) := t.1
abbrev send (t : TagTape g w) := t.2.1
abbrev recv (t : TagTape g w) := t.2.2

def Valid (t : TagTape g w) : Prop :=
  Function.Bijective t.addr ∧ ∀ i, t.recv i = t.send (t.addr i)

instance (t : TagTape g w) : Decidable t.Valid := Classical.propDecidable _

def wt (t : TagTape g w) : ℚ := if t.Valid then 1 else 0

def idle (g w : ℕ) : TagTape g w := (id, fun _ ↦ 0, fun _ ↦ 0)

lemma valid_idle : Valid (idle g w) := ⟨Function.bijective_id, fun _ ↦ rfl⟩

lemma card (g w : ℕ) : Fintype.card (TagTape g w) = 2^((g+w+w)*2^g) := by
  simp [TagTape, pow_mul, pow_add, mul_pow, mul_assoc]

end TagTape

/-- Flagged tags need validation only when flag is true. -/
abbrev FlagTape (g w : ℕ) := Bool × TagTape g w

namespace FlagTape

def Valid (t : FlagTape g w) : Prop := t.1 → t.2.Valid
instance (t : FlagTape g w) : Decidable t.Valid := Classical.propDecidable _
def wt (t : FlagTape g w) : ℚ := if t.Valid then 1 else 0

def enabled {I : Type} [Fintype I] (t : I → FlagTape g w) : ℕ :=
  ∑ i, (t i).1.toNat

end FlagTape

/--
Easy with one tag call: a kernel (function of open pins) obtained by
closing one additional open tag tape, i.e. summing out over valid instances.
-/
def Tagged {α : Type} [View α] (g w c : ℕ) (x : α → ℚ) : Prop :=
  ∃ y : α × TagTape g w → ℚ, Easy c y ∧
    ∀ a, x a = ∑ t : TagTape g w, if t.Valid then y (a,t) else 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
