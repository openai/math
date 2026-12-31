module

public import OAI.CategoryTheory.Langlands.SeqA.Live
public import OAI.NumberTheory.Langlands.SerreLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Prolongation

This plays the role of Ind-completion relative to a length. It allows infinite
length, still faithful. Implemented as Serre quotient on sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal

universe u
variable [Serre.Available.{u}] (C : Ac.{u}) [Abel C] [Measured C]

def Prolongation.quotient : Serre.Quo (SeqA.length C).serre := Serre.quo _

@[instance_reducible] def Prolongation : Ac := (Prolongation.quotient C).cat

namespace Prolongation

instance : Abel (Prolongation C) :=
  inferInstanceAs (Abel (quotient C).cat)

/-- Pass a sequence to the limit. -/
@[instance_reducible] def Q : AF (SeqA C) (Prolongation C) := (quotient C).F

/-- Canonical inclusion. -/
@[instance_reducible] def inc : AF C (Prolongation C) := (SeqA.const C).seq (Q C)

/-- Extended length. -/
def length : Length (Prolongation C) ℝ≥0∞ :=
  (quotient C).length (SeqA.length C) fun _ => id

theorem faithful : (length C).Faithful :=
  (quotient C).length_faithful _ (fun _ => id) fun _ => id

theorem Q_exact : (Q C).Exact := (quotient C).exact

theorem inc_exact : (inc C).Exact := SeqA.shape.const_exact.seq (Q_exact C)

variable {C}

@[instance_reducible]
def repr (X : Prolongation C) : SeqA C := (quotient C).repr X

theorem length_Q (X : SeqA C) : length C (Q C X) = SeqA.length C X := rfl

@[simp] theorem length_inc (X : C) :
    length C (inc C X) = ENNReal.ofReal (len C X) :=
  SeqA.length_const X

theorem inc_faithful (C : Ac.{u}) [Abel C] [Measured C] : (inc C).Faithful := by
  refine (inc_exact C).faithful_iff.mpr fun X h => (len_faithful C).eq_zero.mp ?_
  have := (length C).isZero h
  rw [length_inc, ENNReal.ofReal_eq_zero] at this
  exact this.antisymm ((len C).nonneg X)

end Prolongation
end OAI.CategoryTheory.Langlands
