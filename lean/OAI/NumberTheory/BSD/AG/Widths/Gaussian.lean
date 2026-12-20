module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Gaussian scalars as subrings of ℂ
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD

/-- Gaussian integers. -/
def ZI : Subring ℂ where
  carrier := {z | (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a+c, by simp [ha, hc]⟩, ⟨b+d, by simp [hb, hd]⟩⟩
  mul_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨⟨a*c-b*d, ?_⟩, ⟨a*d+b*c, ?_⟩⟩ <;> simp [ha, hb, hc, hd]

/-- Gaussian rationals. -/
def QI : Subfield ℂ where
  carrier := {z | (∃ a : ℚ, z.re = a) ∧ (∃ b : ℚ, z.im = b)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a+c, by simp [ha, hc]⟩, ⟨b+d, by simp [hb, hd]⟩⟩
  mul_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨⟨a*c-b*d, ?_⟩, ⟨a*d+b*c, ?_⟩⟩ <;> simp [ha, hb, hc, hd]
  inv_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a/(a*a+b*b), ?_⟩, ⟨-b/(a*a+b*b), ?_⟩⟩ <;>
      simp [Complex.normSq_apply, ha, hb]

variable {z : ℂ}

theorem zi_le_qi : ZI ≤ QI.toSubring := by
  rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨a, by simp [ha]⟩, ⟨b, by simp [hb]⟩⟩

@[simp] theorem ratCast_mem_QI (r : ℚ) : (r : ℂ) ∈ QI :=
  SubfieldClass.ratCast_mem _ _

theorem mem_ZI_of_half (h : z / 2 ∈ ZI) : z ∈ ZI := by
  simpa using ZI.add_mem h h

theorem I_mem_ZI : Complex.I ∈ ZI :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem mem_ZI :
    z ∈ ZI ↔ (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) := Iff.rfl

theorem star_mem_ZI : z ∈ ZI → star z ∈ ZI := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩

theorem real_mem_ZI (h : z ∈ ZI) (h' : z.im = 0) : ∃ a : ℤ, z = a :=
  h.1.imp fun _ ha => Complex.ext (by simpa) (by simpa)

theorem I_mem_QI : Complex.I ∈ QI :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem mem_QI :
    z ∈ QI ↔ (∃ a : ℚ, z.re = a) ∧ (∃ b : ℚ, z.im = b) := Iff.rfl

theorem star_mem_QI : z ∈ QI → star z ∈ QI := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩

theorem real_mem_QI (h : z ∈ QI) (h' : z.im = 0) : ∃ a : ℚ, z = a :=
  h.1.imp fun _ ha => Complex.ext (by simpa) (by simpa)

end OAI.NumberTheory.BSD
