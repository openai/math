module

public import OAI.NumberTheory.Langlands.Hint
public import OAI.NumberTheory.Langlands.ALab.Flag
public import OAI.NumberTheory.Langlands.ALab.Hom

/-!
# Difference quotient flag

Use `b-a` as in Paper 7 wave-entropy EN2; in coordinates,
`(q,k)` stands for `(k,q+k)`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ALab.Flag

open Lab

variable {K : LabelKit}

/-- Difference quotient, kernel identified by the diagonal. -/
def diff (A : ALab K) : Flag A (A.prod A) A where
  i := Hom.pair (.id _) (.id _)
  p := Hom.snd _ _ - Hom.fst _ _
  σ := (Hom.inr A A).toMap
  injective := fun _ _ h => congrArg Prod.fst h
  exact' := by
    intro x
    constructor
    · intro h
      exact ⟨x.1, Prod.ext rfl (sub_eq_zero.mp h).symm⟩
    · rintro ⟨a, rfl⟩
      exact sub_self a
  sec q := sub_zero q

variable (A : ALab K)

@[simp] theorem diff_i_apply (k : A) : (diff A).i k = (k, k) := rfl
@[simp] theorem diff_p_apply (x : A.prod A) : (diff A).p x = x.2 - x.1 := rfl
@[simp] theorem diff_σ_apply (q : A) : (diff A).σ q = (0, q) := rfl

@[simp]
theorem diff_coord_symm_apply (x : A × A) :
    (diff A).coord.symm x = (x.2, x.1 + x.2) :=
  Prod.ext (zero_add x.2) rfl

@[simp]
theorem diff_coord_apply (x : A.prod A) :
    (diff A).coord x = (x.2 - x.1, x.1) := by
  apply (diff A).coord.symm.injective
  simp

/-- Split flag with first component as kernel. -/
def right (B : ALab K) : Flag A (A.prod B) B where
  i := Hom.inl A B
  p := Hom.snd A B
  σ := (Hom.inr A B).toMap
  injective := fun _ _ h => congrArg Prod.fst h
  exact' := by
    intro x
    constructor
    · intro h
      exact ⟨x.1, Prod.ext rfl h.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  sec _ := rfl

@[simp]
theorem right_coord (B : ALab K) : (right A B).coord = Gate.swap A.lab B.lab := by
  ext1 x
  apply (right A B).coord.symm.injective
  rw [Gate.symm_apply_apply, coord_symm_apply]
  exact Prod.ext (zero_add x.1).symm (add_zero x.2).symm

end OAI.NumberTheory.Langlands.ALab.Flag
