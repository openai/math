module
public import OAI.NumberTheory.BSD.C10.Query.Shot

set_option autoImplicit false
open scoped Quaternion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10

def QAtom.dilate (r : ℝ) (q : QAtom) : QAtom where
  q := r • q.q
  actual i := r • q.actual i
  offset i := q.offset i + 2 * Real.log r
  actual_bound := by
    obtain ⟨b,h⟩ := q.actual_bound
    exact ⟨‖r‖ * b, fun i => (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))⟩
  offset_bound := by
    obtain ⟨b,h⟩ := q.offset_bound
    exact ⟨b + 2 * Real.log r, fun i => by gcongr; exact h i⟩
  lim := q.lim.const_smul r

namespace Shot

variable {A B : Type}

/-- Dilate the shot, translating its windows. Meant for positive `r`. -/
@[implicit_reducible]
def dilate (r : ℝ) (s : Shot) : Shot :=
  ⟨s.supp, fun i => (s.atom i).dilate r⟩

@[simp]
theorem col_dilate (r : ℝ) (s : Shot) : (s.dilate r).col = r • s.col := rfl

namespace At

@[implicit_reducible]
def dilate (r : ℝ) (q : At A) : At A := ⟨q.s.dilate r, q.emb⟩

@[simp]
theorem dilate_emb (r : ℝ) (q : At A) : (q.dilate r).emb = q.emb := rfl

@[simp]
theorem col_dilate (r : ℝ) (q : At A) : (q.dilate r).col = r • q.col :=
  Matrix.mul_smul _ r _

theorem push_dilate (f : A ↪ B) (r : ℝ) (q : At A) :
    (q.dilate r).push f = (q.push f).dilate r := rfl

end At
end Shot
end OAI.NumberTheory.BSD.C10
