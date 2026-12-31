module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong

/-! # Bonus notation for tilted transforms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped NNReal

variable {R S : Arith}

namespace Bundle

variable (A : R.Bundle)

/-- Additive change to the degree objective in `tiltSup`. -/
def bonus (J : List (ℝ≥0 × A.Cut)) (x : ℝ) (U : A.Cut) : ℝ :=
  (J.map fun p => (p.1 : ℝ) * R.rank (p.2 ⊓ U).obj).sum - x * R.rank U.obj

@[simp] theorem bonus_nil (x : ℝ) (U : A.Cut) :
    A.bonus [] x U = -(x * R.rank U.obj) := by
  simp [bonus]

@[simp] theorem bonus_cons (p) (J) (x : ℝ) (U : A.Cut) :
    A.bonus (p :: J) x U = (p.1 : ℝ) * R.rank (p.2 ⊓ U).obj + A.bonus J x U := by
  simp [bonus, sub_eq_add_neg, add_assoc]

theorem tiltSup_eq_bonus (J) (x) :
    A.tiltSup J x = ⨆ U, A.d U + A.bonus J x U := by
  unfold tiltSup bonus
  refine iSup_congr fun U => ?_
  rw [EReal.coe_sub, add_sub_assoc]

theorem neutral_iff_tilt :
    A.Neutral ↔ A.deg = 0 ∧ A.tiltSup [] 0 ≤ 0 := by
  rw [tiltSup_eq_bonus]
  simp only [bonus_nil, zero_mul, neg_zero, EReal.coe_zero, add_zero, iSup_le_iff]
  exact ⟨fun h => ⟨h.deg, h.nonpos⟩, fun h => ⟨h.1, h.2⟩⟩

end Bundle

namespace Map.Strong

variable {m : Map R S} (h : m.Strong)

include h

theorem nil (A) (x) :
    (m.bundle A).tiltSup [] x = A.tiltSup [] x :=
  h A [] x

theorem neutral_iff (A) : (m.bundle A).Neutral ↔ A.Neutral := by
  have hd : (m.bundle A).deg = A.deg := m.deg_eq _
  rw [Bundle.neutral_iff_tilt, h.nil, hd, Bundle.neutral_iff_tilt]

end Map.Strong
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
