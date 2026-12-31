module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Defs

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

open Real Set

/-- One leg of a scalar passage, parameterized by angle from the wall.
The sign is -1 going towards the wall, +1 leaving. -/
structure ScalarLeg (m : Wedge) (D : Wall) (sign : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn f (Icc 0 (m.theta D))
  bounds : MapsTo f (Icc 0 (m.theta D)) (Icc (-1) 1)
  deriv : ∀ t ∈ Ioo 0 (m.theta D),
    HasDerivAt f (sign * √(m.V (m.ang D t) / m.star - f t ^ 2) / 2) t

/-- Scalar passage starting at scaled radial speed u and ending at v. -/
def ScalarRun (m : Wedge) (D : Wall) (u v : ℝ) : Prop :=
  ∃ f g, m.ScalarLeg D (-1) f ∧ m.ScalarLeg D 1 g ∧
    f (m.theta D) = u ∧ f 0 = g 0 ∧ g (m.theta D) = v

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass

open Euler Wall

/-- The tested rectangles, homogenized. -/
def Region (a b c : ℝ) : Prop :=
  (a ≤ b ∧ b ≤ 5 * a ∧ a ≤ c ∧ c ≤ 5 * a ∧
    (32 * b ≤ 33 * a ∨ 9 * a ≤ 8 * b ∨ 33 * a ≤ 32 * c)) ∨
  (b ≤ a ∧ 8 * a ≤ 9 * b ∧ b ≤ c ∧ 32 * c ≤ 33 * b)

theorem region_of_ordered {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h : c ≤ 5 * a) :
    Region a b c := by
  refine .inl ⟨hab, hbc.trans h, hab.trans hbc, h, ?_⟩
  rcases le_total (32 * b) (33 * a) with h | h
  · exact .inl h
  · exact .inr (.inr (h.trans (mul_le_mul_of_nonneg_left hbc (by norm_num))))

def Spec : Prop :=
  ∀ {m : Wedge} {vA vB vAB vBA : ℝ},
    m.Pos → Region (m 0) (m 1) (m 2) →
    m.ScalarRun A (-1) vA → m.ScalarRun B vA vAB →
    m.ScalarRun B (-1) vB → m.ScalarRun A vB vBA →
    0 < vA + vAB ∨ (vB + vBA < 0 ∧ 0 < vAB + vBA)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Mass
