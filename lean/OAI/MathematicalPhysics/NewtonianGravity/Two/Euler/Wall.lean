module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs

/-!
# Walls and binary splits

Recall that wall A (bc) corresponds to the Jacobi split B; wall B (ab)
to split A. The orientations of the Jacobi vectors agree with the
positive coordinates used inside the ordered collinear wedge.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wall

open Triple

/-- Binary split at this wall. -/
def split : Wall → Split
  | A => .B
  | B => .A

@[simp] theorem split_A : A.split = .B := rfl

@[simp] theorem split_B : B.split = .A := rfl

theorem split_injective : Function.Injective split := by
  rintro (_|_) (_|_) h
  · rfl
  · cases h
  · cases h
  · rfl

@[simp] theorem split_c (D : Wall) : D.split.c = D.idx := by
  cases D <;> rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wall
