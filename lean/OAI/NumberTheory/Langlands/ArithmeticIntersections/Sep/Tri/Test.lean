module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RoutingAPI

/-!
# Test inputs to coupon

For proof of the pressure comparison. `extra` places alongside bare array A:
copies of A with row permutations σ and low scores, and base columns at even
lower scores for fullness (spanning property). The main block of the coupon
is A concatenated with `extra`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri

variable {F R D C C' I : Type} [Field F]

/-- Free centre domination (for trivial tariff). -/
def Free [Fintype C'] (A : Tri F R D C) (B : Tri F R D C') : Prop :=
  ∃ M : Matrix C' C F, A.mat = B.mat * M ∧ ∀ i j, M i j ≠ 0 → A.score j ≤ B.score i

def move (A : Tri F R D C) {R' : Type} (e : R ≃ R') : Tri F R' D C :=
  A.reindex e (.refl _) (.refl _)

def orbit (A : Tri F R D C) (σ : I → Equiv.Perm R) : Tri F R D (I × C) where
  mat := Matrix.of fun p j ↦ A.mat ((σ j.1).symm p.1, p.2) j.2
  score j := A.score j.2

def extra (A : Tri F R D C) (σ : I → Equiv.Perm R) (H M : ℝ) :
    Tri F R D ((R × D) ⊕ (I × C)) :=
  ((base F ..).shift (-M)).cat ((A.orbit σ).shift (-H))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri
