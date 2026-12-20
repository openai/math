module
public import OAI.NumberTheory.HeckeWeil.G.Web

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Powers with right bracketing

We include the unit even at positive exponents.
-/

variable {F : Frame} {A : F}

/-- Register power. -/
@[implicit_reducible] def powReg (A : F) : ℕ → F
  | 0 => F.unit
  | n + 1 => A ▣ powReg A n

variable {W : Web F}

/-- Tensor power. -/
def powPt (x : W A) : (n : ℕ) → W (powReg A n)
  | 0 => 0
  | n + 1 => x ⊗ᵍ powPt x n

@[simp] theorem powPt_zero (x : W A) : powPt x 0 = 0 := rfl

theorem powPt_succ (x : W A) (n : ℕ) : powPt x (n + 1) = x ⊗ᵍ powPt x n := rfl

end OAI.NumberTheory.HeckeWeil.G
