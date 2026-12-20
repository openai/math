module
public import OAI.NumberTheory.BSD.C03.Slope.Generate
public import OAI.NumberTheory.BSD.C03.Slope.GridLower
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Grid.Bundle

/-!
# Tensor prefixes of bundles

A convolving arithmetic category has explicit tensor-prefix formulas,
by the staircase argument on the bundle grid.

Also the lower bounds for calls are automatic, so it is enough to
check upper bounds to establish convolution or tilted compatibility.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} [A.Tensor]

theorem Generates.tilted_of_upper {ι : Sort*} {X : ι → A.Bundle} (g : Generates X)
    (u : ∀ i j, ((X i).rect (X j)).TiltedUpper (X i).D (X j).D (X i ⊗ᵦ X j).D) :
    A.Tilted :=
  g.tilted fun i j => (u i j).tilted_of_grid (X i).closed_D (X j).closed_D
    (X i ⊗ᵦ X j).closed_D ((X i).grid (X j))

theorem conv_of_upper
    (u : ∀ B C : A.Bundle, (B ⊗ᵦ C).call ≤ (B.law * C.law).call) :
    A.Conv where
  convolution B C :=
    (B.grid C).law_of_call_upper B.closed_D C.closed_D (B ⊗ᵦ C).closed_D (u B C)

namespace Bundle
variable [A.Conv] (B C : A.Bundle)

theorem hn : (B.rect C).HN B.D C.D (B ⊗ᵦ C).D :=
  (B.grid C).hn B.closed_D C.closed_D (B ⊗ᵦ C).closed_D (B.law_tens C)

theorem strict_tens (t : ℝ) :
    (B ⊗ᵦ C).strict t = ⨆ s, B.strict s ⊗ₛ C.strict (t - s) :=
  (B.hn C).strict t

variable {B} {s : ℝ}

theorem Semistable.strict_tens_left (h : B.Semistable s) (C : A.Bundle) (t : ℝ) :
    (B ⊗ᵦ C).strict t = ⊤ ⊗ₛ C.strict (t - s) :=
  (B.hn C).strict_right h.slopesLE.strict h.slopesGE.weak t

theorem Semistable.weak_tens_left (h : B.Semistable s) (C : A.Bundle) (t : ℝ) :
    (B ⊗ᵦ C).weak t = ⊤ ⊗ₛ C.weak (t - s) :=
  (B.hn C).weak_right h.slopesLE.strict h.slopesGE.weak t

theorem Semistable.strict_tens_right (h : B.Semistable s) (C : A.Bundle) (t : ℝ) :
    (C ⊗ᵦ B).strict t = C.strict (t - s) ⊗ₛ ⊤ :=
  (C.hn B).swap.strict_right h.slopesLE.strict h.slopesGE.weak t

theorem Semistable.weak_tens_right (h : B.Semistable s) (C : A.Bundle) (t : ℝ) :
    (C ⊗ᵦ B).weak t = C.weak (t - s) ⊗ₛ ⊤ :=
  (C.hn B).swap.weak_right h.slopesLE.strict h.slopesGE.weak t

end Bundle
end OAI.NumberTheory.BSD.AC
