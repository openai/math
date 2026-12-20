module

public import OAI.NumberTheory.BSD.C06.Lex.Grid
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Diagonal affinity; mixed square steps

For the BSD proof.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD
open scoped ComplexOrder

/-- A square step for mixed scopes. -/
inductive SquareStep (J : Scope) : Width → Prop
  | axis {i : Axis} (hi : i ∈ J) : SquareStep J (2 • i.sq)
  | smul_outer {x : MarkRow} {c : Color} {q : ℚ} (h : GoodRowIn J c x) (hq : 0 < q) :
      SquareStep J (q • FMat.outer x)

namespace SquareStep

variable {J : Scope} {d : Width}

theorem good (h : SquareStep J d) : GoodWidthIn J d := by
  cases h with
  | axis hi => exact GoodWidthIn.step hi
  | smul_outer hx _ => exact hx.smul_outer _

theorem nonneg (h : SquareStep J d) : 0 ≤ d := by
  cases h with
  | axis hi => exact (DiagonalWidthIn.step hi).nonneg
  | smul_outer _ hq =>
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonneg (Rat.cast_nonneg.mpr hq.le) (FMat.outer_nonneg _)

theorem outer {x : MarkRow} {c : Color} (h : GoodRowIn J c x) :
    SquareStep J (FMat.outer x) := by
  simpa using smul_outer h one_pos

theorem two_outer {x : MarkRow} {c : Color} (h : GoodRowIn J c x) :
    SquareStep J (2 • FMat.outer x) := by
  simpa only [two_smul] using smul_outer h (show (0 : ℚ) < 2 by norm_num)

end SquareStep

/-- Affinity for basic pencil increments, on a cone of diagonal increments. -/
def DiagAffine (J : Scope) (x : Width) (f : Width → ℝ) : Prop :=
  ∀ ⦃d⦄, DiagonalWidthIn J d → ∀ i ∈ J,
    2 * f (x + d + 2 • i.sq) = f (x + d) + f (x + d + 2 • i.sq + 2 • i.sq)

namespace DiagAffine

variable {J : Scope} {x : Width} {f g : Width → ℝ}

theorem congr (hf : DiagAffine J x f) (h : ∀ ⦃d⦄, DiagonalWidthIn J d → f (x+d) = g (x+d)) :
    DiagAffine J x g := by
  intro d hd i hi
  have hd' := hd.add (.step hi)
  rw [add_assoc x, add_assoc x, ← h hd, ← h hd', ← h (hd'.add (.step hi))]
  simpa only [← add_assoc] using hf hd i hi

theorem sub (hf : DiagAffine J x f) (hg : DiagAffine J x g) :
    DiagAffine J x (fun w => f w - g w) := by
  intro d hd i hi
  rw [mul_sub, hf hd i hi, hg hd i hi, add_sub_add_comm]

theorem add (hf : DiagAffine J x f) (hg : DiagAffine J x g) :
    DiagAffine J x (fun w => f w + g w) := by
  intro d hd i hi
  rw [mul_add, hf hd i hi, hg hd i hi, add_add_add_comm]

end DiagAffine

end OAI.NumberTheory.BSD
