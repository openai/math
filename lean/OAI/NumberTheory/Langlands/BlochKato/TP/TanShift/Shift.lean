module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Entropy base change for tangents -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Arbitrarily large; only serves to dominate the bound for `Zoom`s. -/
def TanShift.size (E : Point) : Cardinal :=
  Cardinal.mk (Set (Set (Set (ℚ × E.M))))

/-- Once-only unscaled change of base along ℕ. Its entropy point `target`
will host all the archimedean objects in one reconstruction problem. -/
structure TanShift (E : Point) extends
    Point.Transfer (fun _ => E) (hyperfilter ℕ) (fun _ => (1 : ℝ≥0∞))
      (fun _ => TanShift.size E)

namespace TanShift

variable {E : Point} (T : TanShift E)

theorem exists_of_completion (E : Point) (h : Point.Completion) : Nonempty (TanShift E) :=
  (h _ _ _ _ (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)).map mk

abbrev copy (X : Type) [MulAction E.M X] [Nonempty X] :=
  T.Obj (fun _ => X)

abbrev extend {X Y : Type} [AddCommGroup X] [Module E.R X]
    [AddCommGroup Y] [Module E.R Y] (f : X →ₗ[E.R] Y) : T.copy X →ₗ[T.target.R] T.copy Y :=
  T.lin (fun _ => f)

abbrev cset {X : Type} [MulAction E.M X] [Nonempty X] (s : Set X) : Set (T.copy X) :=
  T.set (fun _ => s)

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
