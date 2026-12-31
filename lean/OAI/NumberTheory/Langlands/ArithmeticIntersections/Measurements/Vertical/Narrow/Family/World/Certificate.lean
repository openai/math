module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Brace

/-!
Positive raw witness for projecting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open Assembly Model

namespace Family.World

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

variable (w : A.World)

/-- Liveness uniformly on bounded sets in a ray. -/
def Sight (I : Set ℝ) (X : Raw p Ls) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in A.U, ∀ t ∈ I, |t| ≤ k → (w.k n).Live t (X n)

/-- Vertical cut below and above nonzero c. -/
structure Cut (t b c : ℝ) (X Y : Raw p Ls) : Prop where
  below : w.Sight (Set.Ici t) Y
  above : w.Sight (Set.Iic t) (X - Y)
  right (k : ℕ) : w.Val (t + k) Y (b - k * c)
  left (k : ℕ) : w.Val (t - k) (X - Y) (b + k * c)

/-- Wall rays at one band. -/
def Bracket (t : ℝ) (X : Raw p Ls) (α : Apt N) (C : Cell Plane) (n : ℕ) : Prop :=
  ∃ b Y Z, w.Cut t b (-radius n) X Y ∧ w.Cut t b (radius n) (X-Y) Z ∧
    ∃ F : Parapet.Frame C, ∀ f ∈ F.walls,
      ∃ g, ∀ k : ℕ, w.Secured α Z (g + (k : ℝ) • f)

/-- Representation on a cell: all band projections have corresponding
rays of readings. -/
def Placed (t : ℝ) (X : Raw p Ls) (α : Apt N) (C : Cell Plane) : Prop :=
  w.Live t X ∧ ∀ n, w.Bracket t X α C n

/-- Countably witnessed vertical and apartment conditions. Given a live
X, certifies Y is a projection output in every model. -/
def Certificate (t : ℝ) (X : Raw p Ls) (α : Apt N) (C : Cell Plane) (Y : Raw p Ls) : Prop :=
  ∃ S : Finset (Cell Plane), Cell.IsSubdivision S ⊤ ∧ C ∈ S ∧
    ∃ f : Cell Plane → Raw p Ls,
      (∀ D ∈ S, w.Placed t (f D) α D) ∧ w.Null t (X - ∑ D ∈ S, f D) ∧ f C = Y

end Family.World

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
