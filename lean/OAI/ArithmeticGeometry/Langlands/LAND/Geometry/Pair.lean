module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Table
public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Duo

/-!
# Pair plays on a common board layout
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Slot

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {E : Type} [NormedAddCommGroup E]
variable {n m : ℕ} {Y : Finset E} {δ : ℝ} {G : Gates (4^n)}
variable {B : Table S n m Y δ G} (T : Tray B)
variable {k l : ℕ}

def pairBlock (h : k+l ≤ m) : Duo (Fin (m-(k+l))) (Fin k) (Fin l) (Fin m) :=
  ⟨((Equiv.refl _).sumCongr finSumFinEquiv).trans (block h)⟩

namespace Tray

variable {I : Type} [Finite I] (D : Duo I (Fin k) (Fin l) (Fin m))

def lift (x : S (T.cloud.A.reps (Bits (4^n) k × Bits (4^n) l))) :
    S (B.row.reps (Word n (Fin m))) :=
  pad S D.pair x

theorem distance (x y) : dist (T.lift D x) (T.lift D y) = dist x y :=
  dist_pad S D.pair x y

theorem gapLift (x y) (t : ℝ) :
    gap (T.lift D x) (shift (T.lift D y) t) = gap x (shift y t) :=
  gap_pad S D.pair x y t

theorem lift_left (y : E) :
    T.lift D (T.cloud.left k l y) = pad S (weave D.left) (T.x k y) :=
  D.pad_left S (T.x k y)

theorem lift_right (y : E) :
    T.lift D (T.cloud.right k l y) = pad S (weave D.right) (T.x l y) :=
  D.pad_right S (T.x l y)

theorem lift_both (y : E) :
    T.lift D (T.cloud.both k l y) = pad S (weave (D.both finSumFinEquiv)) (T.x (k+l) y) :=
  D.pad_both S finSumFinEquiv (T.x (k+l) y)


theorem flips (D : Duo I (Fin k) (Fin k) (Fin m)) (y : E) :
    S.gate (move n (route D.left D.right (.refl _))) (T.lift D (T.cloud.left k k y)) =
      T.lift D (T.cloud.right k k y) := by
  rw [lift_left,lift_right]
  exact route_pad D.left D.right (.refl _) S _

variable (h : k+l ≤ m) {y : E}
include h

theorem left (hy : y ∈ Y) :
    B.plays (tag D.left none (some ⟨y,hy⟩))
      (T.lift D (T.cloud.left k l y)) := by
  rw [lift_left]
  exact T.play (by omega) hy _

theorem right (hy : y ∈ Y) :
    B.plays (tag D.right none (some ⟨y,hy⟩))
      (T.lift D (T.cloud.right k l y)) := by
  rw [lift_right]
  exact T.play (by omega) hy _

theorem both (hy : y ∈ Y) :
    B.plays (tag (D.both finSumFinEquiv) none (some ⟨y,hy⟩))
      (T.lift D (T.cloud.both k l y)) := by
  rw [lift_both]
  exact T.play (by omega) hy _


end Tray
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
