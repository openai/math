module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Desk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Compare

/-!
Readings on full Tri; shared by Seed and LAND.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri

variable {F S D : Type} [Field F] [CharZero F] [Fintype D]
variable (u : RawX F S) (fmt : Format S D)
variable {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B]

/-- Weakest properties of reading needed in the coupon argument:
full pages assigned points, stable for moves, pairing and shifts.
Offset gives domination of raw. -/
structure Reading (T : LMS B) (Z : Row B) where
  read {R C} [Fintype R] [Nonempty R] [Fintype C] : Tri F R D C → T (Z.reps R)
  offset : ℝ
  dom {R C} [Fintype R] [Nonempty R] [Fintype C] {X : Tri F R D C} :
    X.Full → u.val fmt X ≤ rk (read X) + offset
  mono {R C C'} [Fintype R] [Nonempty R] [Fintype C] [Fintype C']
      {X : Tri F R D C} {Y : Tri F R D C'} :
    X.Full → X.Free Y → read X ≤ read Y
  origin (R) [Fintype R] [Nonempty R] :
    read (.base F R D) = 0
  shift {R C} [Fintype R] [Nonempty R] [Fintype C] {X : Tri F R D C} :
    X.Full → ∀ t, read (X.shift t) = BT.shift (read X) t
  gate {R R' C} [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R'] [Fintype C]
      {X : Tri F R D C} (g : MatIso R R') :
    X.Full → read (X.gate g) = T.gate g (read X)
  pair {R R' C C'} [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R']
      [Fintype C] [Fintype C'] {X X' : Tri F R D C} {Y Y' : Tri F R' D C'} :
    X.Full → X'.Full → Y.Full → Y'.Full →
    let n : ℝ := Fintype.card R
    let m : ℝ := Fintype.card R'
    (n+m) * rk (read (X.pair Y)) = n * rk (read X) + m * rk (read Y) ∧
      (n+m) * dist (read (X.pair Y)) (read (X'.pair Y')) ^ 2 =
        n * dist (read X) (read X') ^ 2 + m * dist (read Y) (read Y') ^ 2


namespace Reading

variable {u fmt} {T : LMS B} {Z : Row B}
variable (r : Reading u fmt T Z)
variable {R C : Type} [Fintype R] [Nonempty R] [Fintype C]

/-- The reading's height. -/
def ht (X : Tri F R D C) : ℝ := rk (r.read X) + r.offset

/-- Assumptions needed at a single coupon. -/
structure Good (s : ℝ) (ts : Set ℝ) (G : ℝ → ℝ → ℝ) (P : Tri F R D C) : Prop where
  hit : r.ht P = u.val fmt P
  dyad : ∀ τ : Equiv.Perm R, Function.Involutive τ →
    ∀ t ∈ ts, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop,
      press u fmt (Fin (2 ^ j)) P τ (s*√(2^j)*t) ≤
        s*√(2^j) * (G (dist (r.read P) (r.read (P.move τ)) / s) t + ε)

end Reading

variable {R C I : Type} [Fintype R] [Nonempty R] [Fintype C]

def Wins (A : Tri F R D C) (σ : I → Equiv.Perm R) (Gates : Finset (MatIso R R))
    (M s H δ μ : ℝ) : Prop :=
  ∃ (R' C' : Type) (_ : Fintype R') (_ : Nonempty R') (_ : Fintype C')
    (P : Tri F R' D C'),
  P.Full ∧ ∀ {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B]
    {T : LMS B} {Z : Row B} (r : Reading u fmt T Z) {ts G},
      Gentle G → r.Good s ts G P →
      ∃ w y : T (Z.reps R), Hits u fmt A σ Gates M s H δ μ ts G w y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
