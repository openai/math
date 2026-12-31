module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Cast

/-!
# Fees at unit price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : TriCat.{0}}

/-- Bounded linear family of real charges. -/
structure Sound (P : Price D) (f : V →ₗ[ℝ] (D → ℝ)) : Prop where
  charge w : IsCharge (f w)
  bound : ∃ c : ℝ, ∀ w v, |f w v| ≤ c * ‖w‖ * P.mass v

structure Paid (X : Cast)
    (x : V →ₗ[ℝ] (X.O.Act → ℝ))
    (f : Index → V →ₗ[ℝ] (X.C.Act → ℝ)) : Prop where
  wage : Sound (X.O.P I) x
  charge i w : IsCharge (f i w)
  bound : ∃ c : ℝ, ∀ i w v, |f i w v| ≤ c * ‖w‖ * (X.C.P I).mass v
  compare i w v : f i w (X.left.obj v) = x w ((X.right i).obj v)
  shift i j w v : f i w ((X.shift j).obj v) = f (i*j) w v

