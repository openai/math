module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Coil

/-!
# A matched sensor comparison (at either normalization)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Lineup

open Measurements Epoch Filter Cuts
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

variable {X : ℕ → Type} [∀ s, Finite (X s)]

/-- A tame clip with the asserted solo price; the correction will be minus half of `a`. -/
structure End (m : ℕ → ℝ) (x : e.Clip X) (a : ℕ → ℝ) : Prop where
  tame : e.Tame m x
  price (s : ℕ) : (x s).val.price.toReal = a s

structure Pair (m : ℕ → ℝ) (x y : e.Clip X) (a b : ℕ → ℝ) (v : ℝ) : Prop where
  left : End m x a
  right : End m y b
  there : e.Curve m x y v
  back : e.Curve m y x v

abbrev Letters (x y : e.Clip X) (a b v : ℝ) :=
  Pair (fun _ => 1) x y (fun _ => a) (fun _ => b) v

end Lineup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
