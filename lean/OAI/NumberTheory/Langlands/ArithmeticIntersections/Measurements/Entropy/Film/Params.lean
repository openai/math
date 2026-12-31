module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Fixed parameters in resolution

The coefficient ring `O` with integral basis. Fix also the powering prime 2 or 3
and ramification index (only meaningful at that prime).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

structure Frame (O : Type) [CommRing O] where
  Index : Type
  [fintype : Fintype Index]
  [nonempty : Nonempty Index]
  coord : O ≃+ (Index → ℤ)

attribute [instance] Frame.fintype Frame.nonempty

structure Params (O : Type) [CommRing O] where
  box : Frame O
  p : ℕ
  two_three : p = 2 ∨ p = 3
  e : ℕ
  e_pos : 0 < e
  uu : O

namespace Frame
variable {O : Type} [CommRing O] (b : Frame O)

/-- Basis element. -/
def unit (i : b.Index) : O :=
  by classical exact b.coord.symm (Pi.single i 1)

/-- Bound on absolute coordinates. -/
def Small (x : O) (B : ℝ) : Prop := ∀ i, |(b.coord x i : ℝ)| ≤ B

/-- Box [0,N). -/
def InBox (N : ℕ) (x : O) : Prop := ∀ i, 0 ≤ b.coord x i ∧ b.coord x i < N

/-- Width bound in exponential units. -/
def Bound {Ω : Type*} (x : Ω → O) (B : ℝ) : Prop := ∀ w, b.Small (x w) B

end Frame


end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
