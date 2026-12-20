module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB

/-!
# Push of a TB: the matrix criterion
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Matrix

variable {X Y : Scheme.{0}} {i j : Type}
  [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

/-- B models push of A, with witness map F. Used over finite f. -/
structure TB.IsPush (B : Y.TB j) (f : X ⟶ Y) (A : X.TB i) (F : Matrix i j X.R0) : Prop where
  hom : (B.pull f).Hom A F
  bijective : Function.Bijective (fun v ↦ F *ᵥ (f.r0 ∘ v))

end AlgebraicGeometry.Scheme
