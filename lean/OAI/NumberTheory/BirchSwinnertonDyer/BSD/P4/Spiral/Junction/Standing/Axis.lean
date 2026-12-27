module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Junction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Junction.Impl.Rise

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open _root_.CategoryTheory CategoryTheory Limits P3.Stars P3.Raw P3.Paired Reverb
open Rope (Sys Lines program)

variable {P : Rope.Config} {e : ℕ ↪o ℝ} {D : Set ℝ} {n : Node}
  {A B : Type*} [Category* A] [Category* B]
  {r : Ready P e D n} {X : Subtype (n.Ok D) ⥤ A} {R : Sys P A}

variable [Abelian A] [Abelian B] {y : A ⥤ B} [y.Additive] [y.Faithful]
  [HasLimitsOfSize.{0,0} B]

theorem Junction.Standing.result {j : Junction r X R} {F : FaceLimit (X ⋙ y)}
    (s : j.Standing F) : j.Result F := by
  exact Junction.Impl.result s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
