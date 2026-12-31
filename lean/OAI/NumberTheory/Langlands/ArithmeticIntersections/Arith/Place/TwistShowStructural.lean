module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-! Structural arrows rendered through a place. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} [SlopeTensor R]
variable (v : R.Place) [v.Central] (A B C : R.Bundle)

theorem showing_tAssoc :
    v.showing (Bundle.tensor (Bundle.tensor A B) C) (Bundle.tensor A (Bundle.tensor B C))
      (tAssoc A.gen B.gen C.gen).hom =
      (tAssoc (v.atL A.inB) (v.atL B.inB) (v.atL C.inB)).hom := by
  rw [← Bundle.map_tAssoc_hom, v.showing_map]
  rfl

theorem showing_tBraid :
    v.showing (Bundle.tensor A B) (Bundle.tensor B A)
      (tBraid A.gen B.gen).hom =
      (tBraid (v.atL A.inB) (v.atL B.inB)).hom := by
  rw [← Bundle.map_tBraid_hom, v.showing_map]
  rfl

theorem showing_tLUnit :
    v.showing (Bundle.tensor R.unit A) A
      (tLUnit A.gen).hom =
      (tLUnit (v.atL A.inB)).hom := by
  rw [← Bundle.map_tLUnit_hom, v.showing_map]
  rfl

theorem showing_tRUnit :
    v.showing (Bundle.tensor A R.unit) A
      (tRUnit A.gen).hom =
      (tRUnit (v.atL A.inB)).hom := by
  rw [← Bundle.map_tRUnit_hom, v.showing_map]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
