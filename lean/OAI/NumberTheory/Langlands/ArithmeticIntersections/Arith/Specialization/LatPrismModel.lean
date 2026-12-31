module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC

/-!
# The aggregate prism computes through raw windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} (v : R.Place)

/-- Raw cut to prism window. -/
def latGrow (w : PosReal) (A : R.Bundle) :
    BoundedLatticeHom (Sb (v.reduce 0 w A.obj)) (BTWin (0 : v.Lat A) w) where
  toFun x :=
    ⟨⟨v.grow 0 w A x, by
      simpa only [min_eq_left w.property.le, Place.Lat.scalarLat_eq, shift_zero]
        using v.grow_lower 0 w A x, v.grow_upper 0 w A x⟩⟩
  map_sup' x y := BTWin.ext (v.grow_sup 0 w A x y)
  map_inf' x y := BTWin.ext (v.grow_inf 0 w A x y)
  map_top' := BTWin.ext (v.grow_top 0 w A)
  map_bot' := BTWin.ext (show v.grow 0 w A ⊥ = 0 by
    rw [v.grow_bot, min_eq_left w.property.le, Place.Lat.scalarLat_eq, shift_zero])

lemma latGrow_len (w : PosReal) (A : R.Bundle) (x : Sb (v.reduce 0 w A.obj)) :
    w * rk (latGrow v w A x) = v.len x.obj := by
  rw [BTWin.len_eq, Place.Lat.rank_zero, sub_zero]
  change rk (v.grow 0 w A x) = _
  rw [Place.rank_grow, min_eq_left w.property.le, mul_zero, zero_add]

variable {v} [R.Coherent] (s : Specialization v) [s.Good]

lemma prism_model (A : R.Bundle) : s.PrismModel v.len A (s.prism A) :=
  fun w => ⟨fun _ _ h => mul_lt_mul_of_pos_left (rk_strictMono h) w.property,
    latGrow v w A, latGrow_len v w A, fun x => BTWin.ext (s.rect_prism A w x)⟩

lemma prismatic_len [R.Complete] : s.Prismatic v.len :=
  fun A => ⟨_,_,_,_,inferInstance,_,_,s.prism_model A⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
