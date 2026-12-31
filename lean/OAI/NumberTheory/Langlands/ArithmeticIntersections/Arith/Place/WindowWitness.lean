module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescendsWindows.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedFormal
public import OAI.CategoryTheory.Langlands.WindowWitness

/-! Window descent in formal coordinates. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open WindowWitness
open scoped Ac

variable {R : Arith} [SlopeTensor R] {v : Place R} [v.Central] {d : ℝ}

lemma Eval.sbDist_redActual (e : v.Eval) {X} (x y : (v.redPP (-d) 0).pred X) :
    e.length.sbDist (v.redActual d X x) (v.redActual d X y) =
      (e.redLen (-d) 0).dist x y := by
  rw [Length.sbDist, ← map_sup, ← map_inf, e.sb_redActual, e.sb_redActual]
  rfl

theorem windowWitness (h : DescendsWindows R) (e : v.Eval) (hd : 0 < d)
    (X Y : R.B) (hy : Bundle.Neutral Y) (hr : 0 < R.rank (R.gen Y)) :
    Holds v.formalT d e.length X Y (R.rank (R.gen Y)) := by
  intro p
  obtain ⟨p, rfl⟩ := (v.redActual d _).surjective p
  obtain ⟨x, hx⟩ := h v (-d) 0 (neg_lt_zero.mpr hd) X Y hy hr p
  refine ⟨v.redActual d _ x, ?_⟩
  unfold WindowWitness.flip twin act cyl
  rw [← v.redActual_cyl, ← v.redActual_cyl, ← v.redActual_map, ← v.redActual_map,
    e.sbDist_redActual, e.sbDist_redActual]
  exact hx e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
