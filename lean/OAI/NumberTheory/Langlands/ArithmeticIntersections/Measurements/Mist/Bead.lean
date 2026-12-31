module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! Changing variance of exact tests. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith MeasureTheory ProbabilityTheory
open scoped NNReal Ac

variable {R : Arith} [Coherent R]
variable {H X Y Z : R.Bundle}
variable {a b c r : ℝ≥0}

theorem Pure.vapor {x : BFlag X} (h : Pure x a) : Vapor x a 0 where
  lit := h.lit
  law := by rw [h.law, levyProkhorovDist_self]
  bound := by
    rw [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq, gaussian_pair x zero_le_one a.coe_nonneg
      (by simp [h.law]), add_zero, one_mul]

theorem Pure.scale {x : BFlag X} (h : Pure x a) (pos : 0 < r) :
    Pure (x.scale r) (r^2 * a) where
  lit t := by
    rw [Score2.toScore_scale, Score.ge_scale _ (NNReal.coe_pos.mpr pos)]
    exact h.lit _
  law := by
    rw [Score2.toScore_scale, (x.realizes.scale r.coe_nonneg).law, Score.law_grid,
      h.law, gaussianReal_map_const_mul, mul_zero]
    rfl

variable {x : BFlag (H.tensor X)} {y : BFlag (H.tensor Y)} {z : BFlag (H.tensor Z)}
  {e : IsoA (X.tensor Y).gen Z.gen}

theorem Bead.drop (h : Bead x y z a b c e) : Drop x y z a b c e.hom 0 where
  px := h.px.vapor
  py := h.py.vapor
  pz := h.pz.vapor
  pair := by rw [h.pair, levyProkhorovDist_self]
  add := ⟨e,rfl,by rw [h.add, dist_self, mul_zero]⟩

theorem Bead.scale (h : Bead x y z a b c e) (pos : 0 < r) :
    Bead (x.scale r) (y.scale r) (z.scale r) (r^2 * a) (r^2 * b) (r^2 * c) e := by
  have u : lhs (x.scale r) Y = (lhs x Y).scale r :=
    Score2.toScore_injective ((R.wireSys.rkCyl12 _).mapScore_scale _ _)
  have v : rhs X (y.scale r) = (rhs X y).scale r :=
    Score2.toScore_injective ((R.wireSys.rkCyl13 _).mapScore_scale _ _)
  refine ⟨h.px.scale pos, h.py.scale pos, h.pz.scale pos, ?_, ?_⟩
  · rw [u,v, Score2.toScore_scale, Score2.toScore_scale,
      ((Score.realizes_fst _ _).scale r.coe_nonneg).pairLaw
        ((Score.realizes_snd _ _).scale r.coe_nonneg),
      Score.law_pairGrid, h.pair]
    change Measure.map (Prod.map (fun x => (r:ℝ) * x) (fun x => (r:ℝ) * x)) _ = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero]
    rfl
  · have add : (lhs x Y + rhs X y).scale r = (lhs x Y).scale r + (rhs X y).scale r :=
      Score2.toScore_injective (Score.add_scale ..)
    rw [u, v, ← add, ← h.add]
    exact R.wireSys.slide_scale ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
