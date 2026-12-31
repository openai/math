module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-! # Flag formulas from a Gaussian lift -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith ProbabilityTheory

variable {K : LabelKit} {R : Arith} [HaveSys] {N : Sky K R}
    {A : Lab K}

section

variable [LengthComplete R.G] (G : GLift N) (t : PosReal)

@[simp]
theorem flag_zero (A) : G.flag t (0 : State N.gen A) = 0 := by simp [flag]

theorem dist_flag_sq (x y : State N.gen A) :
    dist (G.flag t x) (G.flag t y) ^ 2 = t.val * dist x y ^ 2 := by
  rw [flag, flag, Row.dist_toScore_sq, (G.gen t).dist_sq, G.dim, one_mul]

theorem pairing_flag (x y : State N.gen A) :
    pairing (G.flag t x) (G.flag t y) = t.val * pairing x y := by
  rw [flag, flag, Row.pairing_toScore, (G.gen t).pairing_map, G.dim, one_mul]

theorem flag_interp (x y : State N.gen A) (s) :
    G.flag t (interp x y s) = interp (G.flag t x) (G.flag t y) s := by
  rw [flag, flag, flag, (G.gen t).map_interp, Row.toScore_interp]

theorem flag_dilate [IsCone N.gen] (s) (x : State N.gen A) :
    G.flag t (dilate s x) = dilate s (G.flag t x) := by
  rw [flag, flag, (G.gen t).map_dilate, Row.toScore_dilate]

end

variable [Coherent R] (G : GLift N) [G.Sound] (t : PosReal)

theorem height_flag (x : State N.gen A) :
    (G.row t A).bdl.degree.cost (G.flag t x) = ↑t.val * N.height x :=
  (R.rowCost_of_dim_one (G.dim ..) (G.gen t x)).symm.trans (G.height t x)

theorem law_flag (x : State N.gen A) :
    (G.flag t x).law = gaussianReal 0 (t.val * dist x 0 ^ 2).toNNReal := by
  rw [((G.flag t x).realizes_fst (G.flag t x)).law, Score.law_pairGrid]
  exact (G.pairLaw t x x).map_fst

theorem mean_flag (x : State N.gen A) : (G.flag t x).mean = 0 := by
  rw [Score.mean, law_flag]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
