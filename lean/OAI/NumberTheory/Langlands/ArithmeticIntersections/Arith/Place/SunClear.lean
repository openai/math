module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.EN.Recession

/-! # Specialization and evaluation on clear points -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open MeasureTheory

variable [HaveSun] {R : Arith} [R.Full] (v : R.Place) {A : Row R.B}

theorem Place.dist_sun_clear
    (hs : (R.setup (fun _ : Unit => v)).Good)
    (hn : A.bdl.Neutral) {x y : R.generic A}
    (hx : R.rowCost x = 0) (hy : R.rowCost y = 0) :
    dist (v.canSun x) (v.canSun y) = dist x y := by
  have hg := hs.goodHeight hn
  exact hg.convex.dist_sun_clear hg.nonneg hx hy (v := ()) v.weight_pos

namespace Place
variable [EvalRank]

theorem good_canSun (x : R.generic A) : v.sections.Good (v.canSun x) :=
  v.canSpec.good_app x

theorem rep_canSun (e : v.Eval) (x : R.generic A) :
    v.sections.rep (v.canSun x) e = e.canSun x :=
  v.canSpec.rep_app e x

variable {v}

theorem Eval.dist_canSun_eq (e : v.Eval) {x y : R.generic A}
    (h : dist (v.canSun x) (v.canSun y) = dist x y) :
    dist (e.canSun x) (e.canSun y) = dist x y := by
  let f i := dist (v.sections.rep (v.canSun x) i) (v.sections.rep (v.canSun y) i) ^ 2
  have fc : Continuous f :=
    (v.sections.continuous_dist (good_canSun v x) (good_canSun v y)).pow 2
  have fi : Integrable f v.law :=
    (v.sections.rel_rep _).integrable_dist_sq (v.sections.rel_rep _)
  have he : ∫ i, f i ∂v.law = dist x y ^ 2 := by
    rw [← h]; exact (v.sections.rel_rep _).integral_dist_sq (v.sections.rel_rep _)
  have hl (i) : f i ≤ dist x y ^ 2 := by
    dsimp [f]; rw [rep_canSun, rep_canSun]
    exact pow_le_pow_left₀ dist_nonneg (i.canSun.dist_le ..) _
  have he' : (fun i => dist x y ^ 2 - f i) =ᵐ[v.law] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun i => sub_nonneg.mpr (hl i))
      ((integrable_const _).sub fi)).mp
    rw [integral_sub (integrable_const _) fi, he]; simp
  have hz := congrFun (Measure.eq_of_ae_eq he' (continuous_const.sub fc) continuous_const) e
  rw [← rep_canSun, ← rep_canSun]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp hz).symm

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
