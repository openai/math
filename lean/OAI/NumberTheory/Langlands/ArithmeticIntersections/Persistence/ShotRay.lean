module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Install
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI

/-! # Temperature energy formula on the installed flag, and determination by specialization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open EN Arith Meters
open scoped NNReal

section
variable {K : LabelKit} {G : Geo K} {A : Lab K}
    {C : Ac} [Tensor C] [Rows C] {S : LMS C} {T : LMS C} [S.Cone]
    {F : SGFun K.groupoid (Row.core C)}
    {w k r : ℝ} {x : ℝ≥0 → State G A}

/-- If `x` is specialization of a ray of known speed. -/
lemma printed_energy (q : LMS.Solar S T) (P : Print G T F 1) (y : S (F.row A))
    (speed : dist y 0 ^ 2 = w * k) (rate : G.rate A = w * r)
    (through : ∀ t, q (dilate t.val y) = P (x t))
    (len : ∀ t, lon (x t) = w * (t * k)) (s s' : ℝ) (t t' : ℝ≥0) :
    dist (warm (x t) s) (warm (x t') s') ^ 2 =
      w * ((r - k) * (s - s') ^ 2 + k * (s + t - s' - t') ^ 2) := by
  have e : dist (x t) (x t') = |(t : ℝ) - t'| * dist y 0 := by
    rw [show dist (x t) (x t') = dist (P (x t)) (P (x t')) by simp [P.dist_eq],
      ← through, ← through]
    apply le_antisymm ((q.dist_le ..).trans_eq (dist_dilate_dilate y t.2 t'.2))
    refine le_of_eq_of_le ?_ (abs_dist_sub_le _ _ 0)
    rw [q.dist_zero, q.dist_zero, dist_dilate_zero y t.2, dist_dilate_zero y t'.2,
        ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  rw [dist_warm_warm, dist_warm_sq, rate, len, len, e, mul_pow, sq_abs, speed]
  ring

end

namespace Portable.Correct
variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}
    {P : Portable B T} (h : P.Correct) (w : PosReal)
include h

lemma energy (p) (r : Reading) (s s' : ℝ) (t t' : ℝ≥0) :
    dist (warm (P.here w p r t) s) (warm (P.here w p r t') s') ^ 2 =
      w * ((Real.log (Nat.card r.lab) - r.width) * (s - s') ^ 2 +
        r.width * (s + t - s' - t') ^ 2) :=
  printed_energy (B.prime p).canSun (P.states w p).rep (P.installation w r)
    (h.shot_sq w r) (h.loc_rate w p _) (fun _ => (h.rep_shot w p r _).symm)
    (fun _ => ((h.act_good w p).shot r _).2.1) s s' t t'

variable [EvalRank]

lemma energy_at {p} (ω : (B.prime p).Eval) (r : Reading) (s s' : ℝ) (t t' : ℝ≥0) :
    dist (warm (P.hereAt w ω r t) s) (warm (P.hereAt w ω r t') s') ^ 2 =
      w * ((Real.log (Nat.card r.lab) - r.width) * (s - s') ^ 2 +
        r.width * (s + t - s' - t') ^ 2) :=
  printed_energy ω.canSun ((P.states w p).image ω) (P.installation w r)
    (h.shot_sq w r) (h.fiber_rate w ω _) (h.specialize_shot w ω r)
    (fun _ => ((h.atEval_good w ω).shot r _).2.1) s s' t t'

open _root_.Filter _root_.Topology

lemma determined [LMS.JTheory.{0}] (p) (r : Reading)
    (x : B.R.generic (P.row w r.lab))
    (hx : ∀ (t : ℝ≥0), 0 < t → ∀ (ω : (B.prime p).Eval),
      ω.canSun (dilate t x) = (P.states w p).image ω (P.hereAt w ω r t)) :
    x = P.installation w r := by
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique ((B.prime p).canSpec.tendsto_ratio x _)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dist_eq_zero.mpr _, zero_div]
  refine ((B.prime p).sections.eq_iff_rep ..).mpr (Eventually.of_forall fun ω => ?_)
  exact (Specialization.rep_app ..).trans
    (((hx ⟨t,ht.le⟩ ht ω).trans (h.specialize_shot w ω r _).symm).trans
      (Specialization.rep_app ..).symm)

end Portable.Correct
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
