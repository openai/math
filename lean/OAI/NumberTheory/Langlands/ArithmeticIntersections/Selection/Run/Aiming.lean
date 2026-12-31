module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Coverage
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.IsGeoLine.ParallelTest
import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Correct tapes are aligned -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
open Arith Meters _root_.Filter _root_.Topology

variable {K : LabelKit} {T : Script K} {B : Base} [HaveSun] [Full B.R]
    {F : Regs K.groupoid B.R} {P : Run B T F}
    {E : Set Nat.Primes} {p : Nat.Primes} {r : Lab K → ℝ} {k : PosReal}

theorem sample_test (h : P.Correct E r k) (hp : p ∈ E) (i : T.samples.Name p) (t) :
    dist (P.sample i) ((B.prime p).canSun (P.line _ t)) ^ 2 =
      k.val * (T.samples.sq i - 2 * t * T.samples.lon i + t^2 * r (T.samples.lab i)) :=
  ((B.prime p).sections.avg_dist_sq ..).eq (.const _) (.of_forall fun e =>
    h hp e (.sample i t) trivial)

theorem shot_test [LMS.JTheory.{0}] (h : P.Correct E r k) (hf : P.Fired E r k)
    (hp : p ∈ E) (i : T.shots.Name) (t) :
    dist (P.shot i) (P.line _ t) ^ 2 =
      k.val * (T.shots.mass i - 2 * t * T.shots.mass i + t^2 * r (T.shots.lab i)) := by
  let A := T.shots.lab i
  let v := B.prime p
  apply tendsto_nhds_unique ((v.canSpec.tendsto_ratio (P.shot i) (P.line A t)).pow 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  have dl : P.line A (u*t) = dilate u (P.line A t) := by
    refine IsRadialPoint.eq ?_ hu.le
    rw [IsRadialPoint, ← hf.lines.rail.zero A]
    have hl := hf.lines.rail.line A
    rw [hl (u*t) 0,hl t 0,hl (u*t) t,sub_zero,sub_zero,
      show u*t-t = (u-1)*t by ring,abs_mul,abs_mul,abs_of_pos hu]
    exact ⟨by ring, by ring⟩
  have ht :
      dist (v.canSun (dilate u (P.shot i))) (v.canSun (P.line A (u*t))) ^ 2 =
      k.val * (u^2 * T.shots.mass i - 2 * (u*t) * (u * T.shots.mass i) +
        (u*t)^2 * r (T.shots.lab i)) :=
    (v.sections.avg_dist_sq ..).eq (.const _) (.of_forall fun e =>
      h hp e (.shot i ⟨u,hu.le⟩ (u*t)) trivial)
  rw [div_pow,eq_div_iff (by positivity),← dl]
  refine Eq.trans ?_ ht.symm
  ring

theorem aligned [LMS.JTheory.{0}] [Stock B.R] (hn : E.Nonempty) (hf : P.Fired E r k)
    (h : P.Correct E r k) : P.Aligned E where
  shot i := by
    obtain ⟨p,hp⟩ := hn
    rw [(hf.lines.rail.line _).parallel_test]
    intro t
    rw [shot_test h hf hp,shot_test h hf hp,shot_test h hf hp,
      hf.lines.rail.zero,hf.lines.speed]
    ring
  sample {p} hp i := by
    let A := T.samples.lab i
    let v := B.prime p
    have d s t : dist (v.canSun (P.line A s)) (v.canSun (P.line A t)) =
        dist (P.line A s) (P.line A t) :=
      v.dist_sun_clear (Stock.theory _ (fun _ _ e => (e rfl).elim)).toGood (F.neutral _)
        (hf.lines.clear ..) (hf.lines.clear ..)
    have l : IsGeoLine (fun t => v.canSun (P.line A t)) := by
      intro s t
      rw [d,d]
      exact hf.lines.rail.line A s t
    refine (l.parallel_test _).mpr (fun t => ?_)
    rw [sample_test h hp,sample_test h hp,sample_test h hp,d,
      hf.lines.rail.zero,hf.lines.speed]
    ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
