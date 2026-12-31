module

public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.RegularFix
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScaleClosure
import OAI.NumberTheory.Langlands.WireSys.Sub.OptimizedClosure
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActNearest
import OAI.NumberTheory.Langlands.WireSys.Sub.AttainedFamily
import OAI.NumberTheory.Langlands.WireSys.ActClosure
import OAI.NumberTheory.Langlands.WireSys.ActUnion
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.QuotientCheck
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-!
# Completion of the tower of cuts

Directed union by transition compatibility. Metric closure preserves
degree scaling here using optimization to recover degrees. Invariants
of the completed system come from quotient stages, by nearest
approximation there.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections WireSys SubRightAct TimeGroup

namespace Tower

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

private abbrev π (q : LieQuotient T.K) := (map q.proj).toMonoidHom

omit [B.Valid] [T.Valid] in
private theorem surj (q : LieQuotient T.K) : Function.Surjective (π T q) :=
  (TimePreserving.map _).surjective q.proj_surjective

private abbrev atQ (q : LieQuotient T.K) : B.R.wires.SubRightAct T.Z :=
  (T.motion q).D.comp (π T q)

variable [TransitionAPI]

private theorem quotient_atQ {q r : LieQuotient T.K} (h : q ≤ r) :
    (atQ T r).QuotientAction (T.motion q).D (π T q) := by
  have e : (map (LieQuotient.projOfLE h)).toMonoidHom.comp (π T r) = π T q :=
    DFunLike.ext _ _ fun z => Prod.ext rfl (LieQuotient.projOfLE_proj h _)
  rw [← e]
  exact (quotientAction_comp _ _ (surj T r)).trans
    ((Valid.transition h).quotient (Valid.level _) (Valid.level _))

private theorem mono_atQ : Monotone (atQ T) :=
  fun _ _ h => (quotient_atQ T h).comp_le

private theorem directed_atQ : Directed (· ≤ ·) (atQ T) :=
  (mono_atQ T).directed_le

private abbrev unionQ := union (directed_atQ T)

private theorem mem_closure {X} (p : B.R.wires.pred X) :
    (unionQ T).sub.metricClosure.mem p ↔
      p ∈ closure { p | ∃ q, (T.motion q).D.sub.mem p } := by
  change p ∈ closure { p | (unionQ T).sub.mem p } ↔ _
  simp only [unionQ, mem_union]
  rfl

private theorem built : T.CompletedBy T.D :=
  T.completedBy_of_exists ⟨(unionQ T).metricClosure, {
    extends_level q := (le_union (directed_atQ T) q).trans (unionQ T).le_metricClosure
    mem_iff := mem_closure T
  }⟩

private theorem ext_level (q : LieQuotient T.K) : atQ T q ≤ T.D :=
  (built T).extends_level q

private theorem extends_union : unionQ T ≤ T.D :=
  union_le _ (ext_level T)

private theorem closure_eq : T.D.sub = (unionQ T).sub.metricClosure := by
  ext X p
  rw [(built T).mem_iff, mem_closure T]

private theorem union_optimized [LevelRegularAPI] : (unionQ T).sub.Optimized :=
  Sub.optimized_iSup (sub_directed (directed_atQ T))
    (fun q => (Valid.level q).regular.optimized)

private theorem full_regular [LevelRegularAPI] : T.D.sub.Regular := by
  rw [closure_eq]
  exact Sub.regular_closure (union_optimized T)

variable [LevelCoverAPI]

private theorem quotient_full (q : LieQuotient T.K) :
    T.D.QuotientAction (T.motion q).D (π T q) := by
  have (r : LieQuotient T.K) : (atQ T r).sub.sys.Complete :=
    (Valid.level r).cover.complete
  refine ⟨surj T q, ext_level T q,
    le_antisymm ?_ (le_fix_kernel (ext_level T q))⟩
  intro X p hp
  apply ((atQ T q).sub.metricClosed_of_complete X).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨x, ⟨r,hx⟩, d⟩ := Metric.mem_closure_iff.mp
    (((built T).mem_iff p).mp (T.D.fix_le _ hp)) ε he
  obtain ⟨s,hq,hr⟩ := exists_ge_ge q r
  obtain ⟨y, hy, h⟩ := nearest_fix (ext_level T s) hp
  rw [(quotient_atQ T hq).fix_ker] at hy
  exact ⟨y, hy, lt_of_le_of_lt (h x ((mono_atQ T hr).1 hx)) d⟩

private theorem union_scales : (unionQ T).ScalesDegree := by
  intro z X p hp
  obtain ⟨q,hq⟩ := (mem_union (directed_atQ T)).mp hp
  rw [← (le_union (directed_atQ T) q).2 z hq]
  exact (Valid.level q).cover.scales (π T q z) hq

private theorem union_continuous : (unionQ T).IsContinuous :=
  isContinuous_union _ (fun q => (Valid.level q).cover.continuous.comp _
    (map_continuous (map q.proj)))

private theorem full_complete [LevelRegularAPI] [LevelAttainmentAPI] : T.Complete where
  completedBy := built T
  quotient := quotient_full T
  complete := (full_regular T).complete
  continuous := (union_continuous T).of_dense (extends_union T) (closure_eq T).le
  attained := by
    let := (full_regular T).complete
    exact Sub.attained_of_closure_family (fun q => (T.motion q).D.sub) _
      (fun q => (Valid.level q).attained) (fun q => (ext_level T q).1)
      (fun _ _ => ((built T).mem_iff _).mp)
  scales := (union_scales T).of_dense (union_optimized T) (extends_union T) (closure_eq T).le
  dense := (full_regular T).dense

end Tower

public theorem towerCompletion_of_levels [TransitionAPI] [LevelRegularAPI]
    [LevelCoverAPI] [LevelAttainmentAPI] : TowerCompletionAPI where
  complete T := Tower.full_complete T

public theorem towerRegular_of_levels [TransitionAPI] [LevelRegularAPI] :
    TowerRegularAPI where
  toLevelRegularFixAPI := LevelRegularFixAPI.proved
  regular_full T := Tower.full_regular T

end OAI.NumberTheory.Langlands.FundamentalCurve
