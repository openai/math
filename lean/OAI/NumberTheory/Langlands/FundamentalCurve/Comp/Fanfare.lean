module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Framing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Noble
public import OAI.NumberTheory.Langlands.Base.VoteAPI.Vote
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.Gala
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RayScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible
import OAI.NumberTheory.Langlands.Base.Good

/-! Implanting the ray on actual sectors in the emitter orientation. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Reversal _root_.MeasureTheory

variable [Arith.TangentAPI] [HaveCanSpec]

omit [Arith.TangentAPI] in
private theorem sector {R : Arith} [Full R] [GroupingKit R] {u v : R.Place}
    (s : v.SectorOf u) (A : R.Bundle) {U V : A.Cut} {a b}
    (h : ∀ e : u.Eval, e.Picks v →
      e.gap (u.canSpec.sp a b A U) (u.canSpec.sp a b A V) = 0) :
    v.canSpec.sp a b A U ≤ v.canSpec.sp a b A V := by
  apply (v.isLocal_reduce ..).of_gap
  intro d
  have z := h _ (s.eval.picks_expand d)
  rw [Arith.Place.Eval.gap_eq _ (u.isLocal_reduce ..)] at z
  rw [← s.canSpec, ← s.canSpec (X := V),d.gap_eq (v.isLocal_reduce ..),← Mor.push_sup,
    s.len_expand_partOut,s.len_expand_partOut]
  exact z

variable [EvalSimplex]

private theorem sectorBack {R T : Arith} [Full R] [Full T] [GroupingKit R] {u v : R.Place}
    {p : T.Place} {g : R.Reversal T} (g' : g.Reflects u p)
    (s : v.SectorOf u) (A : R.Bundle) {U V : A.Cut} {a b}
    (h : ∀ e : u.Eval, e.Picks v →
      (g'.eval e).gap (p.canSpec.sp (-(b-a)) 0 (g.bundle A) (g.cut V))
        (p.canSpec.sp (-(b-a)) 0 (g.bundle A) (g.cut U)) = 0) :
    v.canSpec.sp a b A U ≤ v.canSpec.sp a b A V := by
  apply sector s
  intro e j
  have sp (X : A.Cut) := g'.windowCut_sp_visible u.canSpec p.canSpec (add_neg_cancel a)
    (add_neg_cancel b) (IsDense.dense A X)
  rw [← (g'.matches_eval e).gap_windowCut (add_neg_cancel a) (add_neg_cancel b) A,
    sp,sp, Arith.Place.Eval.winGap_duration]
  have z := h e j
  rwa [Arith.Place.Eval.winGap_duration,
    show width (-(b-a)) 0 = width (-b) (-a) from by simp [width,sub_eq_add_neg,add_comm]] at z

variable {E B : Base} [E.Valid] [B.Valid] [Base.VoteAPI] [HaveGroupingKit]

omit [TangentAPI] [HaveCanSpec] [B.Valid] in
theorem exists_placement {G : Type} [TopologicalSpace G] [DiscreteTopology G]
    [Fintype G] [Nonempty G] {r} {sea : B.P.Eval r → G} (c : Continuous sea)
    (m : ∀ i, (B.P.law r).real {e | sea e = i} = 1 / Nat.card G)
    {g : E.R.Reversal B.R} (d : E.Dual B g) :
    ∃ v, Placement d sea v := by
  have f := d.prime r
  have h (i) : (E.prime r).law.real {e | sea (f.eval e) = i} = 1 / Nat.card G := by
    refine Eq.trans ?_ (m i)
    exact congrArg _ (f.measurePreserving_eval.measure_preimage
      ((isClosed_eq c continuous_const (g := fun _ => i)).measurableSet.nullMeasurableSet))
  have pos : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨v,s,b⟩ := Base.VoteAPI.sectors (c.comp f.continuous_eval)
    (fun i => (h i).symm ▸ (by positivity : 0 < (1:ℝ) / Nat.card G))
  refine ⟨_,s,b,?_⟩
  intro i
  have p := (s.sector i).eval.prob
  simp only [b,Function.comp_apply,h,Base.weight_prime,div_one] at p
  exact p.symm

omit [Base.VoteAPI] in
theorem Placement.sync {G : Type} [Fintype G] {r} {sea : B.P.Eval r → G}
    {g : E.R.Reversal B.R} {d : E.Dual B g}
    {v} (p : Placement d sea v)
    (δ : G → ℝ) (l : Function.Injective δ) (k : ∑ i, δ i = 0) :
    SectorRay.Good (B := E) ⟨r,v,δ⟩ ∧ Sync ⟨r,v,δ⟩ sea g := by
  refine ⟨SectorRay.good_mk _ p.groups p.weight l k,rfl,?_⟩
  intro A U V i _ _ _ h
  exact sectorBack (d.prime r) (p.groups.sector i) A fun e j => h _ ((p.picks i e).mp j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
