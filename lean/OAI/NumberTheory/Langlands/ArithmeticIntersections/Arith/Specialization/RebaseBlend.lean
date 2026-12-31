module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.LMSProduct
public import OAI.NumberTheory.Langlands.Prism.PrismRebase
import OAI.NumberTheory.Langlands.Prism.PrismRebaseProof
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Cross
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Rebased evaluation prism on pure tensors

Pass product compatibility to rebasings by writing as a limit of interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open _root_.Filter _root_.Topology

variable {R : Arith} {v : R.Place} [LMS.RevalueAPI.{0}] [LengthComplete R.G] [EvalRank]
    [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
    {s : Specialization v} [s.Good] {e : v.Eval} {A B : Row R.B} {x : e.Total A}
    {Qx : Prism A.bdl.Cut x}

lemma tendsto_rebase_eval (hx : (s.prismEval e A).Rebases Qx) (g : R.generic A) :
    Tendsto (fun t => interp x.val (s.evalSolar e (dilate t g)) (1 / t)) atTop
      (𝓝 (Qx.send (A.toScore g).toScore).val) := by
  refine (Weight.uniformContinuous_val.continuous.continuousAt.tendsto.comp
    (hx.tendsto_interp (A.toScore g).l2)).congr fun t => ?_
  rw [Function.comp_apply,Weight.val_interp,evalSolar_apply,evalApp,Row.toScore_dilate,
    Score2.dilate_eq]
  rfl

variable {y : e.Total B} {Qy : Prism B.bdl.Cut y}
    {Q : Prism (A * B).bdl.Cut ((e.system.product A B).mul x y)}

lemma blend_rebase_eval (hx : (s.prismEval e A).Rebases Qx) (hy : (s.prismEval e B).Rebases Qy)
    (h : (s.prismEval e (A*B)).Rebases Q)
    (F : Score2 A.bdl.Cut) (G : Score2 B.bdl.Cut) :
    Q.send (F.tensor G).toScore =
      (e.system.product A B).mul (Qx.send F.toScore) (Qy.send G.toScore) := by
  obtain ⟨a,rfl⟩ := A.toScore.surjective F
  obtain ⟨b,rfl⟩ := B.toScore.surjective G
  rw [← Row.toScore_mul]
  refine Weight.ext (tendsto_nhds_unique (tendsto_rebase_eval h _) ?_)
  refine ((e.system.continuous_mul A B).continuousAt.tendsto.comp
      ((tendsto_rebase_eval hx a).prodMk_nhds (tendsto_rebase_eval hy b))).congr (fun t => ?_)
  rw [← R.generic.mul_dilate,(s.evalSolar e).map_mul]
  exact e.system.mul_interp ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
