module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
public import OAI.NumberTheory.Langlands.WireSys.Quoted.Align

/-!
# Horizontal synchronization

The input from P1 optimization for arithmetic continuation.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
open Real (exp)
open WireSys TimeGroup

variable {R : Arith} [R.Coherent]

private theorem win_eq (A : R.Bundle) (t : ℝ) (x : A.Cut) (r : ℝ) :
    A.degree.win t x r =
      (A.degree + (Degree.winTilt t x).charges).topOpt ⊥ ⊤ ((1-r) * exp t) := by
  let J := Degree.winTilt t x
  calc
    _ = (A.degree + J.degree).topOpt ⊥ ⊤ (-(r * exp t)) := by
      rw [Degree.win, Degree.topOpt_univ, neg_neg]
    _ = _ := by
      unfold Degree.topOpt
      rw [opts_tilt, show J.weightSum = exp t by simp [J,Degree.winTilt]; rfl, sub_mul, one_mul,
        sub_eq_add_neg, add_comm (exp t)]


variable {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : Sample P G} (hs : s.OptimizerLaws)
include hs

private theorem core_win {A : R.Bundle} (ha : A.Neutral) {x : A.Cut}
    (hx : s.Core A x) (z : TimeGroup G) (t r : ℝ) :
    s.Core A (A.degree.win t x r) ∧
    s.act A z (A.degree.win t x r) = A.degree.win (t + z.1.toAdd) (s.act A z x) r := by
  have hu : (Degree.winTilt t x).Uses (s.Core A) := by
    rw [Degree.winTilt, CutTilt.uses_cons]
    exact ⟨hx, CutTilt.uses_nil _⟩
  have he : s.actTilt A z (Degree.winTilt t x) =
      Degree.winTilt (t + z.1.toAdd) (s.act A z x) := by
    unfold actTilt Degree.winTilt
    erw [CutTilt.refMap_cons, CutTilt.refMap_nil, CutTilt.rescale_cons, CutTilt.rescale_nil]
    apply congrArg (fun c => [(c,s.act A z x)])
    ext
    change exp z.1.toAdd * exp t = exp _
    rw [Real.exp_add,mul_comm]
  rw [win_eq, win_eq]
  refine ⟨hs.core_topOpt (hs.full ha hu) _, ?_⟩
  rw [← hs.topOpt_act (hs.full ha hu), he, hs.toAction.act_bot ha, hs.toAction.act_top ha,
    scale, Real.exp_add, ← mul_assoc (1-r), mul_comm (exp _) ((1-r)*_)]


public theorem sync [R.NeutralTensor] [R.IsDense] (pr : R.Pricing) (z : TimeGroup G)
    {X : R.N} (x : s.D.sub.sys.pred X) :
    pr.quoted.Sync s.D.sub.incl (s.D.sub.incl.comp (s.D.action.act z)) z.1.toAdd x := by
  intro t r _
  let i := s.D.sub.incl
  let j := i.comp (s.D.action.act z)
  have hj (x : s.D.sub.sys.pred X) : j x = s.act _ z (i x) :=
    (s.D.eval_of_mem z (s.D.sub.incl_mem x)).symm.trans (hs.toAction.D_eval z (i x))
  obtain ⟨hw,he⟩ := hs.core_win (R.neutral_ofN X)
    ((hs.toAction.D_mem (i x)).mp (s.D.sub.incl_mem x)) z t r
  let y : s.D.sub.sys.pred X := ⟨R.win t (i x) r,(hs.toAction.D_mem _).mpr hw⟩
  refine ⟨y, rfl, ?_⟩
  change j y = R.win _ (j x) _
  rw [hj,hj]
  exact he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
