module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup.Optimum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinClosure
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
# Optimization in ambient arithmetic

Except the strong extension comparison, treated separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open LMS MeasureTheory

variable {R : Arith} [Ambient R] {V : Type}
  [CompletionTheory.{0}] [RevalueAPI.{0}] [HaveSections.{0,0}]

/-- Well-defined RHS in realization:En:min, and the integrated meaning
of rk (used in OptimumAt.mean), at local references. -/
structure Sampled (v : R.Place) : Prop where
  rank {A} (z : v.system A) : Average v.law (rk z) (fun e => rk (v.sections.rep z e))
  q {A} (z w : v.system A) {r} (hr : r ∈ Set.Ioo 0 1) :
    Integrable (fun e => Cap.q (v.sections.rep z e) (v.sections.rep w e) r) v.law
  d {A} (z w : v.system A) :
    Integrable (fun e => dist (v.sections.rep z e) (v.sections.rep w e)) v.law

variable {p : V → R.Place} (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good]

def ballot : (minSetup s).Ballot where
  Q _
  | .gen => Cap.q
  | .loc i => fun z w t => ∫ e,
      Cap.q ((p i).sections.rep z e) ((p i).sections.rep w e) t ∂(p i).law
  d _
  | .gen => dist
  | .loc i => fun z w => ∫ e,
      dist ((p i).sections.rep z e) ((p i).sections.rep w e) ∂(p i).law

theorem optimal [EvalRank] (hp : Pairwise fun i j => (p i).Coprime (p j)) :
    (∀ i, Sampled (p i)) ∧ (minSetup s).Optimal (ballot s) := by
  let := jTheory.{0}
  have h := (MinBridge.strong s hp minBridge).sorted
  have : R.generic.Cone := h.cone
  refine ⟨fun i => ?_, h.optimal ?_⟩
  · let d := (p i).sections.toDisintegration
    exact ⟨fun z => d.avg_rk z,
      fun z w => Cap.integrable_q (d.rel_rep z) (d.rel_rep w),
      fun z w => Cap.integrable_dist (d.rel_rep z) (d.rel_rep w)⟩
  · intro A v z w
    cases v with
    | gen => exact Cap.vote (.refl R.generic) z w
    | loc i =>
      let d := (p i).sections.toDisintegration
      exact Cap.vote_avg (R := (s i).solar) (ρ := fun e => (s i).evalSolar e)
        (d.rel_rep z) (d.rel_rep w)
        (fun x => Filter.Eventually.of_forall fun e => (s i).rep_app e x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
