import OAI.Geometry.Skein.BallContraction

/-!
Substitution identifies a drawing with the result of contracting an enclosing ball.
-/

/-! ## Folding and cutting (list notation) -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open DiskLabels DiskLabels.Puncture DiskLabels.Restriction
open BallContraction BallContraction.Decomposition

noncomputable section

variable {K L : FramedLink} {H : BallOperations}
namespace ParallelProduct

def graft_contract {s : DiskReading.Filling H K} {B : AmbientBall} {l r}
    (i : Within B L l r s) (h : s.holes = l++r) :
    (Decomposition.insertParent i i.restrictedDiagram.label).Substitution s where
  L := L
  u := i.restrictedDiagram.toIndexed
  t := B
  l := []
  r := r
  first := rfl
  second := h.symm ▸ List.rel_append i.children_match (List.forall₂_same.mpr fun x _ =>
    Slot.Same.refl x)
  unchange := fun _ k => (Decomposition.outerSheet_exterior i _ k).self_of_nhds
  within := fun _ k => (i.frame_eq_near _ (B.inside_sub k)).self_of_nhds

lemma evaluation_contract (σ : DiskReading.EvaluationLaws H) {s : DiskReading.Filling H K}
    {B : AmbientBall} {l r}
    (i : Within B L l r s) (h : s.holes = l++r) :
    (Decomposition.insertParent i i.restrictedDiagram.label).evaluation = s.evaluation :=
  σ.substitute (graft_contract i h)

-- Big concentric cut.
def ContainsInputs (B : AmbientBall) (s : DiskReading.Filling H K) :=
  Within B K s.holes [] s

def RadialOutside (s : DiskReading.Filling H K) (t : ℝ) :=
  t < 0 ∧ ContainsInputs (roundPort t) s ∧
    ∀ x ∉ (roundPort t).inside, s.sheet.frame =ᶠ[𝓝 x] K.cone.frame

lemma exists_radial_bound (s : DiskReading.Filling H K) : ∃ t, RadialOutside s t := by
  let y := holeBodies s.holes ∪ (_root_.interior {x | s.sheet.frame x = K.cone.frame x})ᶜ
  have d : y ⊆ disk 4 := union_subset (Substitution.bodies_subset_disk s) fun x p =>
    of_not_not fun h => p (mem_interior_iff_mem_nhds.mpr (s.valid.outerCollar x h))
  have v : IsCompact y := (isCompact_closedBall ..).of_isClosed_subset
    ((Puncture.isClosed_holeBodies _).union isOpen_interior.isClosed_compl)
    (d.trans Metric.ball_subset_closedBall)
  obtain ⟨t, j, k⟩ : ∃ t < 0, y ⊆ (roundPort t).inside := by
    rcases y.eq_empty_or_nonempty with z|z
    · exact ⟨-1, by norm_num, z.symm ▸ empty_subset _⟩
    obtain ⟨x, m, w⟩ := v.exists_isMaxOn z continuous_norm.continuousOn
    obtain ⟨a, b, i⟩ := exists_between (mem_ball_zero_iff.mp (d m))
    have n := (norm_nonneg x).trans_lt b
    refine ⟨Real.log a, Real.log_neg n i, ?_⟩
    rw [inside_roundPort, Real.exp_log n]
    exact fun x h => mem_ball_zero_iff.mpr ((w h).trans_lt b)

  have h : ∀ x ∉ (roundPort t).inside, s.sheet.frame =ᶠ[𝓝 x] K.cone.frame := fun x i =>
    mem_interior_iff_mem_nhds.mp (of_not_not fun a => i (k (.inr a)))
  refine ⟨t, j, ⟨?_, by simp, subset_union_left.trans k, by simp [holeBodies], ?_⟩, h⟩
  · rw [body_roundPort]
    exact Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr j)
  intro x p
  rw [show (roundPort t).chart = ofLinearEquiv (radialDilation t) from rfl,
      BallSplitting.cone_invariant_under_scaling]
  exact h _ (disjoint_right.mp (roundPort t).inside_disj_boundary p)

end ParallelProduct

end

end OAI.Geometry.Skein.BallOperations
