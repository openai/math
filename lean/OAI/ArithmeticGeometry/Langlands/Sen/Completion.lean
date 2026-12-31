module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Completing a normed field with isometric action
-/

open UniformSpace
open scoped Topology

namespace OAI.ArithmeticGeometry.Langlands.Sen

/-- Joint continuity of an isometric action may be checked on a dense subset, and
there it suffices to check continuity of the orbit maps. -/
public theorem continuousSMul_of_denseRange {D X G : Type*} [PseudoMetricSpace X]
    [TopologicalSpace G] [SMul G X] [IsIsometricSMul G X]
    {i : D → X} (hi : DenseRange i) (h : ∀ d, Continuous fun g : G ↦ g • i d) :
    ContinuousSMul G X := by
  constructor
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := hi.exists_dist_lt z.2 (show 0 < ε / 3 by positivity)
  have hd₁ : Continuous fun w : G × X ↦ w.1 • i d := (h d).comp continuous_fst
  have hd₂ : ∀ᶠ w : G × X in 𝓝 z, dist w.2 (i d) < ε / 3 :=
    (continuous_snd.dist continuous_const).continuousAt.eventually (gt_mem_nhds hd)
  filter_upwards [hd₂, Metric.tendsto_nhds.mp (hd₁.tendsto z) (ε / 3) (by positivity)]
    with w hw hw'
  refine lt_of_le_of_lt (dist_triangle4 _ (w.1 • i d) (z.1 • i d) _) ?_
  rw [(isometry_smul X w.1).dist_eq, (isometry_smul X z.1).dist_eq, dist_comm (i d)]
  linarith

variable (F G : Type) [NontriviallyNormedField F]
variable [Group G] [MulSemiringAction G F]

/-- A completion with isometric group action extending that on the dense subfield.
Used to put a kernel opacity boundary around the completion construction. -/
public structure CompletionModel where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [complete : CompleteSpace carrier]
  [algebra : NormedAlgebra F carrier]
  [action : MulSemiringAction G carrier]
  [isom : IsIsometricSMul G carrier]
  dense : DenseRange (algebraMap F carrier)
  smul : ∀ g : G, ∀ x, g • algebraMap F carrier x = algebraMap F carrier (g • x)

/-- Standard completion extending an isometric action. -/
public noncomputable opaque completionModel [IsIsometricSMul G F] : CompletionModel F G := by
  letI : NontriviallyNormedField (Completion F) := {
    (inferInstance : NormedField (Completion F)) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := F)
      exact ⟨x, by rwa [Completion.norm_coe]⟩ }
  haveI : UniformContinuousConstSMul G F := ⟨fun g ↦ (isometry_smul F g).uniformContinuous⟩
  have hs : ∀ g : G, Continuous fun x : Completion F ↦ g • x := fun g ↦ continuous_const_smul g
  letI : MulSemiringAction G (Completion F) := {
    smul_one := by
      intro g
      rw [← Completion.coe_one, ← Completion.coe_smul, smul_one]
    smul_mul := by
      intro g x y
      induction x, y using Completion.induction_on₂ with
      | hp =>
        exact isClosed_eq ((hs g).comp (continuous_fst.mul continuous_snd))
          (((hs g).comp continuous_fst).mul ((hs g).comp continuous_snd))
      | ih x y => rw [← Completion.coe_mul, ← Completion.coe_smul, smul_mul',
          Completion.coe_mul, Completion.coe_smul, Completion.coe_smul] }
  haveI : IsIsometricSMul G (Completion F) := by
    refine ⟨fun g ↦ Isometry.of_dist_eq ?_⟩
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (((hs g).comp continuous_fst).dist ((hs g).comp continuous_snd))
        (continuous_fst.dist continuous_snd)
    | ih x y =>
      rw [← Completion.coe_smul, ← Completion.coe_smul, Completion.dist_eq,
        Completion.dist_eq, (isometry_smul F g).dist_eq]
  exact {
    carrier := Completion F
    dense := Completion.denseRange_coe
    smul := fun g x ↦ (Completion.coe_smul g x).symm }

end OAI.ArithmeticGeometry.Langlands.Sen
