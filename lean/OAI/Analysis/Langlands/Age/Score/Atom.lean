module

public import OAI.Analysis.Langlands.Age.Laws
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Isolating frequency zero

Using the fixed subspace under the pitch action.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace OAI.Analysis.Langlands.Age.Score

open MeasureTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (M : Score G)

/-- Pitch-invariant vectors. -/
def fixed : Submodule ℝ M.Space where
  carrier := {x | ∀ f : Age G, ∀ t, ⟪x, M.vec (f.slide t)⟫ = ⟪x, M.vec f⟫}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb f t
    rw [inner_add_left, inner_add_left, ha f t, hb f t]
  smul_mem' := by
    intro c a ha f t
    rw [inner_smul_left, inner_smul_left, ha f t]

theorem mem_fixed (x : M.Space) :
    x ∈ M.fixed ↔ ∀ f : Age G, ∀ t, ⟪x, M.vec (f.slide t)⟫ = ⟪x, M.vec f⟫ := Iff.rfl

theorem fixed_closed : IsClosed (M.fixed : Set M.Space) := by
  change IsClosed {x | ∀ _, ∀ _, _}
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

instance : CompleteSpace M.fixed := M.fixed_closed.completeSpace_coe

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Isolation law for real linear functionals on the test values. -/
def AtomLaw (T : G → E) (b : ℝ) : Prop :=
  ∀ (l : E →ₗ[ℝ] ℝ) (f : Age G),
    (∀ g : G, (∫ t : ℝ, f.sig (Multiplicative.ofAdd t, g)) = l (T g)) →
    ‖M.fixed.starProjection (M.vec f)‖ ^ 2 = b * ∫ g, l (T g) ^ 2 ∂haarProb G

end OAI.Analysis.Langlands.Age.Score
