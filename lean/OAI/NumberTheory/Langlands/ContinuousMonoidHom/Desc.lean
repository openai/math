module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Descent for continuous group homomorphisms. -/

public section

open Topology

namespace OAI.NumberTheory.Langlands.ContinuousMonoidHom
open _root_.ContinuousMonoidHom

variable {G H K : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    (π : G →ₜ* H) (f : G →ₜ* K) (hπ : IsQuotientMap π)
    (hf : π.toMonoidHom.ker ≤ f.toMonoidHom.ker)

include hπ hf in
theorem exists_descAlong : ∃ g : H →ₜ* K, ∀ x, g (π x) = f x := by
  let g := π.toMonoidHom.liftOfSurjective hπ.surjective ⟨f.toMonoidHom, hf⟩
  have hg (x) : g (π x) = f x :=
    π.toMonoidHom.liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv hπ.surjective) ⟨f.toMonoidHom, hf⟩ x
  exact ⟨⟨g, hπ.continuous_iff.mpr (f.continuous.congr fun x => (hg x).symm)⟩, hg⟩

/-- Descend through a quotient map. -/
noncomputable def descAlong : H →ₜ* K :=
  (exists_descAlong π f hπ hf).choose

@[simp] theorem descAlong_apply (x) :
    descAlong π f hπ hf (π x) = f x :=
  (exists_descAlong π f hπ hf).choose_spec x

end OAI.NumberTheory.Langlands.ContinuousMonoidHom
