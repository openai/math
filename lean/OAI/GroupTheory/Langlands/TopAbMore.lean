module

public import OAI.GroupTheory.Langlands.TopAb

/-!
# More on topological abelianization
-/

public section

namespace OAI.GroupTheory.Langlands

open Topology
open scoped commutatorElement

/-- Lifting from an abelian quotient along a dense homomorphism.
Say `f : G → Γ` has dense image, and `p : G → A` is an abelian quotient
with compact kernel, in a commutative square over `TopAb Γ`. Then `G`
surjects onto the fiber product. -/
theorem lift_dense_topAb
    {G Γ A : Type*} [Group G] [TopologicalSpace G]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    [CommGroup A] (f : G →ₜ* Γ) (p : G →* A) (r : A → TopAb Γ)
    (hf : DenseRange f) (hp : Function.Surjective p)
    (hc : IsCompact (p.ker : Set G)) (hr : ∀ g, r (p g) = TopAb.mk Γ (f g))
    (a : A) (γ : Γ) (h : r a = TopAb.mk Γ γ) :
    ∃ g : G, p g = a ∧ f g = γ := by
  let H := p.ker.map f.toMonoidHom
  have hH : IsClosed (H : Set Γ) := (hc.image f.continuous).isClosed
  have bracket (x y : Γ) : ⁅x, y⁆ ∈ H := by
    refine hf.induction_on₂ (hH.preimage ?_) ?_ x y
    · simp only [commutatorElement_def]
      fun_prop
    · intro g g'
      refine ⟨⁅g, g'⁆, ?_, map_commutatorElement f g g'⟩
      change p ⁅g, g'⁆ = 1
      rw [map_commutatorElement, commutatorElement_def, mul_comm (p g) (p g'),
        mul_inv_cancel_right, mul_inv_cancel]
  have ker : (TopAb.mk Γ).toMonoidHom.ker ≤ H := by
    rw [(TopAb.isTopAb_mk Γ).ker]
    refine Subgroup.topologicalClosure_minimal _ ?_ hH
    exact Subgroup.commutator_le.mpr fun x _ y _ => bracket x y
  obtain ⟨g, rfl⟩ := hp a
  have : γ / f g ∈ H := by
    apply ker
    change TopAb.mk Γ (γ / f g) = 1
    rw [map_div, ← hr, h, div_self']
  obtain ⟨z, hz, hz'⟩ := this
  change p z = 1 at hz
  change f z = _ at hz'
  exact ⟨z * g, by rw [map_mul, hz, one_mul], by rw [map_mul, hz', div_mul_cancel]⟩

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A]

theorem IsTopAb.inv [IsTopologicalGroup A] {p : G →ₜ* A} (h : IsTopAb p) :
    IsTopAb p⁻¹ where
  isOpenQuotientMap := (Homeomorph.inv A).isOpenQuotientMap.comp h.isOpenQuotientMap
  ker := by
    rw [← h.ker]
    exact Subgroup.ext fun _ => inv_eq_one

theorem IsTopAb.of_proper [T2Space A] {p : G →ₜ* A}
    (hp : IsProperMap p) (hs : Function.Surjective p)
    (hk : p.toMonoidHom.ker ≤ (commutator G).topologicalClosure) :
    IsTopAb p where
  isOpenQuotientMap := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hp.isClosedMap.isQuotientMap hp.continuous hs)
  ker := hk.antisymm (commutator_topologicalClosure_le_ker p)

end OAI.GroupTheory.Langlands
