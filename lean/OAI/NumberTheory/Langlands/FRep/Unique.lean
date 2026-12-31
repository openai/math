module

public import OAI.NumberTheory.Langlands.FRep.Coeff
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Unique continuation of matrix coefficients

On a topological group, there is a fixed neighborhood through which any
matrix coefficient from any tensor-generated representation vanishing
near a point must vanish. For profinite groups this can be an open normal
subgroup. A direct Noetherian argument taking the place of irreducibility
of the identity component of monodromy.
-/

namespace OAI.NumberTheory.Langlands.FRep

open Filter Topology

variable {k G : Type} [Field k]

private theorem uniform (A : Subalgebra k (G → k)) [IsNoetherianRing A] (l : Filter G) :
    ∀ᶠ g in l, ∀ f ∈ A, (∀ᶠ x in l, f x = 0) → f g = 0 := by
  let I : Ideal A := {
    carrier := {f | ∀ᶠ x in l, f.val x = 0}
    zero_mem' := Eventually.of_forall fun _ => rfl
    add_mem' := fun hf hg => (Eventually.and hf hg).mono fun _ h =>
      add_eq_zero_iff_eq_neg.mpr (by rw [h.1, h.2, neg_zero])
    smul_mem' := fun a _ hf => Eventually.mono hf fun _ h => mul_eq_zero_of_right _ h
  }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have : ∀ᶠ x in l, ∀ f ∈ s, f.val x = 0 :=
    (eventually_all_finite s.finite_toSet).mpr fun _ hf =>
      hs.le (Submodule.subset_span hf)
  filter_upwards [this] with g hg f fa hf
  let J := RingHom.ker ((Pi.evalAlgHom k (fun _ => k) g).comp A.val)
  have : I ≤ J := hs.ge.trans (Submodule.span_le.mpr fun a ha => hg a ha)
  exact this (show (⟨f, fa⟩ : A) ∈ I from hf)

@[expose] public section

variable [Group G] [TopologicalSpace G] {X : FRep k G}

/-- Unique continuation for the coefficient algebra, on translates of U. -/
def CoeffUnique (X : FRep k G) (U : Set G) : Prop :=
  ∀ ⦃f : G → k⦄, f ∈ X.coeffAlgebra → ∀ ⦃x y⦄, (∀ᶠ g in 𝓝 x, f g = 0) →
    x⁻¹ * y ∈ U → f y = 0

variable {U : Set G}

theorem CoeffUnique.comp (h : X.CoeffUnique U) {H : Type} [Group H] [TopologicalSpace H]
    (φ : H →* G) (hφ : IsOpenMap φ) : (X.comp φ).CoeffUnique (φ ⁻¹' U) := by
  intro f hf x y hx hy
  obtain ⟨f, hf2, rfl⟩ := X.coeffAlgebra_comp φ hf
  have : ∀ᶠ g in 𝓝 (φ x), f g = 0 := (hφ.nhds_le x) hx
  exact h hf2 this (by rw [← map_inv, ← map_mul]; exact hy)

theorem CoeffUnique.tensorGenerated (h : X.CoeffUnique U) {Y : FRep k G}
    (hy : X.TensorGenerated Y) : Y.CoeffUnique U :=
  fun _ hf => h (hy.coeffAlgebra_le hf)

variable [IsTopologicalGroup G]

theorem exists_coeffUnique (X : FRep k G) :
    ∃ U ∈ 𝓝 (1 : G), X.CoeffUnique U := by
  have := X.coeffAlgebra.fg_iff_finiteType.mp X.coeffAlgebra_fg
  have := Algebra.FiniteType.isNoetherianRing k X.coeffAlgebra
  refine ⟨_, uniform X.coeffAlgebra (𝓝 1), ?_⟩
  intro f hf x y hx hy
  have : Tendsto (x * ·) (𝓝 1) (𝓝 x) := by
    simpa only [mul_one] using (show Continuous (x * ·) by fun_prop).tendsto (1 : G)
  have he := hy _ (X.coeffAlgebra_left hf x) (this.eventually hx)
  rwa [mul_inv_cancel_left] at he

theorem exists_openNormal_coeffUnique [CompactSpace G] [TotallyDisconnectedSpace G]
    (X : FRep k G) : ∃ N : OpenNormalSubgroup G, X.CoeffUnique N := by
  obtain ⟨U, hu, h⟩ := X.exists_coeffUnique
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  exact ⟨N, fun _ hf _ _ hx hy => h hf hx (interior_subset (hN hy))⟩

end
end OAI.NumberTheory.Langlands.FRep
