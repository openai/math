import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
Normalized vectors of minimal support span each subspace of finitely supported functions and are
fixed by coefficient automorphisms preserving that subspace.
-/

namespace OAI.LinearAlgebra.Finsupp

open Function Set _root_.Finsupp
open scoped BigOperators
noncomputable section

variable {𝕜 ι : Type*} [Field 𝕜]

structure IsNormalizedCircuit (R : Submodule 𝕜 (ι →₀ 𝕜)) (u : ι →₀ 𝕜) : Prop where
  exists_one : ∃ i, u i = 1
  mem : u ∈ R
  minimal : ∀ t ∈ R, t.support ⊂ u.support → t = 0

namespace IsNormalizedCircuit
variable {R : Submodule 𝕜 (ι →₀ 𝕜)} {u v : ι →₀ 𝕜}

theorem eq_zero_of_vanishing (p : IsNormalizedCircuit R u) {i : ι} (h : i ∈ u.support) (g : v ∈ R)
    (s : v.support ⊆ u.support) (t : v i = 0) :
    v = 0 :=
  p.minimal v g ⟨s, fun x => mem_support_iff.mp (x h) t⟩

theorem unique_of_eq_one (p : IsNormalizedCircuit R u) {i : ι} (h : u i = 1) (g : v ∈ R)
    (s : v.support ⊆ u.support)
    (t : v i = 1) : v = u := by
  classical
  refine sub_eq_zero.mp (p.eq_zero_of_vanishing (i := i) (mem_support_iff.mpr ?_)
      (R.sub_mem g p.mem)
    (support_sub.trans (Finset.union_subset s Subset.rfl)) ?_)
  · exact h.trans_ne one_ne_zero
  · simp [t, h]

theorem exists_support_subset (s : v ∈ R) (v0 : v ≠ 0) :
    ∃ u, IsNormalizedCircuit R u ∧ u.support ⊆ v.support := by
  classical
  let P := fun n : ℕ => ∃ u ∈ R, u ≠ 0 ∧ u.support ⊆ v.support ∧ u.support.card = n
  have pp : ∃ n, P n := ⟨_, v, s, v0, Subset.rfl, rfl⟩
  obtain ⟨u, p, k, n, a⟩ := Nat.find_spec pp
  obtain ⟨i, j⟩ := support_nonempty_iff.mpr k
  have c : u i ≠ 0 := mem_support_iff.mp j
  refine ⟨(u i)⁻¹ • u, ⟨⟨i, ?_⟩, R.smul_mem _ p, fun t ht ts => ?_⟩, support_smul.trans n⟩
  · simp [c]
  by_contra e
  have w : t.support ⊂ u.support := lt_of_lt_of_le ts support_smul
  exact Nat.find_min pp (a ▸ Finset.card_lt_card w) ⟨t, ht, e, w.subset.trans n, rfl⟩

theorem mem_span {v} {I : Set ι} (s : v ∈ R) (b : ↑v.support ⊆ I) :
    v ∈ Submodule.span 𝕜 {u | IsNormalizedCircuit R u ∧ ↑u.support ⊆ I} := by
  classical
  by_cases e : v = 0
  · exact e ▸ Submodule.zero_mem _
  obtain ⟨u, h, p⟩ := exists_support_subset s e
  obtain ⟨i, k⟩ := h.exists_one
  have d : (v-v i • u).support ⊂ v.support := by
    refine ⟨support_sub.trans (Finset.union_subset Subset.rfl (support_smul.trans p)), fun w => ?_⟩
    exact mem_support_iff.mp (w (p (mem_support_iff.mpr (k.trans_ne one_ne_zero)))) (by simp [k])
  have j :=
    mem_span (v := v - v i • u) (R.sub_mem s (R.smul_mem (v i) h.mem)) (I := I)
      (fun x n => b (d.subset n))
  nth_rw 1 [←sub_add_cancel v (v i • u)]
  apply Submodule.add_mem _ j
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, fun x y => b (p y)⟩)
termination_by v.support.card
decreasing_by exact Finset.card_lt_card d

end IsNormalizedCircuit

variable (ρ : 𝕜 ≃+* 𝕜)

def mapCoefficients : (ι →₀ 𝕜) →ₛₗ[ρ.toRingHom] (ι →₀ 𝕜) := Finsupp.mapRange.linearMap {
    toFun := ρ, map_add' := map_add ρ , map_smul' := map_mul ρ }

theorem mapCoefficients_apply (u : ι →₀ 𝕜) (i) : mapCoefficients ρ u i = ρ (u i) := rfl

theorem IsNormalizedCircuit.mapCoefficients_eq_self {R : Submodule 𝕜 (ι →₀ 𝕜)} {u : ι →₀ 𝕜}
    (p : IsNormalizedCircuit R u) (e : ∀ v ∈ R, mapCoefficients ρ v ∈ R) : mapCoefficients ρ u =
      u := by
  classical
  obtain ⟨i, k⟩ := p.exists_one
  apply p.unique_of_eq_one k (e u p.mem)
  · exact support_mapRange (hf := map_zero _)
  rw [mapCoefficients_apply, k, map_one]

end

end OAI.LinearAlgebra.Finsupp

namespace OAI.LinearAlgebra

variable {𝕜 L : Type*} [Field 𝕜] [AddCommGroup L] [Module 𝕜 L]

/-- A spanning set in a finite-dimensional space contains a basis indexed by the dimension. -/
theorem exists_basis_subset {t : Set L} (h : Submodule.span 𝕜 t = ⊤) [Module.Finite 𝕜 L] :
    ∃ b : Module.Basis (Fin (Module.finrank 𝕜 L)) 𝕜 L, Set.range b ⊆ t := by
  have k := Submodule.exists_fun_fin_finrank_span_eq 𝕜 t
  rw [h, finrank_top] at k
  obtain ⟨f, hf, hspan, hind⟩ := k
  refine ⟨Module.Basis.mk hind hspan.ge, ?_⟩
  rw [Module.Basis.coe_mk]
  rintro y ⟨i, rfl⟩
  exact hf i

end OAI.LinearAlgebra
