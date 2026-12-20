module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Descent
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.DescentFrames

/-!
# Descending divisor classes by a norm
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open scoped TensorProduct

public instance : Descent where
  descend {k} _ p _ _ {Ω} _ _ _ {Y X} c {ℓ} _ h x hx := by
    obtain ⟨T,hT,tx⟩ := Submodule.mem_span_finite_of_mem_span hx
    let e := (Fintype.equivFin T).symm
    choose D hD using fun i => hT (e i).property
    obtain ⟨A,_,_,s,d,pos,norm⟩ := Desc.pic_norm c p D
    let F := d • ∑ a, pullQ ℓ 2 (galMap c (s a))
    let W := LinearMap.range ((invQ ℓ c Set.univ).subtype ∘ₗ cycleQ ℓ c h Set.univ)
    have incl : Submodule.span ℚ_[ℓ] T ≤ W.comap F := by
      refine Submodule.span_le.mpr ?_
      suffices ∀ t : T, F t.val ∈ W from fun t ht => this ⟨t,ht⟩
      intro t
      obtain ⟨i,rfl⟩ := e.surjective t
      rw [← hD]
      obtain ⟨E,hE⟩ := norm i
      refine ⟨1 ⊗ₜ[ℤ] E, ?_⟩
      rw [LinearMap.comp_apply, Submodule.coe_subtype, cycleQ_tmul, one_smul, pullQ_c1Q,
        hE,map_nsmul,map_sum]
      unfold F
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      simp_rw [pullQ_c1Q]
    have m : F x.val ∈ W := incl tx

    unfold F at m
    simp_rw [LinearMap.smul_apply, LinearMap.sum_apply, x.property _ (Set.mem_univ _)] at m
    rw [Finset.sum_const, Finset.card_univ, ← mul_smul,
      ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], W.smul_mem_iff
        (Nat.cast_ne_zero.mpr (mul_ne_zero pos.ne' Fintype.card_ne_zero))] at m
    obtain ⟨z,hz⟩ := m
    exact ⟨z, Subtype.ext hz⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
