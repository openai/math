module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Size

/-!
# Auxiliaries for graph calculations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

@[elab_as_elim]
lemma word_induction {motive : U k C q ι → Prop} (x : U k C q ι)
    (word_case : ∀ v, motive (word k v))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  refine PiTensorProduct.induction_on x ?_ add
  intro r v
  simpa [word, MultilinearMap.map_update_smul] using
    word_case (Function.update v 0 (r • v 0))

/-- Product functional, or more generally product of slot evaluations
into C. -/
def via (t : Pos q → (ι → C) →ₗ[k] C) : U k C q ι →ₗ[k] C :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k _ C).compLinearMap t)

lemma via_word (t : Pos q → (ι → C) →ₗ[k] C) (v) :
    via t (word k v) = ∏ i, t i (v i) := by
  rw [via, word, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

variable {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

lemma finrank_comap [FiniteDimensional k M] [FiniteDimensional k N]
    (f : M →ₗ[k] N) (hf : Function.Surjective f) (P : Submodule k N) :
    finrank k (P.comap f) + finrank k (N ⧸ P) = finrank k M := by
  have h := finrank_range_sup f P
  rw [LinearMap.range_eq_top.mpr hf, top_sup_eq, finrank_top] at h
  have := P.finrank_quotient_add_finrank
  omega

lemma mem_of_single {I : Type} [Fintype I] [DecidableEq I]
    {P : Submodule k (I → M)} (x : I → M) (h : ∀ i, Pi.single i (x i) ∈ P) :
    x ∈ P := by
  rw [← Finset.univ_sum_single x]
  exact P.sum_mem fun i _ => h i

lemma surj_of_single {I : Type} [Fintype I] [DecidableEq I]
    (f : N →ₗ[k] (I → M)) (h : ∀ i x, ∃ y, f y = Pi.single i x) :
    Function.Surjective f :=
  fun x => (mem_of_single (P := LinearMap.range f) x (fun i => h i (x i)))

lemma quotient_pi_finrank [FiniteDimensional k M] (I : Type) [Fintype I]
    (P : Submodule k M) :
    finrank k ((I → M) ⧸ Submodule.pi Set.univ (fun _ => P)) =
      Fintype.card I * finrank k (M ⧸ P) := by
  apply Nat.add_right_cancel (m := finrank k (Submodule.pi Set.univ (fun _ : I => P)))
  rw [Submodule.finrank_quotient_add_finrank, finrank_pi_space, finrank_pi_fintype]
  simp [← Nat.mul_add, Submodule.finrank_quotient_add_finrank]

abbrev NegSlot (q : ℕ) := {i : Pos q // i ≠ 0}

lemma card_negSlot : Fintype.card (NegSlot q) = q := by
  simp [NegSlot, Pos, Fintype.card_subtype_compl]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
