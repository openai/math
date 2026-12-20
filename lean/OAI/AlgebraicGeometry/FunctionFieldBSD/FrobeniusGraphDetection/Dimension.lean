module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
open Module

variable {k M N : Type} [Field k]
variable [AddCommGroup M] [Module k M] [FiniteDimensional k M]
variable [AddCommGroup N] [Module k N]

lemma finrank_pi_space {I : Type} [Fintype I] (P : I → Submodule k M) :
    finrank k (Submodule.pi Set.univ P) = ∑ i, finrank k (P i) := by
  let e : Submodule.pi Set.univ P ≃ₗ[k] (∀ i, P i) :=
    { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
      invFun := fun y => ⟨_, fun i _ => (y i).2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

lemma finrank_map_of_ker_le (f : M →ₗ[k] N) {P : Submodule k M}
    (h : LinearMap.ker f ≤ P) :
    finrank k (P.map f) + finrank k (LinearMap.ker f) = finrank k P := by
  have h' := (f.domRestrict P).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h'

lemma finrank_range_sup [FiniteDimensional k N] (f : M →ₗ[k] N) (P : Submodule k N) :
    finrank k ↥(LinearMap.range f ⊔ P) + finrank k (P.comap f) = finrank k M + finrank k P := by
  have hc : LinearMap.ker f ≤ P.comap f := fun _ hx =>
    Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp hx]; exact P.zero_mem)
  rw [← finrank_map_of_ker_le f hc, Submodule.map_comap_eq, ← add_assoc,
    Submodule.finrank_sup_add_finrank_inf_eq, add_right_comm,
    LinearMap.finrank_range_add_finrank_ker]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
