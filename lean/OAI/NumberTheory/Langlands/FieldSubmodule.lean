module

public import OAI.NumberTheory.Langlands.Submodule
import OAI.NumberTheory.Langlands.IsBC.Ker
import OAI.Algebra.Langlands.SpanSquare
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# More semilinear image lemmas

In particular: base change for subspaces.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Algebra.Langlands

section

variable {k l : Type} [CommRing k] [CommRing l] {σ : k →+* l}
  {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module l M']
  {N N' : Type} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module l N']
  {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'}
  {u : M →ₗ[k] N} {v : M' →ₗ[l] N'}

theorem spanMap_iSup {ι : Sort*} (f : M →ₛₗ[σ] M') (S : ι → Submodule k M) :
    spanMap f (⨆ i, S i) = ⨆ i, spanMap f (S i) :=
  eq_of_forall_ge_iff fun _ => by simp only [iSup_le_iff, spanMap_le]

theorem spanMap_image (h : ∀ x, v (f x) = g (u x)) (S : Submodule k M) :
    spanMap g (S.map u) = (spanMap f S).map v := by
  rw [← spanMap_eq_map (f := u), ← spanMap_eq_map (f := v)]
  exact (spanMap_square h S).symm

theorem IsBC.spanMap_range (hf : IsBC f) (h : ∀ x, v (f x) = g (u x)) :
    spanMap g u.range = v.range := by
  rw [← Submodule.map_top, spanMap_image h, hf.spanMap_top, Submodule.map_top]

theorem IsBC.mapQ_of_eq (hf : IsBC f) {S : Submodule k M} {S' : Submodule l M'}
    (hS : spanMap f S = S') :
    IsBC (S.mapQ S' f (spanMap_le.mp hS.le)) := by
  subst S'
  exact hf.mapQ S

end

variable {k l : Type} [Field k] [Field l] {σ : k →+* l}
  {M M' : Type} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module l M']
  {N N' : Type} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module l N']
  {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'}
  {u : M →ₗ[k] N} {v : M' →ₗ[l] N'}

theorem IsBC.restrict_field (hf : IsBC f) {S : Submodule k M} {S' : Submodule l M'}
    (hS : spanMap f S = S') :
    IsBC (f.restrict (p := S) (q := S') (fun _ hx => spanMap_le.mp hS.le hx)) := by
  subst S'
  apply hf.of_retract S.subtype (spanMap f S).subtype (fun _ => rfl)
  · obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective (by simp)
    exact ⟨p, DFunLike.congr_fun hp⟩
  · exact spanMap_spanMapRestrict

theorem IsBC.spanMap_ker_field (hf : IsBC f) (hg : IsBC g) (h : ∀ x, v (f x) = g (u x)) :
    spanMap f u.ker = v.ker := by
  rw [← LinearMap.ker_rangeRestrict, ← LinearMap.ker_rangeRestrict (f := v)]
  exact hf.spanMap_ker (hg.restrict_field (hf.spanMap_range h))
    (fun x => Subtype.ext (h x)) (LinearMap.surjective_rangeRestrict u)

theorem IsBC.spanMap_comap_field (hf : IsBC f) (hg : IsBC g) (h : ∀ x, v (f x) = g (u x))
    (S : Submodule k N) :
    spanMap f (S.comap u) = (spanMap g S).comap v := by
  have e := hf.spanMap_ker_field (hg.mapQ S)
    (u := S.mkQ ∘ₗ u) (v := (spanMap g S).mkQ ∘ₗ v)
    (fun x => congrArg (spanMap g S).mkQ (h x))
  simpa only [LinearMap.ker_comp, Submodule.ker_mkQ] using e

end OAI.NumberTheory.Langlands
