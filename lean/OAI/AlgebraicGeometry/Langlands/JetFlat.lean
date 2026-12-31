module

public import Mathlib.RingTheory.RingHom.Flat

import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Flatness detected by jets

Purely algebraic lemma for the domain flatness theorem and the flatness
of the polydisk over the corresponding polynomial ring.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands

open TensorProduct

variable {R A : Type} [CommRing R] [CommRing A] [IsNoetherianRing A]


lemma eq_zero_of_jets {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] (x : M)
    (h : ∀ (m : Ideal A), m.IsMaximal → ∀ n : ℕ, x ∈ m ^ n • (⊤ : Submodule A M)) :
    x = 0 := by
  by_contra hx
  let I := LinearMap.ker (LinearMap.toSpanSingleton A M x)
  have hi : I ≠ ⊤ := fun he => hx (by
    have : (1 : A) • x = 0 := show 1 ∈ I by rw [he]; trivial
    simpa)
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal I hi
  obtain ⟨r,hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp (by rw [Submodule.mem_iInf]; exact h m hm)
  have he : 1 - (r : A) ∈ I := by
    change (1 - (r:A)) • x = 0
    rw [sub_smul,one_smul,hr,sub_self]
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr (by simpa using m.add_mem (hle he) r.prop))


lemma flat_of_factoring_jets [Algebra R A]
    (h : ∀ (m : Ideal A), m.IsMaximal → ∀ n : ℕ,
      ∃ (T : Type) (_ : AddCommGroup T) (_ : Module R T) (_ : Module.Flat R T)
        (f : A →ₗ[R] T) (g : T →ₗ[R] A ⧸ m ^ n),
        ∀ x, g (f x) = Ideal.Quotient.mk _ x) :
    Module.Flat R A := by
  refine Module.Flat.iff_lTensor_injective.mpr fun I hI => ?_
  have := Module.Finite.iff_fg.mpr hI
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine eq_zero_of_jets (A := A) x fun m hm n => ?_
  obtain ⟨T,_,_,hT,f,g,hfg⟩ := h m hm n
  let N := (m ^ n).restrictScalars R
  have hz : f.rTensor I x = 0 := by
    apply Module.Flat.iff_lTensor_injective.mp hT hI
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, hx, map_zero, map_zero]
  have hx' : x ∈ (N.mkQ.rTensor I).ker := by
    let g' : T →ₗ[R] A ⧸ N := g
    have he : g'.comp f = N.mkQ := DFunLike.ext _ _ hfg
    rw [← he,LinearMap.mem_ker, LinearMap.rTensor_comp, LinearMap.comp_apply, hz, map_zero]
  rw [rTensor_mkQ] at hx'
  obtain ⟨y,rfl⟩ := hx'
  clear hx hz
  induction y with
  | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | tmul a b =>
    simpa [smul_tmul'] using Submodule.smul_mem_smul (show (a:A) ∈ m^n from a.prop)
      (Submodule.mem_top (R := A) (x := (1:A) ⊗ₜ[R] b))

omit [IsNoetherianRing A] in
lemma comap_pow_le (f : R →+* A) (m : Ideal A) (n : ℕ) :
    (m.comap f) ^ n ≤ (m ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact pow_le_pow_left' Ideal.map_comap_le _

open Ideal.Quotient AdicCompletion

lemma flat_of_jets [IsNoetherianRing R] (f : R →+* A)
    (h : ∀ (m : Ideal A), m.IsMaximal → ∀ n : ℕ,
      Function.Bijective (Ideal.quotientMap _ f (comap_pow_le f m n))) : f.Flat := by
  let := f.toAlgebra
  refine flat_of_factoring_jets (R := R) (A := A) (fun m hm n => ?_)
  let I := m.comap f
  let e (k : ℕ) : (R ⧸ I^k) ≃ₐ[R] (A ⧸ m^k) := .ofBijective
    (Ideal.quotientMapₐ _ (Algebra.ofId _ _) (comap_pow_le f m k)) (h m hm k)
  let g (k) := (e k).symm.toAlgHom.comp (mkₐ R _)
  have he (k) (x) : e k (g k x) = mk _ x := (e k).apply_symm_apply _
  have hg {l k} (hlk : l ≤ k) : (factorₐ R (Ideal.pow_le_pow_right hlk)).comp (g k) = g l := by
    ext x
    apply (e l).injective
    rw [AlgHom.comp_apply, he]
    obtain ⟨r,hr⟩ := mk_surjective (g k x)
    have h0 := he k x
    rw [←hr] at h0 ⊢
    exact congrArg (factorPow m hlk) h0
  refine ⟨AdicCompletion I R, _, _, inferInstance,
    (liftAlgHom I g hg).toLinearMap,
    ((e n).toAlgHom.comp (evalₐ I n)).toLinearMap, fun x => ?_⟩
  change e n (evalₐ I n (liftAlgHom I g hg x)) = _
  rw [evalₐ_liftAlgHom, he]

end OAI.AlgebraicGeometry.Langlands
