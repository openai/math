module
public import OAI.NumberTheory.BSD.AG.VB.Exact
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Split injections and SES of modules

In particular the characterization over commutative rings for finite
free modules, via ranks and splitting.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.AG
open Function Module

variable {R : Type*} [CommRing R]
  {A B C : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C}

def SplitInj (f : A →ₗ[R] B) : Prop := ∃ r : B →ₗ[R] A, r.comp f = LinearMap.id

def SplitSurj (f : A →ₗ[R] B) : Prop := ∃ s : B →ₗ[R] A, f.comp s = LinearMap.id

theorem SplitInj.injective (h : SplitInj f) : Injective f := by
  obtain ⟨r, hr⟩ := h
  exact LinearMap.injective_of_comp_eq_id _ _ hr

theorem SplitSurj.surjective (h : SplitSurj f) : Surjective f := by
  obtain ⟨s, hs⟩ := h
  exact LinearMap.surjective_of_comp_eq_id _ _ hs

theorem SplitInj.of_comp (h : SplitInj (g.comp f)) : SplitInj f := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.comp g, hr⟩

theorem SplitSurj.of_comp (h : SplitSurj (g.comp f)) : SplitSurj g := by
  obtain ⟨s, hs⟩ := h
  exact ⟨f.comp s, hs⟩

theorem SplitInj.comp (hg : SplitInj g) (hf : SplitInj f) : SplitInj (g.comp f) := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨t, ht⟩ := hf
  exact ⟨t.comp r, by rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f, hr]; exact ht⟩

theorem SplitSurj.comp (hg : SplitSurj g) (hf : SplitSurj f) : SplitSurj (g.comp f) := by
  obtain ⟨r, hr⟩ := hg
  obtain ⟨t, ht⟩ := hf
  exact ⟨t.comp r, by rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc r, ht]; exact hr⟩

theorem SplitInj.of_bijective (h : Bijective f) : SplitInj f :=
  let e := LinearEquiv.ofBijective f h
  ⟨e.symm, LinearMap.ext (e.symm_apply_apply)⟩

theorem SplitSurj.of_bijective (h : Bijective f) : SplitSurj f :=
  let e := LinearEquiv.ofBijective f h
  ⟨e.symm, LinearMap.ext (e.apply_symm_apply)⟩

theorem SplitInj.of_field {K : Type*} [Field K] [Module K A] [Module K B]
    {f : A →ₗ[K] B} (h : Injective f) : SplitInj f :=
  f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)

theorem SplitSurj.of_projective [Projective R B] (h : Surjective f) : SplitSurj f :=
  Module.projective_lifting_property f .id h

theorem splitSurj_iff [Projective R B] : SplitSurj f ↔ Surjective f :=
  ⟨SplitSurj.surjective, SplitSurj.of_projective⟩

theorem SplitInj.finrank_le [Nontrivial R] [Module.Finite R B] (h : SplitInj f) :
    finrank R A ≤ finrank R B := by
  obtain ⟨r, hr⟩ := h
  exact LinearMap.finrank_le_finrank_of_surjective (LinearMap.surjective_of_comp_eq_id _ _ hr)

theorem SplitInj.bijective [Module.Finite R A] [Module.Finite R B] [Free R A] [Free R B]
    (h : SplitInj f) (hle : finrank R B ≤ finrank R A) : Bijective f := by
  refine ⟨h.injective, ?_⟩
  obtain ⟨r, hr⟩ := h
  have hb := OrzechProperty.bijective_of_surjective_of_finrank_le r
    (LinearMap.surjective_of_comp_eq_id _ _ hr) hle
  exact fun b => ⟨r b, hb.injective (LinearMap.congr_fun hr _)⟩

namespace LinSES

theorem split_iff (h : LinSES f g) : SplitInj f ↔ SplitSurj g :=
  (h.exact.split_tfae h.inj h.surj).out 2 1

theorem splitInj [Projective R C] (h : LinSES f g) : SplitInj f :=
  h.split_iff.mpr (.of_projective h.surj)

variable [Nontrivial R] [Free R A] [Free R C] [Module.Finite R A] [Module.Finite R C]

theorem finrank_eq (h : LinSES f g) :
    finrank R B = finrank R A + finrank R C := by
  obtain ⟨s, hs⟩ := SplitSurj.of_projective h.surj
  let e := (h.exact.splitSurjectiveEquiv h.inj ⟨s, hs⟩).val
  rw [e.finrank_eq, Module.finrank_prod]

variable [Free R B] [Module.Finite R B]

theorem of_finrank_le (h : g.comp f = 0) (hf : SplitInj f) (hg : Surjective g)
    (hle : finrank R B ≤ finrank R A + finrank R C) : LinSES f g := by
  refine ⟨hf.injective, ?_, hg⟩
  obtain ⟨r, hr⟩ := hf
  have hr' x : r (f x) = x := LinearMap.congr_fun hr x
  have h' x : g (f x) = 0 := LinearMap.congr_fun h x
  have hp : Bijective (r.prod g) := by
    refine OrzechProperty.bijective_of_surjective_of_finrank_le _ ?_
      (by rwa [Module.finrank_prod])
    rintro ⟨a,c⟩
    obtain ⟨b, rfl⟩ := hg c
    refine ⟨f (a - r b) + b, ?_⟩
    rw [LinearMap.prod_apply, Function.prod_apply, map_add, map_add, hr', h', sub_add_cancel, zero_add]
  intro b
  constructor
  · intro hb
    exact ⟨r b, hp.injective (Prod.ext (hr' _) ((h' _).trans hb.symm))⟩
  · rintro ⟨a, rfl⟩
    exact h' a

end LinSES
end OAI.NumberTheory.BSD.AG
