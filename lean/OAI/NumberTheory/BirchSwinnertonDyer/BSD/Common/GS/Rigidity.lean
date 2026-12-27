module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Large
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open _root_.Representation (IsSemisimpleRepresentation)
open Module (finrank)
open scoped TensorProduct RepNotation

open Filter
namespace BSD.Common.GS
namespace Rigidity
variable {K : Type} [Field K]

section

variable [NumberField K] (A B : GS K) [A.IsAV] [B.IsAV] (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

lemma injective_end : Injective (A.vpcHom A p) := by
  intro f g h
  obtain ⟨f, rfl⟩ := endAsHom.surjective f
  obtain ⟨g, rfl⟩ := endAsHom.surjective g
  congr 1
  apply actVpC_injective A p
  rw [← vpcHom_endAsHom, ← vpcHom_endAsHom, h]

lemma large_end : ∀ᶠ p : Nat.Primes in cofinite, ∀ [Algebra ℚ_[p] ℂ],
    IsSemisimpleRepresentation (A.ρVC p) ∧ Surjective (A.vpcHom A p) := by
  filter_upwards [A.large_faltings] with p h alg
  refine ⟨h.1, fun f => ?_⟩
  obtain ⟨e, he⟩ := h.2 f.toLinearMap f.comm
  exact ⟨endAsHom e, Representation.IntertwiningMap.ext (by rw [vpcHom_endAsHom, he])⟩

private lemma retract {A B C : GS K}
    (a : ℂ ⊗[ℤ] (C ⟶ A)) (i : ℂ ⊗[ℤ] (A ⟶ C))
    (b : ℂ ⊗[ℤ] (C ⟶ B)) (j : ℂ ⊗[ℤ] (B ⟶ C))
    (ha : tcomp a i = (1 : ℂ) ⊗ₜ 𝟙 A) (hb : tcomp b j = (1 : ℂ) ⊗ₜ 𝟙 B)
    (p : Nat.Primes) [Algebra ℚ_[p] ℂ] [C.IsAV] :
    Injective (A.vpcHom B p) ∧
      (Surjective (C.vpcHom C p) → Surjective (A.vpcHom B p)) := by
  constructor
  · intro f g e
    have h' : tcomp j (tcomp f a) = tcomp j (tcomp g a) :=
      injective_end C p (by simp only [vpcHom_tcomp, e])
    have hg : tcomp f a = tcomp g a := by
      simpa only [← tcomp_assoc b, hb, id_tcomp] using congrArg (tcomp b) h'
    simpa only [tcomp_assoc, ha, tcomp_id] using congrArg (fun x => tcomp x i) hg
  · intro h f
    obtain ⟨x, hx⟩ := h ((B.vpcHom C p j).comp (f.comp (C.vpcHom A p a)))
    refine ⟨tcomp b (tcomp x i), ?_⟩
    rw [vpcHom_tcomp, vpcHom_tcomp, hx]
    let l := (C.vpcHom B p b).comp (B.vpcHom C p j)
    let r := (C.vpcHom A p a).comp (A.vpcHom C p i)
    change l.comp (f.comp r) = f
    dsimp only [l, r]
    rw [← vpcHom_tcomp, ← vpcHom_tcomp, hb, ha, vpcHom_id, vpcHom_id]
    rfl

lemma from_prod : Injective (A.vpcHom B p) ∧
      (Surjective ((A.prod B).vpcHom (A.prod B) p) → Surjective (A.vpcHom B p)) :=
  retract (1 ⊗ₜ prodFst A B) (1 ⊗ₜ prodInl A B) (1 ⊗ₜ prodSnd A B) (1 ⊗ₜ prodInr A B)
    (by simp [prodInl]) (by simp [prodInr]) p

lemma finrank_eq (h : Surjective (A.vpcHom B p)) :
    finrank ℂ (A.ρVC p →ᵣ B.ρVC p) = finrank ℤ (A ⟶ B) :=
  (LinearEquiv.ofBijective _ ⟨(from_prod A B p).1, h⟩).finrank_eq.symm.trans
    Module.finrank_baseChange

lemma injective_onVpC_hom : Injective (fun f : A ⟶ B => f.onVpC p) := by
  intro f g h
  change f.onVpC p = g.onVpC p at h
  apply Module.Flat.tensorProduct_mk_injective ℤ _ ℂ
  apply (from_prod A B p).1
  apply Representation.IntertwiningMap.ext
  simp only [TensorProduct.mk_apply, vpcHom_tmul, h]

private lemma up_to_multiple {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (r : finrank ℤ M = finrank ℤ N) (f : M →ₗ[ℤ] N)
    (i : Injective f) (y : N) :
    ∃ n : ℕ, 0 < n ∧ ∃ x, f x = n • y := by
  have h := (LinearMap.range f).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj i, r, add_eq_right] at h
  obtain ⟨a, ha, e⟩ := Module.finrank_eq_zero_iff.mp h ((LinearMap.range f).mkQ y)
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, ?_⟩
  change _ ∈ LinearMap.range f
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (LinearMap.range f).mkQ _ = _
  rw [map_nsmul]
  simpa using! e

structure Full : Prop where
  aa : Surjective (A.vpcHom A p)
  ab : Surjective (A.vpcHom B p)
  ba : Surjective (B.vpcHom A p)
  sa : IsSemisimpleRepresentation (A.ρVC p)
  sb : IsSemisimpleRepresentation (B.ρVC p)

lemma large_full : ∀ᶠ p : Nat.Primes in cofinite, ∀ [Algebra ℚ_[p] ℂ], Full A B p := by
  filter_upwards [large_end A, large_end B, large_end (A.prod B), large_end (B.prod A)]
    with p ha hb hab hba alg
  exact ⟨ha.2, (from_prod A B p).2 hab.2, (from_prod B A p).2 hba.2, ha.1, hb.1⟩

private lemma rank_compat (full : Full A B p) (e : A.ρVC p ≃ᵣ B.ρVC p) :
    finrank ℤ (B ⟶ A) = finrank ℤ (A ⟶ A) := by
  rw [← finrank_eq _ _ _ full.ba, ← finrank_eq _ _ _ full.aa]
  apply LinearEquiv.finrank_eq
  exact {
    toFun := fun f => f.comp e.toIntertwiningMap
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    invFun := fun f => f.comp e.symm.toIntertwiningMap
    left_inv := by intro f; apply DFunLike.ext; intro v; simp
    right_inv := by intro f; apply DFunLike.ext; intro v; simp
  }

variable {A B} in
lemma isIsogeny_iff_bijective_onVpC (full : Full A B p) (f : A ⟶ B) :
    f.IsIsogeny ↔ Bijective (f.onVpC p) := by
  refine ⟨fun h => h.bijective_onVpC p, fun h => ?_⟩
  let e : A.ρVC p ≃ᵣ B.ρVC p :=
    .ofLinearEquiv (LinearEquiv.ofBijective _ h) (onVpC_intertwines p f)
  have cancel (C : GS K) [C.IsAV] {g g' : B ⟶ C} (h' : f ≫ g = f ≫ g') : g = g' := by
    apply injective_onVpC_hom B C p
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := h.2 v
    change g.onVpC p _ = g'.onVpC p _
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← onVpC_comp, ← onVpC_comp, h']
  obtain ⟨n, hn, g, hg⟩ := up_to_multiple (rank_compat A B p full e)
    (Linear.comp A B A f) (fun _ _ => cancel A) (𝟙 A)
  change f ≫ g = _ at hg
  refine ⟨n, hn, g, hg, cancel B ?_⟩
  simp [← Category.assoc, hg]

end

/-- If `f + c g` is invertible we can replace c by an integer: only finitely
many replacements would create a kernel. -/
private lemma perturb {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (f g : V →ₗ[ℂ] W) (c : ℂ) (h : Bijective ⇑(f + c • g)) :
    ∃ n : ℕ, Bijective ⇑(f + (n : ℂ) • g) := by
  let e := LinearEquiv.ofBijective _ h
  let u : Module.End ℂ V := e.symm.toLinearMap ∘ₗ g
  have hi : Injective (fun n : ℕ => (c - n)⁻¹) := by intro a b; simp
  obtain ⟨n, hn⟩ := (u.finite_spectrum.preimage hi.injOn).exists_notMem
  refine ⟨n, ?_⟩
  by_cases hc : c = n
  · rwa [← hc]
  change (c - n)⁻¹ ∉ spectrum ℂ u at hn
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
    not_ne_iff] at hn
  rw [Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq,
    and_self, injective_iff_map_eq_zero]
  intro x hx
  rw [← Submodule.mem_bot ℂ, ← hn, Module.End.mem_eigenspace_iff]
  rw [eq_inv_smul_iff₀ (sub_ne_zero.mpr hc)]
  apply e.injective
  change e (_ • e.symm (g x)) = f x + c • g x
  rw [map_smul, e.apply_symm_apply, sub_smul]
  change f x + (n : ℂ) • g x = 0 at hx
  rw [eq_neg_of_add_eq_zero_left hx, add_comm, sub_eq_add_neg]

variable [NumberField K] (A B : GS K) [A.IsAV] [B.IsAV]
  (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

/-- Replace coefficients one-by-one using `perturb`. -/
private lemma toIntegral (x : ℂ ⊗[ℤ] (A ⟶ B)) (f : A.VpC p →ₗ[ℂ] B.VpC p)
    (h : Bijective ⇑(f + (vpcCoeff p).act x)) :
    ∃ g : A ⟶ B, Bijective ⇑(f + g.onVpC p) := by
  induction x using TensorProduct.inductionOn generalizing f with
  | tmul c g =>
    rw [CoeffRealization.act_tmul, vpcCoeff_map] at h
    obtain ⟨n, hn⟩ := perturb _ _ _ h
    exact ⟨n • g, by rwa [onVpC_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]⟩
  | add x y hx hy =>
    rw [map_add, ← add_assoc] at h
    obtain ⟨g, hg⟩ := hy _ h
    rw [add_right_comm] at hg
    obtain ⟨g', hg'⟩ := hx _ hg
    exact ⟨g + g', by rwa [onVpC_add, ← add_assoc]⟩

lemma isogenous_iff_ρVC_equiv (full : Full A B p) :
    A.Isogenous B ↔ Nonempty (A.ρVC p ≃ᵣ B.ρVC p) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨hf.equivVpC p⟩
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := full.ab e.toIntertwiningMap
    have h : Bijective ⇑(0 + (vpcCoeff p).act x) := by
      rw [zero_add, ← vpcHom_toLinearMap, hx]
      exact e.toLinearEquiv.bijective
    obtain ⟨f, hf⟩ := toIntegral A B p x _ h
    rw [zero_add] at hf
    exact ⟨f, (isIsogeny_iff_bijective_onVpC p full f).mpr hf⟩

lemma isogenous_iff_ρVC_character (full : Full A B p) :
    A.Isogenous B ↔ (A.ρVC p).character = (B.ρVC p).character := by
  rw [isogenous_iff_ρVC_equiv _ _ _ full]
  exact ⟨fun ⟨e⟩ => Representation.char_iso e, full.sa.equiv_of_character_eq full.sb⟩

end Rigidity

variable {K : Type} [Field K] [NumberField K] (A B : GS K) [A.IsAV] [B.IsAV]

theorem large_rigidity :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ [Algebra ℚ_[p] ℂ],
      Nonempty (A.ρVC p ≃ᵣ B.ρVC p) → A.Isogenous B := by
  filter_upwards [Rigidity.large_full A B] with p h alg
  exact (Rigidity.isogenous_iff_ρVC_equiv _ _ _ h).mpr

theorem large_rigidity_character :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ [Algebra ℚ_[p] ℂ],
      (A.ρVC p).character = (B.ρVC p).character → A.Isogenous B := by
  filter_upwards [Rigidity.large_full A B] with p h alg
  exact (Rigidity.isogenous_iff_ρVC_character _ _ _ h).mpr

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
