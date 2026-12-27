module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tate.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny

/-!
# Tate realization of isogenies
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open scoped RepNotation

namespace BSD.Common.GS.NatHom.IsIsogeny

variable {K : Type} [Field K] {G H : GS K} {f : G ⟶ H} (hf : f.IsIsogeny)
  (p : Nat.Primes)

private lemma bijAux {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {n : ℕ} (hn : IsUnit (n : R))
    (f : V →ₗ[R] W) (g : W →ₗ[R] V)
    (h : g ∘ₗ f = n • LinearMap.id) (h' : f ∘ₗ g = n • LinearMap.id) :
    Bijective f := by
  rw [← Nat.cast_smul_eq_nsmul R] at h h'
  constructor
  · apply Injective.of_comp (f := g)
    rw [← LinearMap.coe_comp, h]
    exact hn.smul_bijective.injective
  · apply Surjective.of_comp (g := g)
    rw [← LinearMap.coe_comp, h']
    exact hn.smul_bijective.surjective

include hf

lemma injective_onTp : Injective (f.onTp p) := by
  obtain ⟨n,hn,g,h,-⟩ := hf
  intro x y hxy
  have he : n • x = n • y := by
    have := congrArg (g.onTp p) hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← onTp_comp, h, onTp_nsmul, onTp_id] at this
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p]] at he
  exact smul_right_injective _ (by exact_mod_cast hn.ne') he

open Filter in
lemma eventually_bijective_onTp : ∀ᶠ ℓ : Nat.Primes in cofinite, Bijective (f.onTp ℓ) := by
  obtain ⟨n,hn,g,h,h'⟩ := hf
  have he : Tendsto (fun ℓ : Nat.Primes => ℓ.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [he.eventually (eventually_gt_atTop n)] with ℓ hℓ
  have hu : IsUnit (n : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, ℓ.prop.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hn hℓ
  exact bijAux hu _ (g.onTp ℓ) (by rw [← onTp_comp,h,onTp_nsmul,onTp_id])
    (by rw [← onTp_comp,h',onTp_nsmul,onTp_id])

lemma bijective_onVp : Bijective (f.onVp p) := by
  obtain ⟨n,hn,g,h,h'⟩ := hf
  have hu : IsUnit (n : ℚ_[p]) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
  exact bijAux hu _ (g.onVp p) (by rw [← onVp_comp,h,onVp_nsmul,onVp_id])
    (by rw [← onVp_comp,h',onVp_nsmul,onVp_id])

def equivVp : G.ρV p ≃ᵣ H.ρV p :=
  .ofLinearEquiv (LinearEquiv.ofBijective _ (hf.bijective_onVp p)) (onVp_intertwines p f)

lemma equivVp_apply (x : G.Vp p) :
    hf.equivVp p x = f.onVp p x := rfl

variable [Algebra ℚ_[p] ℂ]

lemma bijective_onVpC : Bijective (f.onVpC p) := by
  obtain ⟨n,hn,g,h,h'⟩ := hf
  have hu : IsUnit (n : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
  exact bijAux hu _ (g.onVpC p) (by rw [← onVpC_comp,h,onVpC_nsmul,onVpC_id])
    (by rw [← onVpC_comp,h',onVpC_nsmul,onVpC_id])

def equivVpC : G.ρVC p ≃ᵣ H.ρVC p :=
  .ofLinearEquiv (LinearEquiv.ofBijective _ (hf.bijective_onVpC p)) (onVpC_intertwines p f)

lemma equivVpC_apply (x : G.VpC p) :
    hf.equivVpC p x = f.onVpC p x := rfl

end BSD.Common.GS.NatHom.IsIsogeny

end OAI.NumberTheory.BirchSwinnertonDyer
