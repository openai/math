module

public import OAI.NumberTheory.Langlands.HilbRep.Paired
public import OAI.NumberTheory.Langlands.HilbRepDual

/-!
# Pairing and contragredience
-/

@[expose] public section

noncomputable section

/-!
## More on pairings
-/

namespace OAI.NumberTheory.Langlands

open InnerProductSpace

lemma inner_eq_of_total {𝕜 E F V W : Type*} [RCLike 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [SeminormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    {s : Set E} {t : Set F}
    (hs : Dense (Submodule.span 𝕜 s : Set E))
    (ht : Dense (Submodule.span 𝕜 t : Set F))
    (A : E →L[𝕜] V) (B : F →L[𝕜] V) (C : E →L[𝕜] W) (D : F →L[𝕜] W)
    (h : ∀ x ∈ s, ∀ y ∈ t, ⟪A x, B y⟫_𝕜 = ⟪C x, D y⟫_𝕜)
    (x : E) (y : F) : ⟪A x, B y⟫_𝕜 = ⟪C x, D y⟫_𝕜 := by
  have h₁ (x) (hx : x ∈ s) : ⟪A x, B y⟫_𝕜 = ⟪C x, D y⟫_𝕜 := by
    have : (innerSL 𝕜 (A x)).comp B = (innerSL 𝕜 (C x)).comp D :=
      ContinuousLinearMap.ext_on ht (fun _ => h x hx _)
    exact DFunLike.congr_fun this y
  have he : (innerSL 𝕜 (B y)).comp A = (innerSL 𝕜 (D y)).comp C := by
    refine ContinuousLinearMap.ext_on hs (fun z hz => ?_)
    change ⟪B y, A z⟫_𝕜 = ⟪D y, C z⟫_𝕜
    rw [← inner_conj_symm, h₁ z hz, inner_conj_symm]
  have hx : ⟪B y, A x⟫_𝕜 = ⟪D y, C x⟫_𝕜 := DFunLike.congr_fun he x
  rw [← inner_conj_symm, hx, inner_conj_symm]

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] {π σ τ : HilbRep G}
  {e : π ≃ₗᵢ[ℂ] σ}

lemma paired_of_total {s : Set π} {t : Set σ}
    (hs : Dense (Submodule.span ℂ s : Set π))
    (ht : Dense (Submodule.span ℂ t : Set σ))
    (h : ∀ g, ∀ x ∈ s, ∀ y ∈ t,
      ⟪e (π.ρ g x), σ.ρ g y⟫_ℂ = ⟪e x, y⟫_ℂ) : π.Paired σ e :=
  let E := e.toLinearIsometry.toContinuousLinearMap
  fun g => inner_eq_of_total hs ht (E.comp (π.ρ g)) (σ.ρ g) E (.id ℂ σ) (h g)

lemma Paired.trans_intertwines (he : π.Paired σ e)
    {f : σ ≃ₗᵢ[ℂ] τ} (hf : σ.Paired τ f) :
    π.Intertwines τ (e.trans f) := by
  intro g x
  apply ext_inner_left ℂ
  intro z
  obtain ⟨y, rfl⟩ := f.surjective z
  change ⟪f y, f (e (π.ρ g x))⟫_ℂ = ⟪f y, τ.ρ g (f (e x))⟫_ℂ
  rw [hf.inner_right, f.inner_map_map, f.inner_map_map,
    ← inner_conj_symm, he.inner_left, inner_conj_symm]

lemma Paired.iso_unique (he : π.Paired σ e)
    {f : π ≃ₗᵢ[ℂ] τ} (hf : π.Paired τ f) : σ.IsIso τ :=
  (he.symm.trans_intertwines hf).isIso

end HilbRep
end OAI.NumberTheory.Langlands

/-!
## Conjugation and contragredient

Conjugation preserves isomorphisms; composed with taking the contragredient
it corresponds to Hermitian pairing.
-/

namespace OAI.NumberTheory.Langlands.HilbRep

open InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] {π σ : HilbRep G}

lemma IsIso.conj (h : π.IsIso σ) : π.conj.IsIso σ.conj := by
  obtain ⟨e, he⟩ := h
  let r := toDual ℂ π
  let s := toDual ℂ σ
  refine ⟨r.symm.trans (e.trans s), fun g x => ?_⟩
  obtain ⟨x, rfl⟩ := r.surjective x
  change s (e (r.symm _)) = σ.conj.ρ g (s (e (r.symm (r x))))
  rw [conj_ρ, r.symm_apply_apply, r.symm_apply_apply, he, conj_ρ]

lemma isIso_conj_conj (π : HilbRep G) : π.IsIso π.conj.conj :=
  ⟨(toDual ℂ π).trans (toDual ℂ π.conj), fun g x => by
    change toDual ℂ π.conj (toDual ℂ π (π.ρ g x)) =
       π.conj.conj.ρ g (toDual ℂ π.conj (toDual ℂ π x))
    rw [conj_ρ, conj_ρ]⟩

lemma Paired.conj {e : π ≃ₗᵢ[ℂ] σ} (he : π.Paired σ e) :
    π.conj.Paired σ.conj ((toDual ℂ π).symm.trans (e.trans (toDual ℂ σ))) := by
  intro g x y
  obtain ⟨x, rfl⟩ := (toDual ℂ π).surjective x
  obtain ⟨y, rfl⟩ := (toDual ℂ σ).surjective y
  rw [conj_ρ, conj_ρ]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    inner_toDual_toDual]
  rw [← inner_conj_symm, he, inner_conj_symm]

variable [IsTopologicalGroup G] [BaireSpace G]

lemma paired_conj_dual (π : HilbRep G) :
    π.conj.Paired π.dual (.refl ℂ _) := by
  intro g x y
  obtain ⟨x, rfl⟩ := (toDual ℂ π).surjective x
  change ⟪π.conj.ρ g (toDual ℂ π x), π.dual.ρ g y⟫_ℂ = ⟪toDual ℂ π x, y⟫_ℂ
  rw [conj_ρ, inner_toDual_left, inner_toDual_left, dual_ρ_apply, ρ_inv_ρ]

lemma IsIso.dual (h : π.IsIso σ) : π.dual.IsIso σ.dual := by
  obtain ⟨e, he⟩ := h.conj
  exact π.paired_conj_dual.iso_unique (σ.paired_conj_dual.pre he)

lemma Paired.conj_iso_dual {e : π ≃ₗᵢ[ℂ] σ} (h : π.Paired σ e) :
    σ.conj.IsIso π.dual :=
  h.conj.iso_unique π.paired_conj_dual

lemma isIso_dual_dual (π : HilbRep G) : π.IsIso π.dual.dual :=
  π.isIso_conj_conj.trans π.paired_conj_dual.symm.conj_iso_dual

lemma Unitary.conj_iso_dual (h : π.Unitary) : π.conj.IsIso π.dual :=
  h.paired.conj_iso_dual

end OAI.NumberTheory.Langlands.HilbRep
