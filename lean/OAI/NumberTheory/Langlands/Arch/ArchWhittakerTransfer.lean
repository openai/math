module

public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic

/-!
# Transfer under intertwiners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

variable {K : Type} [NontriviallyNormedField K] {n : ℕ} [IsMatrixLie (MGL n K)]
    {π σ : HilbRep (MGL n K)} {ψ : AddCharacter K}

lemma comp_mem_wh {T : σ.Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ σ)
    {f : π.Smooth →L[ℂ] σ.Smooth} (hf : ∀ g v, f (π.sρ g v) = σ.sρ g (f v)) :
    T.comp f ∈ wh ψ π := by
  intro u v
  change T (f _) = _
  rw [hf]
  exact hT u _

lemma comp_injective {f : π.Smooth →L[ℂ] σ.Smooth} (hd : DenseRange f) :
    Function.Injective fun T : σ.Smooth →L[ℂ] ℂ => T.comp f := by
  intro T S he
  refine ContinuousLinearMap.ext (hd.induction_on ·
    (isClosed_eq T.continuous S.continuous) ?_)
  intro x
  exact DFunLike.congr_fun he x

lemma WhUnique.transfer (h : WhUnique π) (hσ : π.SmoothTo σ) : WhUnique σ := by
  obtain ⟨f, hd, hf⟩ := hσ
  intro ψ hψ T hT ht S hS
  obtain ⟨c, hc⟩ := h ψ hψ _ (comp_mem_wh hT hf) (fun e => ht (comp_injective hd e))
    _ (comp_mem_wh hS hf)
  exact ⟨c, comp_injective hd hc⟩

lemma wh_nontrivial_of_dense (h : wh ψ σ ≠ ⊥) (hσ : π.SmoothTo σ) : wh ψ π ≠ ⊥ := by
  obtain ⟨f, hd, hf⟩ := hσ
  intro e
  apply h
  refine eq_bot_iff.mpr fun T hT => ?_
  have := comp_mem_wh hT hf
  rw [e, Submodule.mem_bot] at this
  exact comp_injective hd this

lemma Generic.transfer (h : Generic σ) (hσ : π.SmoothTo σ) : Generic π := by
  obtain ⟨ψ, hψ, h⟩ := h
  exact ⟨ψ, hψ, wh_nontrivial_of_dense h hσ⟩

lemma coeff_comp (T : σ.Smooth →L[ℂ] ℂ)
    {f : π.Smooth →L[ℂ] σ.Smooth} (hf : ∀ g v, f (π.sρ g v) = σ.sρ g (f v))
    (v : π.Smooth) :
    coeff (T.comp f) v = coeff T (f v) := by
  ext g
  rw [coeff_apply, coeff_apply, ContinuousLinearMap.comp_apply, hf]

lemma whittaker_of_surj {f : π.Smooth →L[ℂ] σ.Smooth}
    (hf : ∀ g v, f (π.sρ g v) = σ.sρ g (f v)) (hs : Function.Surjective f) :
    Whittaker ψ σ ≤ Whittaker ψ π := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨T, hT, v, rfl⟩
  obtain ⟨v,rfl⟩ := hs v
  rw [← coeff_comp T hf]
  exact coeff_mem (comp_mem_wh hT hf) v

lemma kWhittaker_of_lift {f : π.Smooth →L[ℂ] σ.Smooth}
    (hf : ∀ g v, f (π.sρ g v) = σ.sρ g (f v))
    (hs : ∀ v : σ.Smooth, σ.KFinite (MGL.maxK n K) v →
      ∃ w : π.Smooth, π.KFinite (MGL.maxK n K) w ∧ f w = v) :
    KWhittaker ψ σ ≤ KWhittaker ψ π := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨T, hT, v, hv, rfl⟩
  obtain ⟨v,hv',rfl⟩ := hs v hv
  rw [← coeff_comp T hf]
  exact coeff_mem_K (comp_mem_wh hT hf) v hv'

/-- Pullback takes nonzero Whittaker functionals to nonzero functionals. -/
def WhExact (ψ : AddCharacter K) (f : π.Smooth →L[ℂ] σ.Smooth) : Prop :=
  ∀ T ∈ wh ψ σ, T ≠ 0 → T.comp f ≠ 0

lemma whExact_of_dense {f : π.Smooth →L[ℂ] σ.Smooth} (hd : DenseRange f) :
    WhExact ψ f :=
  fun _ _ h e => h (comp_injective hd e)

end OAI.NumberTheory.Langlands.Arch
