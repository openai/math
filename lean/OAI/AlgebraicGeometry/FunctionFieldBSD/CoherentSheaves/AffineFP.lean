module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Finite presentation on affine opens
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {U : X.Opens} {M : X.Mod}

lemma isLocalization_sec_basicOpen (hU : IsAffineOpen U) (s : X.𝒪.Sec U) :
    let f := (X.secEquiv U).symm s
    letI := (X.𝒪.res (homOfLE (X.basicOpen_le f))).toAlgebra
    IsLocalization.Away s (X.𝒪.Sec (X.basicOpen f)) := by
  intro f
  let V := X.basicOpen f
  let i := homOfLE (X.basicOpen_le f)
  let := (X.𝒪.res i).toAlgebra
  apply (IsLocalization.isLocalization_iff_of_base_ringEquiv _ _ (X.secEquiv U).symm).mpr
  rw [Submonoid.map_powers]
  let := ((X.𝒪.res i).comp (X.secEquiv U).toRingHom).toAlgebra
  have := hU.isLocalization_basicOpen f
  let e : Γ(X, V) ≃ₐ[Γ(X, U)] X.𝒪.Sec V :=
    { X.secEquiv V with commutes' := X.secEquiv_res i }
  exact IsLocalization.isLocalization_of_algEquiv _ e

lemma finitePresentation_sec_free (U : X.Opens) (ι : Type) [Finite ι] :
    Module.FinitePresentation (X.𝒪.Sec U) ((X.𝒪.free ι).Sec U) :=
  Module.FinitePresentation.of_equiv <| LinearEquiv.ofBijective _
    (X.𝒪.bijective_freeSec _ (.inr inferInstance))

lemma PresOn.finitePresentation_sec {ι κ : Type} [Finite ι] [Finite κ]
    (h : M.PresOn U ι κ) (hU : IsAffineOpen U) :
    Module.FinitePresentation (X.𝒪.Sec U) (M.Sec U) := by
  have hm := h.secModels hU.affineData
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  have := finitePresentation_sec_free U ι
  have := finitePresentation_sec_free U κ
  have h1 := (X.𝒪.freeOn_free ι _).secModels (.inl hU.isCompact)
  have h2 := (X.𝒪.freeOn_free κ _).secModels (.inl hU.isCompact)
  refine Module.finitePresentation_of_surjective hg.sec
    ((hg.surjective_sec_iff hU.affineData h1 hm).mpr hs) ?_
  rw [LinearMap.exact_iff.mp ((hf.exact_sec_iff hg hU.affineData h2 h1 hm).mpr he)]
  exact Module.Finite.iff_fg.mp inferInstance

private lemma fp_patch {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]
    (s : Set R) (hs : Ideal.span s = ⊤)
    {S P : s → Type} [∀ i, CommRing (S i)] [∀ i, AddCommGroup (P i)] [∀ i, Module (S i) (P i)]
    (σ : ∀ i, R →+* S i) (f : ∀ i, E →ₛₗ[σ i] P i)
    (hl : ∀ i, letI := (σ i).toAlgebra; IsLocalization.Away (i : R) (S i))
    (hb : ∀ i, IsBC (σ i) (f i))
    (hp : ∀ i, Module.FinitePresentation (S i) (P i)) :
    Module.FinitePresentation R E := by
  let := fun i => (σ i).toAlgebra
  let := fun i => Module.compHom (P i) (σ i)
  have : ∀ i : s, IsLocalization.Away (i : R) (S i) := hl
  have : ∀ i, IsScalarTower R (S i) (P i) :=
    fun _ => .of_algebraMap_smul fun _ _ => rfl
  let g (i) : E →ₗ[R] P i := { f i with map_smul' := (f i).map_smul' }
  have : ∀ i : s, IsLocalizedModule (Submonoid.powers (i : R)) (g i) :=
    fun i => (isLocalizedModule_iff_isBaseChange _ (S i) (g i)).mpr <|
      (IsBC.iff_isBaseChange _).mp (hb i)
  exact Module.FinitePresentation.of_localizationSpan' s hs g hp

lemma finitePresentation_sec_of_fpAt (hU : IsAffineOpen U)
    (h : ∀ x ∈ U, M.FPAt x) :
    Module.FinitePresentation (X.𝒪.Sec U) (M.Sec U) := by
  have hm := (secModels_iff_qcAt hU).mpr fun x hx => (h x hx).qcAt
  let t : Set Γ(X, U) := {f | Module.FinitePresentation
    (X.𝒪.Sec (X.basicOpen f)) (M.Sec (X.basicOpen f))}
  have ht : Ideal.span t = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨ι,κ,_,_,W,hW,hp⟩ := h x hx
    obtain ⟨V,_,hx',hs⟩ := exists_affine hW
    obtain ⟨f,hf,hx⟩ := hU.exists_basicOpen_le (V := V) ⟨x,hx'⟩ hx
    have hf' : f ∈ t :=
      (hp.mono fun _ hy => hs (hf hy)).finitePresentation_sec (hU.basicOpen f)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f,hf'⟩,hx⟩
  let s := X.secEquiv U '' t
  have hs : Ideal.span s = ⊤ := by rw [← Ideal.map_span, ht, Ideal.map_top]
  let g (a : s) := (X.secEquiv U).symm a
  let i (a : s) := homOfLE (X.basicOpen_le (g a))
  refine fp_patch s hs (fun a => X.𝒪.res (i a)) (fun a => M.res (i a))
    (fun a => isLocalization_sec_basicOpen hU a)
    (fun a => hm.isBC_res (hU.basicOpen _).affineData _) ?_
  rintro ⟨_,f,hf,rfl⟩
  change (X.secEquiv U).symm (X.secEquiv U f) ∈ t
  rwa [RingEquiv.symm_apply_apply]

lemma FP.finitePresentation_sec (h : M.FP) (hU : IsAffineOpen U) :
    Module.FinitePresentation (X.𝒪.Sec U) (M.Sec U) :=
  finitePresentation_sec_of_fpAt hU (fun x _ => h x)

lemma fp_of_sec (h : M.QC) (hp : ∀ U : X.Opens, IsAffineOpen U →
    Module.FinitePresentation (X.𝒪.Sec U) (M.Sec U)) : M.FP := by
  intro x
  obtain ⟨U,hU,hx,-⟩ := exists_affine (x := x) Filter.univ_mem
  have := hp U hU
  exact (h.secModels hU).fpAt hx

end OAI.NumberTheory.Transcendence.ModSh
