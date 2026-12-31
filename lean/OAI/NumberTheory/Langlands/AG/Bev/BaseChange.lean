module

public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange
public import OAI.NumberTheory.Langlands.AG.FlatDefs
import OAI.NumberTheory.Langlands.AG.QC.FpqcGlue
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBCExact
import Mathlib.RingTheory.Flat.Equalizer

/-! Base change of the ideal sheaf of a center flat over the ground ring. -/

namespace OAI.NumberTheory.Langlands.AG.Bev

open Algebra.Langlands
open _root_.CategoryTheory Space QC

variable {k l : Type} [CommRing k] [CommRing l]

-- Tensor injectivity in semilinear-map notation
private lemma inj_bc
    {L M N L' M' : Type}
    [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup L'] [Module l L'] [AddCommGroup M'] [Module l M']
    [Module.Flat k N]
    (f : L →ₗ[k] M) (g : M →ₗ[k] N) (f' : L' →ₗ[l] M')
    {σ : k →+* l} {u : L →ₛₗ[σ] L'} {v : M →ₛₗ[σ] M'}
    (hu : IsBC u) (hv : IsBC v)
    (p : ∀ x, v (f x) = f' (u x)) (inj : Function.Injective f)
    (surj : Function.Surjective g) (ex : Function.Exact f g) :
    Function.Injective f' := by
  obtain ⟨alg, rfl⟩ : ∃ _ : Algebra k l, algebraMap k l = σ := ⟨σ.toAlgebra, rfl⟩
  intro x y h
  obtain ⟨x, rfl⟩ := hu.fromTensor.surjective x
  obtain ⟨y, rfl⟩ := hu.fromTensor.surjective y
  rw [← hu.fromTensor_natural hv p, ← hu.fromTensor_natural hv p] at h
  exact congrArg _ (LinearMap.lTensor_injective_of_exact_of_flat g surj f inj ex l
    (hv.fromTensor.injective h))

variable {C Z : Space k} {i : C ⟶ Z} {Q : QC Z} {m : Q ⟶ unit Z}
  {σ : k →+* l}

private def resHom {A : Type} [CommRing A] (ρ : k →+* A)
    {L M : Type} [AddCommGroup L] [AddCommGroup M] [Module A L] [Module A M]
    (f : L →ₗ[A] M) : Res ρ L →ₗ[k] Res ρ M :=
  { toFun := fun x ↦ Res.of ρ (f (Res.val x))
    map_add' := by simp
    map_smul' := fun c x ↦ by
      apply Res.ext
      simp }

set_option backward.isDefEq.respectTransparency.types false in
private lemma inj_chart [IsScheme Z] (h : Cuts i m) (hC : Flat (toPt C))
    {A : CommAlgCat.{0} k} (z : Z A) (hz : IsChart z) {A' : CommAlgCat.{0} l}
    (φ : A ⟶ restrictAlg σ A')
    (sq : IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom σ)
      (toCR φ) (CommRingCat.ofHom (algebraMap l A'))) :
    Function.Injective (m.app (Z.map φ z)) := by
  obtain ⟨D, ψ, surj, hk⟩ := exists_quotient ((imageIdeal m).val z)
  obtain ⟨x, t⟩ := h.defines.exists_sq z ψ surj hk
  have hx : IsChart x := OpenImm.base hz t.flip
  have : Module.Flat k D := by
    have s : IsPullback (𝟙 C) (toPt C ≫ (ptIso k).hom) (toPt C) (ptIso k).inv :=
      .of_horiz_isIso ⟨rfl⟩
    exact RingHom.flat_algebraMap_iff.mp (hC.charts s x hx)
  let g : Res (algebraMap k A) A →ₗ[k] D :=
    { toFun := fun a ↦ ψ (Res.val a)
      map_add' := by simp
      map_smul' := by intro c a; simp [Algebra.smul_def] }
  exact inj_bc (resHom (algebraMap k A) (m.appL z)) g
    (resHom (A := restrictAlg σ A') (algebraMap l A') (m.appL (Z.map φ z)))
    ((Q.isBC φ (rfl : Z.map φ z = _)).res sq)
    (((unit Z).isBC φ (rfl : Z.map φ z = _)).res sq)
    (fun v => (m.naturality φ rfl v).symm) (h.injective_chart hz) surj (fun a => by
      change Res.val a ∈ RingHom.ker ψ.hom ↔ _
      rw [hk]
      exact Iff.rfl)

private lemma factor {A : CommAlgCat.{0} k} {B : CommAlgCat.{0} l}
    (ψ : A ⟶ restrictAlg σ B) :
    ∃ (A' : CommAlgCat.{0} l) (φ : A ⟶ restrictAlg σ A') (g : A' ⟶ B),
      IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom σ)
        (toCR φ) (CommRingCat.ofHom (algebraMap l A')) ∧
      φ ≫ restrictMap σ g = ψ := by
  let a := CommRingCat.ofHom (algebraMap k A)
  let b := CommRingCat.ofHom σ
  suffices ∀ (P : CommRingCat.{0}) (f : _ ⟶ P) (e : _ ⟶ P), IsPushout a b f e → _
    from this _ _ _ (.of_hasPushout a b)
  intro P f e sq
  let := e.hom.toAlgebra
  let A' := CommAlgCat.of l P
  let φ : A ⟶ restrictAlg σ A' :=
    CommAlgCat.ofHom (Y := restrictAlg σ A') (show A →ₐ[k] restrictAlg σ A' from
      { f.hom with commutes' := fun c ↦ congrArg (·.hom c) sq.w })
  let d := CommRingCat.ofHom (algebraMap l B)
  have w : a ≫ toCR ψ = b ≫ d := by
    ext c; exact ψ.hom.commutes c
  let g : A' ⟶ B := CommAlgCat.ofHom { (sq.desc _ _ w).hom with
    commutes' := fun c ↦ congrArg (·.hom c) (sq.inr_desc _ _ w) }
  refine ⟨A', φ, g, sq, ?_⟩
  ext c
  exact congrArg (·.hom c) (sq.inl_desc _ _ w)

private lemma mono_local {N : QC Z} (n : Q ⟶ N)
    (h : ∀ {A} (x : Z A), ZLocal A (fun {B} φ ↦ ∃ (D : _) (z : Z D) (g : D ⟶ B),
      Function.Injective (n.app z) ∧ Z.map g z = Z.map φ x)) : Mono n := by
  constructor
  intro W a b e
  apply QC.hom_ext
  intro A x v
  apply QC.eq_of_fLocal
  apply ZLocal.fpqc
  apply (h x).mono
  rintro B φ ⟨D,z,g,hg,t⟩
  rw [← a.naturality, ← b.naturality]
  generalize W.map _ _ _ = w
  induction w using (W.isBC g t).inductionOn with
  | mem u =>
    rw [W.mapL_apply, a.naturality, b.naturality]
    exact congrArg _ (hg (congrArg (fun f : W ⟶ N => f.app z u) e))
  | add _ _ h₁ h₂ => rw [a.app_add, b.app_add, h₁, h₂]
  | smul _ _ h => rw [a.app_smul, b.app_smul, h]

public lemma Cuts.baseChange [IsScheme Z] (h : Cuts i m) (hC : Flat (toPt C)) (σ : k →+* l) :
    Cuts (i.baseChange σ) ((QC.baseChange σ).map m) := by
  refine ⟨⟨(Space.mono_iff_injective _).mpr ?_, fun x ↦ h.defines.mem x⟩, mono_local _ ?_⟩
  · intro A; exact (Space.mono_iff_injective _).mp h.defines.mono (restrictAlg σ A)
  intro A x p
  obtain ⟨s,hs,u⟩ := zar_factors_chart (show Z (restrictAlg σ A) from x) p
  refine ⟨s,hs,fun {B} φ hs' ↦ ?_⟩
  obtain ⟨D,z,hz,ψ,t⟩ := u (restrictMap σ φ) hs'
  obtain ⟨D',g,e,q,rfl⟩ := factor ψ
  exact ⟨D', Z.map g z, e, inj_chart h hC z hz g q, (Z.map_comp _ _ _).symm.trans t⟩

end OAI.NumberTheory.Langlands.AG.Bev
