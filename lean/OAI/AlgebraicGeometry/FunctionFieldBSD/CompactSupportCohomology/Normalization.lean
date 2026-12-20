module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.EtClosure

/-!
# Smooth compactification over the base curve

Finite étale covers on an open. We get smoothness by normalizing over
a perfect field. This allows disconnected covers and lifting arbitrary
endomorphisms including semilinear ones.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory Limits

universe u

variable {k : Type u} [Field k] {P U V X : Scheme.{u}}


private lemma normal_of_pieces {W : X.Opens} (hw : IsAffineOpen W)
    (h : Pieces Γ(X,W)) (x : X) (hx : x ∈ W) :
    IsDomain (X.Os x) ∧ IsIntegrallyClosed (X.Os x) := by
  obtain ⟨I, _, D, hRing, hDom, hNormal, ⟨e⟩⟩ := h
  let d : _ ⟶ Spec Γ(X,W) := sigmaSpec (fun i => .of (D i)) ≫ Spec.map e.toCommRingCatIso.hom
  obtain ⟨y,rfl⟩ := hw.range_fromSpec.ge hx
  obtain ⟨y,rfl⟩ := d.surjective y
  obtain ⟨i,y,rfl⟩ := (sigmaOpenCover _).exists_eq y
  let f := (sigmaOpenCover (fun i => Spec (.of (D i)))).f i ≫ d ≫ hw.fromSpec
  let _ : CommRing (D i) := hRing i
  have : IsDomain (D i) := hDom i
  have : IsIntegrallyClosed (D i) := hNormal i
  let z : PrimeSpectrum (D i) := y
  let u : X.Os (f y) ≃+* _ :=
    (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.trans
      (StructureSheaf.stalkIso _ z).symm.toRingEquiv
  have : IsIntegrallyClosed (Localization.AtPrime z.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ _ z.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨u.injective.isDomain u, .of_equiv u.symm⟩

variable [ConnectedSpace P]

private lemma chart (π : P ⟶ Sp k) [Smooth π]
    (f : X ⟶ P) (i : V ⟶ X) [IsIntegralHom f] [IsAffineHom i]
    [Etale (i ≫ f)] (hi : IntegralLLP i)
    {W : P.Opens} (hw : IsAffineOpen W) [Nonempty W] :
    (f.app W).hom.Finite ∧ Pieces Γ(X, f ⁻¹ᵁ W) := by
  have := π.isIntegral_of_smooth
  let a : k →+* Γ(P,W) := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ W le_top).hom
  have ha : a.Smooth :=
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of k)).inv)).comp
      (Smooth.smooth_appLE π (isAffineOpen_top _) hw le_top)
  let := a.toAlgebra
  have : Algebra.Smooth k Γ(P,W) := ha
  have := Shared.isIntegrallyClosed_of_smooth k Γ(P,W)
  have := Algebra.FiniteType.isNoetherianRing k Γ(P,W)
  refine etale_pieces _ _ (IsIntegralHom.isIntegral_app f W hw) ?_ (hi.ic_app _)
  change ((f.app W) ≫ _).hom.Etale
  rw [← Scheme.Hom.comp_app, Scheme.Hom.app_eq_appLE]
  exact Etale.etale_appLE _ hw (hw.preimage _) _

private lemma smooth [PerfectField k] (π : P ⟶ Sp k) (hπ : SmoothOfRelativeDimension 1 π)
    (f : X ⟶ P) (i : V ⟶ X) [IsIntegralHom f] [IsAffineHom i]
    [Etale i] [IsDominant i] [Etale (i ≫ f)] (hi : IntegralLLP i) :
    IsFinite f ∧ SmoothOfRelativeDimension 1 (f ≫ π) := by
  obtain ⟨_,hd⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hπ
  have : IsFinite f := by
    refine ⟨fun W hw => ?_⟩
    rcases isEmpty_or_nonempty W with h|h
    · exact .of_surjective _ fun _ => ⟨0,X.germOs_ext fun y hy => (h.false ⟨_,hy⟩).elim⟩
    exact (chart π f i hi hw).1
  have : Smooth (f ≫ π) := by
    apply Scheme.Hom.smooth_of_dim_le_one
    · exact f.dim_le_of_locallyQuasiFinite.trans (by rw [π.dim_eq_iSup_rdim]; simp [hd])
    intro x
    obtain ⟨W,hw,hx,-⟩ := exists_isAffineOpen_mem_and_subset (show f x ∈ (⊤ : P.Opens) from trivial)
    have : Nonempty W := ⟨⟨_,hx⟩⟩
    exact normal_of_pieces (hw.preimage f) (chart π f i hi hw).2 x hx
  refine ⟨‹_›, Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨‹_›, fun x =>
    i.denseRange.induction_on x
      (isClosed_eq (f ≫ π).isLocallyConstant_rdim.continuous continuous_const) ?_⟩⟩
  intro y
  have h := i.rdim_comp (f ≫ π) y
  rw [← Category.assoc, Scheme.Hom.rdim_comp, hd,
    Scheme.Hom.rdim_of_etale, i.rdim_of_etale, zero_add, zero_add] at h
  exact h.symm

omit [ConnectedSpace P] in
private lemma pb_llp (i : V ⟶ X) (v : V ⟶ U) (f : X ⟶ P) (j : U ⟶ P)
    [IsIntegralHom v] [IsSeparated f] [IsOpenImmersion j]
    [QuasiCompact i] [QuasiSeparated i]
    (h : i ≫ f = v ≫ j) (hi : IntegralLLP i) :
    IsPullback i v f j := by
  let g := pullback.lift i v h
  have : IsIntegralHom (g ≫ pullback.snd f j) := by
    unfold g; rw [pullback.lift_snd]; infer_instance
  have := IsIntegralHom.of_comp g (pullback.snd f j)
  have hg : IntegralLLP g := hi.base_change (p := pullback.fst f j) (i := 𝟙 _) <|
    .of_horiz_isIso_mono ⟨by unfold g; rw [Category.id_comp, pullback.lift_fst]⟩
  obtain ⟨w,r,s⟩ := hg.lift (show 𝟙 _ ≫ g = g ≫ 𝟙 _ by simp)
  exact .of_iso_pullback ⟨h⟩ ⟨g,w,r,s⟩ (pullback.lift_fst ..) (pullback.lift_snd ..)

/-- Smooth compactification retaining the map, via relative normalization.
The final lifting property allows arbitrary semilinear maps. Use e.g.
over a smooth complete base curve with a nonempty affine open. -/
theorem cover_model [PerfectField k]
    (π : P ⟶ Sp k) (hπ : SmoothOfRelativeDimension 1 π)
    (j : U ⟶ P) [IsOpenImmersion j] [IsAffineHom j]
    (v : V ⟶ U) [IsFinite v] [Etale v] :
    ∃ (X : Scheme.{u}) (i : V ⟶ X) (f : X ⟶ P),
      IsPullback i v f j ∧ IsDominant i ∧
      IsFinite f ∧ SmoothOfRelativeDimension 1 (f ≫ π) ∧
      IntegralLLP i := by
  let i := (v ≫ j).toNormalization
  let f := (v ≫ j).fromNormalization
  have h : i ≫ f = v ≫ j := Scheme.Hom.toNormalization_fromNormalization _
  have hi : IntegralLLP i := .toNormalization _
  have : IsAffineHom (i ≫ f) := by rw [h]; infer_instance
  have := IsAffineHom.of_comp i f
  have pb := pb_llp i v f j h hi
  have : Etale i := MorphismProperty.of_isPullback pb.flip inferInstance
  have : Etale (i ≫ f) := by rw [h]; infer_instance
  obtain ⟨hf,hs⟩ := smooth π hπ f i hi
  exact ⟨_,i,f,pb,inferInstance,hf,hs,hi⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
