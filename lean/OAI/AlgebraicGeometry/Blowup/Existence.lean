module

public import OAI.AlgebraicGeometry.Blowup
import OAI.AlgebraicGeometry.Blowup.AffineLift
import OAI.AlgebraicGeometry.Blowup.Gluing

/-!
# Gluing affine blowups

Use `LiftingModel` with the predicate "the extended ideal is principal". Affine
blowups supply local models. By uniqueness of models the glued morphism
restricts to the blowup on every nonempty affine open.
-/

universe u

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}

-- Abbreviation to emphasize which affine open.
private noncomputable abbrev chartInclusion (U : X.affineOpens) : Spec Γ(X, U) ⟶ X :=
  IsAffineOpen.fromSpec U.property

local instance (U : X.affineOpens) : IsOpenImmersion (chartInclusion U) :=
  U.property.isOpenImmersion_fromSpec

/-- Principality test via some affine open. We show independence of this
choice in `principalPullback_iff` by passing to a common smaller affine open; we only need
this for local test rings. -/
private def principalPullback (I : X.IdealSheafData) : LiftCondition X := fun R g =>
  ∃ (U : X.affineOpens) (φ : Γ(X, U) ⟶ R),
    Spec.map φ ≫ chartInclusion U = g ∧ ((I.ideal U).map φ.hom).IsPrincipal

section Local

variable {R : CommRingCat}

private lemma agree {U V : X.affineOpens} (h : U ≤ V)
    (φ : Γ(X, U) ⟶ R) (ψ : Γ(X, V) ⟶ R)
    (eq : Spec.map φ ≫ chartInclusion U = Spec.map ψ ≫ chartInclusion V) :
    (I.ideal U).map φ.hom = (I.ideal V).map ψ.hom := by
  let r : Γ(X, V) ⟶ Γ(X, U) := X.presheaf.map (homOfLE h).op
  have : r ≫ φ = ψ := by
    apply Spec.map_injective
    have e : Spec.map r ≫ chartInclusion V = chartInclusion U := IsAffineOpen.map_fromSpec ..
    rw [← cancel_mono (chartInclusion V), Spec.map_comp, Category.assoc, e, eq]
  rw [← I.map_ideal h, Ideal.map_map, ← this]
  rfl

variable [IsLocalRing R]

private lemma factor (g : Spec R ⟶ X) (V : X.Opens)
    (hV : g (IsLocalRing.closedPoint R) ∈ V) :
    ∃ (U : X.affineOpens) (φ : Γ(X, U) ⟶ R),
      U.val ≤ V ∧ Spec.map φ ≫ chartInclusion U = g := by
  obtain ⟨U, hU, hx, hUV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hV
  change IsAffineOpen U at hU
  obtain ⟨g', hg'⟩ := LiftingModel.factor_local g (IsAffineOpen.fromSpec hU)
    (by rw [IsAffineOpen.opensRange_fromSpec]; exact hx)
  exact ⟨⟨U, hU⟩, Spec.preimage g', hUV, by rw [Spec.map_preimage]; exact hg'⟩

private lemma lands (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    (Spec.map φ ≫ chartInclusion U) (IsLocalRing.closedPoint R) ∈ U.val := by
  have : (Spec.map φ ≫ chartInclusion U) (IsLocalRing.closedPoint R) ∈ (chartInclusion U).opensRange :=
    ⟨Spec.map φ (IsLocalRing.closedPoint R), rfl⟩
  have hr : (chartInclusion U).opensRange = U.val := IsAffineOpen.opensRange_fromSpec _
  rw [hr] at this
  exact this

private lemma principalPullback_iff (U : X.affineOpens) (φ : Γ(X, U) ⟶ R) :
    principalPullback I R (Spec.map φ ≫ chartInclusion U) ↔ ((I.ideal U).map φ.hom).IsPrincipal := by
  refine ⟨?_, fun h => ⟨U, φ, rfl, h⟩⟩
  rintro ⟨V, ψ, eq, hp⟩
  obtain ⟨W, χ, hW, e⟩ := factor (Spec.map φ ≫ chartInclusion U) (U.val ⊓ V.val)
    ⟨lands .., eq ▸ lands V ψ⟩
  rw [← agree (le_inf_iff.mp hW).1 χ φ e, agree (le_inf_iff.mp hW).2 χ ψ (e.trans eq.symm)]
  exact hp

private lemma principalPullback_of_mem (g : Spec R ⟶ X)
    (h : g (IsLocalRing.closedPoint R) ∈ I.support.compl) : principalPullback I R g := by
  obtain ⟨U, φ, hU, eq⟩ := factor g _ h
  have he : I.ideal U = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    refine (Set.image_eq_empty (f := chartInclusion U)).mp ?_
    refine ((IsAffineOpen.fromSpec_image_zeroLocus U.property _).trans
      (I.coe_support_inter U).symm).trans ?_
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hU hx.2 hx.1
  refine ⟨U, φ, eq, ?_⟩
  rw [he, Ideal.map_top]
  infer_instance

end Local

private lemma dominant_spec_iff {A B : CommRingCat} [IsDomain A] (φ : A ⟶ B) :
    IsDominant (Spec.map φ) ↔ Function.Injective φ.hom := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap φ.hom) ↔ _
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero,
    nonpos_iff_eq_zero, RingHom.injective_iff_ker_eq_bot]
  rfl

variable [IsIntegral X]

private lemma dense_compl (hI : I ≠ ⊥) : Dense (I.support.compl : Set X) := by
  have hs : I.support ≠ ⊤ := mt Scheme.IdealSheafData.support_eq_top_iff.mp hI
  have hs' : (I.support : Set X) ≠ Set.univ := fun h => hs (SetLike.ext' h)
  exact I.support.compl.isOpen.dense (Set.nonempty_compl.mpr hs')

private lemma ideal_ne (hI : I ≠ ⊥) (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    I.ideal U ≠ ⊥ := by
  obtain ⟨x, hxU, hx⟩ := (dense_compl hI).inter_open_nonempty U.val U.val.isOpen hU
  intro he
  apply hx
  apply (Scheme.IdealSheafData.mem_support_iff_of_mem hxU).mpr
  simp [he]

private lemma dominant_chartInclusion (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    IsDominant (chartInclusion U) := by
  rw [isDominant_iff, DenseRange]
  have hr : Set.range (chartInclusion U) = (U.val : Set X) := IsAffineOpen.range_fromSpec _
  rw [hr]
  exact U.val.isOpen.dense hU

/-- Each affine blowup is indeed a model. -/
private lemma affine_model [IsLocallyNoetherian X]
    (hI : I ≠ ⊥) (U : X.affineOpens) (hU : (U.val : Set X).Nonempty) :
    LiftingModel ((principalPullback I).restrict (chartInclusion U)) (affineBlowupToSpec (I.ideal U)) := by
  have : Nonempty U.val := hU.to_subtype
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U.val
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨up, hint, hd, hp⟩ := affine_lifting_and_properness _ (ideal_ne hI U hU)
  refine ⟨hint, hd, hp, ?_⟩
  intro R _ _ g hg
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage g⟩
  change UniqueLiftWhen _ _ (principalPullback I R (Spec.map φ ≫ chartInclusion U))
  rw [principalPullback_iff]
  exact up φ.hom ((dominant_spec_iff φ).mp hg)

private lemma localLiftCriterion (h : LiftingModel (principalPullback I) f) : LocalLiftCriterion I f := by
  intro U hU R _ _ _ g hg
  have : Nonempty U.val := hU.to_subtype
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U.val
  let φ := CommRingCat.ofHom g
  have : IsDominant (Spec.map φ) := (dominant_spec_iff φ).mpr hg
  have := dominant_chartInclusion U hU
  have hl := h.lifts (Spec.map φ ≫ chartInclusion U)
  rw [principalPullback_iff] at hl
  exact hl

/-- Off the center, compare with the identity model. -/
private lemma iso_away (hI : I ≠ ⊥) (h : LiftingModel (principalPullback I) f) :
    IsIso (f ∣_ I.support.compl) := by
  let V : X.Opens := I.support.compl
  have : Nonempty V.toScheme := (dense_compl hI).nonempty.to_subtype
  have := dominant_of_open V.ι
  have m : LiftingModel ((principalPullback I).restrict V.ι) (𝟙 V.toScheme) := by
    refine ⟨isIntegral_of_isOpenImmersion V.ι, inferInstance, inferInstance, ?_⟩
    intro R _ _ g _
    refine ⟨⟨fun _ => ?_, fun _ => ⟨g, Category.comp_id g⟩⟩,
      fun ha hb => (cancel_mono _).mp (ha.trans hb.symm)⟩
    apply principalPullback_of_mem
    exact (g _).property
  obtain ⟨e, he⟩ := (h.restrict (isPullback_morphismRestrict f V).flip).exists_iso m
  rw [Category.comp_id] at he
  change IsIso (f ∣_ V)
  rw [← he]
  infer_instance

/-- A nonzero ideal on an integral locally noetherian scheme has a proper
blowup satisfying the local lifting criterion. -/
public theorem exists_blowup [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsProperModel I f := by
  obtain ⟨Y, f, h⟩ := LiftingModel.glue_affine fun U hU => ⟨_, _, affine_model hI U hU⟩
  have := h.integral
  have := h.dominant
  refine ⟨Y, f, ?_, localLiftCriterion h, h.integral, h.dominant, h.proper,
    dense_compl hI, ?_, iso_away hI h⟩
  · intro U hU
    have := dominant_chartInclusion U hU
    have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
    exact h.exists_isPullback (affine_model hI U hU)
  · apply (f ⁻¹ᵁ I.support.compl).isOpen.dense
    exact f.denseRange.exists_mem_open I.support.compl.isOpen (dense_compl hI).nonempty

end OAI.AlgebraicGeometry.Blowup
