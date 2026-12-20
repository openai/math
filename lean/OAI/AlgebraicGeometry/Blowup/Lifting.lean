module

public import OAI.AlgebraicGeometry.Blowup.UniversalProperty

/-!
# Lifting and base change for blowups

The universal property defines lifts, identifies any two blowups of the
same ideal and is preserved under flat base change. The blowup restricts
to an isomorphism off the center, and the preimage of this open is
schematically dense. These facts give criteria for dominance and integrality
without any Noetherian hypothesis.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y X' Y' T : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}

namespace HasUniversalProperty

/-- The unique lift of a morphism along which the ideal becomes Cartier. -/
def lift (hf : HasUniversalProperty I f) (g : T ⟶ X) (hg : IdealSheaf.IsCartier (I.comap g)) : T ⟶ Y :=
  (hf.universal g hg).exists.choose

@[reassoc]
lemma lift_fac (hf : HasUniversalProperty I f) (g : T ⟶ X) (hg : IdealSheaf.IsCartier (I.comap g)) :
    hf.lift g hg ≫ f = g :=
  (hf.universal g hg).exists.choose_spec

lemma lift_unique (hf : HasUniversalProperty I f) (g : T ⟶ X) (hg : IdealSheaf.IsCartier (I.comap g)) {a b : T ⟶ Y}
    (ha : a ≫ f = g) (hb : b ≫ f = g) : a = b :=
  (hf.universal g hg).unique ha hb

lemma hom_ext (hf : HasUniversalProperty I f) {a b : T ⟶ Y}
    (ha : IdealSheaf.IsCartier (I.comap (a ≫ f))) (eq : a ≫ f = b ≫ f) : a = b :=
  hf.lift_unique _ ha rfl eq.symm

section Iso

variable {g : T ⟶ X}

/-- Uniqueness up to canonical isomorphism. -/
def iso (hf : HasUniversalProperty I f) (hg : HasUniversalProperty I g) : Y ≅ T where
  hom := hg.lift f hf.isCartier
  inv := hf.lift g hg.isCartier
  hom_inv_id := hf.lift_unique f hf.isCartier
    (by rw [Category.assoc, lift_fac, lift_fac]) (Category.id_comp f)
  inv_hom_id := hg.lift_unique g hg.isCartier
    (by rw [Category.assoc, lift_fac, lift_fac]) (Category.id_comp g)

@[reassoc]
lemma iso_hom_fac (hf : HasUniversalProperty I f) (hg : HasUniversalProperty I g) :
    (hf.iso hg).hom ≫ g = f :=
  hg.lift_fac _ hf.isCartier

@[reassoc]
lemma iso_inv_fac (hf : HasUniversalProperty I f) (hg : HasUniversalProperty I g) :
    (hf.iso hg).inv ≫ f = g :=
  hf.lift_fac _ hg.isCartier

lemma isIso_of_comp_eq (hf : HasUniversalProperty I f) (hg : HasUniversalProperty I g) {a : Y ⟶ T}
    (ha : a ≫ g = f) : IsIso a := by
  rw [hg.lift_unique f hf.isCartier ha (hf.iso_hom_fac hg)]
  infer_instance

end Iso

section BaseChange

variable {f' : Y' ⟶ X'} {g : X' ⟶ X} {g' : Y' ⟶ Y}

/-- The map of blowups induced by any map of bases. -/
def map (hf : HasUniversalProperty I f) (g : X' ⟶ X) (hf' : HasUniversalProperty (I.comap g) f') : Y' ⟶ Y :=
  hf.lift (f' ≫ g) (by rw [comap_comp]; exact hf'.isCartier)

@[reassoc]
lemma map_fac (hf : HasUniversalProperty I f) (g : X' ⟶ X) (hf' : HasUniversalProperty (I.comap g) f') :
    hf.map g hf' ≫ f = f' ≫ g :=
  hf.lift_fac ..

lemma eq_map (hf : HasUniversalProperty I f) (hf' : HasUniversalProperty (I.comap g) f') (eq : g' ≫ f = f' ≫ g) :
    g' = hf.map g hf' :=
  hf.lift_unique _ (by rw [comap_comp]; exact hf'.isCartier) eq (hf.map_fac ..)

/-- An arbitrary base change of a blowup is a blowup provided that the
exceptional divisor pulls back to a Cartier divisor. -/
lemma baseChange_of_isCartier (hf : HasUniversalProperty I f) (sq : IsPullback g' f' f g)
    (h : IdealSheaf.IsCartier ((I.comap f).comap g')) : HasUniversalProperty (I.comap g) f' := by
  refine ⟨by rw [← comap_comp, ← sq.w, comap_comp]; exact h, ?_⟩
  intro T p hp
  have hp' : IdealSheaf.IsCartier (I.comap (p ≫ g)) := by rwa [comap_comp]
  obtain ⟨a, ha, -⟩ := hf.universal _ hp'
  obtain ⟨a', -, ha'⟩ := sq.exists_lift a p ha
  refine ⟨a', ha', ?_⟩
  intro b hb
  apply sq.hom_ext _ (Eq.trans hb ha'.symm)
  change b ≫ f' = p at hb
  exact hf.lift_unique _ hp'
    (by rw [Category.assoc, sq.w, ← Category.assoc, hb])
    (by rw [Category.assoc, sq.w, ← Category.assoc, ha'])

/-- Stability of blowups under flat base change. -/
lemma baseChange (hf : HasUniversalProperty I f) (sq : IsPullback g' f' f g) [Flat g] :
    HasUniversalProperty (I.comap g) f' := by
  have : Flat g' := MorphismProperty.of_isPullback sq.flip inferInstance
  exact hf.baseChange_of_isCartier sq (hf.isCartier.comap _)

lemma pullback_snd (hf : HasUniversalProperty I f) (g : X' ⟶ X) [Flat g] :
    HasUniversalProperty (I.comap g) (pullback.snd f g) :=
  hf.baseChange (.of_hasPullback ..)

lemma pullback_fst (hf : HasUniversalProperty I f) (g : X' ⟶ X) [Flat g] :
    HasUniversalProperty (I.comap g) (pullback.fst g f) :=
  hf.baseChange (IsPullback.of_hasPullback g f).flip

lemma restrict (hf : HasUniversalProperty I f) (U : X.Opens) :
    HasUniversalProperty (I.comap U.ι) (f ∣_ U) :=
  hf.baseChange (isPullback_morphismRestrict f U).flip

/-- A map of blowups covering a flat morphism is Cartesian. -/
lemma isPullback (hf : HasUniversalProperty I f) (hf' : HasUniversalProperty (I.comap g) f')
    (eq : g' ≫ f = f' ≫ g) [Flat g] :
    IsPullback g' f' f g := by
  have : IsIso (pullback.lift g' f' eq) :=
    hf'.isIso_of_comp_eq (hf.pullback_snd g) (pullback.lift_snd ..)
  exact .of_iso_pullback ⟨eq⟩ (asIso <| pullback.lift g' f' eq)
    (pullback.lift_fst _ _ eq) (pullback.lift_snd _ _ eq)

lemma isPullback_map (hf : HasUniversalProperty I f) (g : X' ⟶ X) (hf' : HasUniversalProperty (I.comap g) f') [Flat g] :
    IsPullback (hf.map g hf') f' f g :=
  hf.isPullback hf' (hf.map_fac ..)

lemma exists_isPullback (hf : HasUniversalProperty I f) (hf' : HasUniversalProperty (I.comap g) f') [Flat g] :
    ∃ g', IsPullback g' f' f g :=
  ⟨_, hf.isPullback_map _ hf'⟩

end BaseChange

/-- Transport along an isomorphism. -/
lemma of_iso (hf : HasUniversalProperty I f) (a : T ⟶ Y) [IsIso a] {g : T ⟶ X}
    (eq : a ≫ f = g) : HasUniversalProperty I g := by
  have sq : IsPullback a g f (𝟙 X) := .of_horiz_isIso ⟨by rw [eq, Category.comp_id]⟩
  simpa only [comap_id] using hf.baseChange sq

lemma comp_iso (hf : HasUniversalProperty I f) (a : T ⟶ Y) [IsIso a] :
    HasUniversalProperty I (a ≫ f) :=
  hf.of_iso _ rfl

end HasUniversalProperty

lemma HasUniversalProperty.identity
    (h : IdealSheaf.IsCartier I) : HasUniversalProperty I (𝟙 X) where
  isCartier := by rwa [comap_id]
  universal g _ := ⟨g, Category.comp_id g, fun a ha => (Category.comp_id a).symm.trans ha⟩

lemma HasUniversalProperty.of_isIso
    (h : IdealSheaf.IsCartier I) (f : Y ⟶ X) [IsIso f] : HasUniversalProperty I f :=
  (HasUniversalProperty.identity h).of_iso f (Category.comp_id f)

lemma HasUniversalProperty.isIso (hf : HasUniversalProperty I f) (h : IdealSheaf.IsCartier I) : IsIso f :=
  hf.isIso_of_comp_eq (HasUniversalProperty.identity h) (Category.comp_id f)

lemma HasUniversalProperty.isIso_iff (hf : HasUniversalProperty I f) : IsIso f ↔ IdealSheaf.IsCartier I := by
  refine ⟨fun _ => ?_, hf.isIso⟩
  have := hf.isCartier.comap (inv f)
  rwa [← comap_comp, IsIso.inv_hom_id, comap_id] at this

lemma hasUniversalProperty_top_iff : HasUniversalProperty ⊤ f ↔ IsIso f :=
  ⟨fun h => h.isIso IdealSheaf.isCartier_top, fun _ => HasUniversalProperty.of_isIso IdealSheaf.isCartier_top _⟩

lemma HasUniversalProperty.isIso_restrict (hf : HasUniversalProperty I f) {U : X.Opens} (h : U ≤ I.support.compl) :
    IsIso (f ∣_ U) := by
  apply (hf.restrict U).isIso
  have he : I.comap U.ι = ⊤ := by
    rw [← support_eq_bot_iff, support_comap]
    exact bot_unique fun x hx => h x.property hx
  rw [he]
  exact IdealSheaf.isCartier_top

/-- A blowup is an isomorphism off its center. -/
lemma HasUniversalProperty.isIso_away (hf : HasUniversalProperty I f) : IsIso (f ∣_ I.support.compl) :=
  hf.isIso_restrict le_rfl

/-! ## Density of the complement of the exceptional divisor -/

namespace HasUniversalProperty

private lemma support_compl_eq : (I.comap f).support.compl = f ⁻¹ᵁ I.support.compl := by
  rw [support_comap]
  rfl

lemma dense_away (hf : HasUniversalProperty I f) : Dense ((f ⁻¹ᵁ I.support.compl) : Set Y) := by
  rw [← support_compl_eq]
  exact hf.isCartier.dense

lemma isSchemeTheoreticallyDominant_away (hf : HasUniversalProperty I f) :
    IsSchemeTheoreticallyDominant (f ⁻¹ᵁ I.support.compl).ι := by
  rw [← support_compl_eq]
  exact hf.isCartier.isSchemeTheoreticallyDominant

lemma quasiCompact_away (hf : HasUniversalProperty I f) :
    QuasiCompact (f ⁻¹ᵁ I.support.compl).ι := by
  rw [← support_compl_eq]
  exact hf.isCartier.quasiCompact

lemma isOpenImmersion_away (hf : HasUniversalProperty I f) :
    IsOpenImmersion ((f ⁻¹ᵁ I.support.compl).ι ≫ f) := by
  have := hf.isIso_away
  rw [← (isPullback_morphismRestrict ..).w]
  infer_instance

lemma isDominant (hf : HasUniversalProperty I f) (h : Dense (I.support.compl : Set X)) :
    IsDominant f := by
  have := Opens.isDominant_ι h
  have := hf.isIso_away
  have : IsDominant ((f ⁻¹ᵁ I.support.compl).ι ≫ f) := by
    rw [← (isPullback_morphismRestrict ..).w]
    infer_instance
  exact IsDominant.of_comp (f ⁻¹ᵁ I.support.compl).ι _

private lemma std_of_comp (a : T ⟶ Y) (b : Y ⟶ X) [IsSchemeTheoreticallyDominant (a ≫ b)] :
    IsSchemeTheoreticallyDominant b := by
  rw [isSchemeTheoreticallyDominant_iff, ← le_bot_iff, ← (a ≫ b).ker_eq_bot, Scheme.Hom.ker_comp,
    ← map_bot]
  exact map_mono _ bot_le

lemma isSchemeTheoreticallyDominant (hf : HasUniversalProperty I f)
    [IsSchemeTheoreticallyDominant (Scheme.Opens.ι I.support.compl)] :
    IsSchemeTheoreticallyDominant f := by
  have := hf.isIso_away
  have : IsSchemeTheoreticallyDominant ((f ⁻¹ᵁ I.support.compl).ι ≫ f) := by
    rw [← (isPullback_morphismRestrict ..).w]
    infer_instance
  exact std_of_comp (f ⁻¹ᵁ I.support.compl).ι _

/-- The preimage of any dense set is dense. -/
lemma dense_preimage (hf : HasUniversalProperty I f) {s : Set X} (h : Dense s) :
    Dense (f ⁻¹' s) := by
  let i := (f ⁻¹ᵁ I.support.compl).ι
  have : IsDominant i := Opens.isDominant_ι hf.dense_away
  have : IsOpenImmersion (i ≫ f) := hf.isOpenImmersion_away
  exact i.denseRange.dense_of_mapsTo i.continuous
    (h.preimage (i ≫ f).isOpenEmbedding.isOpenMap) (fun _ h => h)

lemma dense_preimage_open (hf : HasUniversalProperty I f) {U : X.Opens} (h : Dense (U : Set X)) :
    Dense ((f ⁻¹ᵁ U) : Set Y) :=
  hf.dense_preimage h

/-- Blowup base change preserves quasi-compact schematically dominant morphisms. -/
lemma dominant_base_change (hf : HasUniversalProperty I f)
    {f' : Y' ⟶ X'} {g : X' ⟶ X} {g' : Y' ⟶ Y}
    [IsSchemeTheoreticallyDominant g] [QuasiCompact g]
    (sq : IsPullback g' f' f g) :
    IsSchemeTheoreticallyDominant g' := by
  let i := (f ⁻¹ᵁ I.support.compl).ι
  have : IsSchemeTheoreticallyDominant i := hf.isSchemeTheoreticallyDominant_away
  have : IsOpenImmersion (i ≫ f) := hf.isOpenImmersion_away
  let p := pullback.fst g (i ≫ f)
  let q := pullback.snd g (i ≫ f)
  obtain ⟨a, ha, -⟩ := sq.exists_lift (q ≫ i) p
    (by rw [Category.assoc]; exact (pullback.condition).symm)
  have : IsSchemeTheoreticallyDominant (a ≫ g') := by rw [ha]; unfold q; infer_instance
  exact std_of_comp a g'

lemma isSchemeTheoreticallyDominant_preimage (hf : HasUniversalProperty I f) (U : X.Opens)
    [IsSchemeTheoreticallyDominant U.ι] [QuasiCompact U.ι] :
    IsSchemeTheoreticallyDominant (f ⁻¹ᵁ U).ι :=
  hf.dominant_base_change (isPullback_morphismRestrict f U).flip

/-- Pullback along a blowup preserves effective Cartier divisors. -/
lemma isCartier_comap (hf : HasUniversalProperty I f) {J : X.IdealSheafData} (h : IdealSheaf.IsCartier J) :
    IdealSheaf.IsCartier (J.comap f) := by
  rw [h.comap_iff, support_compl_eq]
  have := h.isSchemeTheoreticallyDominant
  have := h.quasiCompact
  exact hf.isSchemeTheoreticallyDominant_preimage _

lemma isReduced (hf : HasUniversalProperty I f) [IsReduced X] : IsReduced Y := by
  have := hf.isOpenImmersion_away
  have := hf.isSchemeTheoreticallyDominant_away
  have := hf.quasiCompact_away
  have := isReduced_of_isOpenImmersion ((f ⁻¹ᵁ I.support.compl).ι ≫ f)
  exact IsSchemeTheoreticallyDominant.isReduced (f ⁻¹ᵁ I.support.compl).ι

lemma isIntegral (hf : HasUniversalProperty I f) [IsIntegral X] (h : Dense (I.support.compl : Set X)) :
    IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, hf.isReduced⟩
  let V := f ⁻¹ᵁ I.support.compl
  have := hf.isDominant h
  have : Nonempty Y := f.denseRange.nonempty
  have hd : Dense (V : Set Y) := hf.dense_away
  have : IsOpenImmersion (V.ι ≫ f) := hf.isOpenImmersion_away
  have : Nonempty V.toScheme := hd.nonempty.to_subtype
  have := isIntegral_of_isOpenImmersion (V.ι ≫ f)
  have : IrreducibleSpace (V : Set Y) := inferInstanceAs (IrreducibleSpace V.toScheme)
  rw [irreducibleSpace_def]
  change IsIrreducible Set.univ
  rw [← hd.closure_eq, isIrreducible_iff_closure]
  exact IsIrreducible.of_subtype

end HasUniversalProperty
end OAI.AlgebraicGeometry.Blowup
