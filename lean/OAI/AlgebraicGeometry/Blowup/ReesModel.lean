module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import OAI.AlgebraicGeometry.IdealSheaf.Spec
public import OAI.AlgebraicGeometry.Blowup
public import OAI.AlgebraicGeometry.Blowup.Lifting
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import OAI.AlgebraicGeometry.Blowup.ReesAtlas

/-!
# The universal property of the Rees blowup

The affine Rees atlas gives a unique lift of every morphism making the
center Cartier. These affine models glue over an arbitrary scheme.

* `hasUniversalProperty_projection` gives the universal property of the chosen blowup.
* `HasUniversalProperty.isProper` proves properness over a locally Noetherian base.
* `HasUniversalProperty.of_fpqc` gives faithfully flat quasi-compact descent.
* `hasUniversalProperty_iff_isBlowup` characterizes the affine-local Rees
  construction by its universal property without hypotheses on the base or center.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y X' Y' T : Scheme.{u}} {I : X.IdealSheafData} {f : Y ⟶ X}

namespace HasUniversalProperty

/-- Unique lifts on an open cover that remain unique after restriction glue uniquely. -/
lemma existsUnique_lift_of_openCover (f : Y ⟶ X) (g : T ⟶ X) (𝒰 : T.OpenCover)
    (h : ∀ i {S : Scheme.{u}} (j : S ⟶ 𝒰.X i) [IsOpenImmersion j],
      ∃! a : S ⟶ Y, a ≫ f = j ≫ 𝒰.f i ≫ g) :
    ∃! a : T ⟶ Y, a ≫ f = g := by
  have h' (i) : ∃! a : 𝒰.X i ⟶ Y, a ≫ f = 𝒰.f i ≫ g := by
    simpa only [Category.id_comp] using h i (𝟙 _)
  choose a ha using fun i => (h' i).exists
  have compat (i j) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ a i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ a j := by
    apply (h i (pullback.fst _ _)).unique
    · rw [Category.assoc, ha]
    · rw [Category.assoc, ha, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms a compat, ?_, ?_⟩
  · apply 𝒰.hom_ext
    intro i
    rw [← Category.assoc, 𝒰.ι_glueMorphisms, ha]
  · intro b hb
    change b ≫ f = g at hb
    apply 𝒰.hom_ext
    intro i
    rw [𝒰.ι_glueMorphisms]
    apply (h' i).unique _ (ha i)
    rw [Category.assoc, hb]

private lemma existsUnique_lift_of_baseChange
    {i : X' ⟶ X} (hi : HasUniversalProperty (I.comap i) (pullback.snd f i))
    (g : T ⟶ X) (hg : IdealSheaf.IsCartier (I.comap g)) (a : T ⟶ X') (eq : a ≫ i = g) :
    ∃! b : T ⟶ Y, b ≫ f = g := by
  subst g
  rw [comap_comp] at hg
  obtain ⟨c, hc, -⟩ := hi.universal a hg
  change c ≫ pullback.snd f i = a at hc
  refine ⟨c ≫ pullback.fst f i,
    by dsimp only; rw [Category.assoc, pullback.condition, ← Category.assoc, hc], ?_⟩
  intro b hb
  change b ≫ f = a ≫ i at hb
  rw [← hi.lift_unique a hg (pullback.lift_snd b a hb) hc, pullback.lift_fst]

/-- Being a blowup may be checked locally on the base. -/
lemma of_openCover (𝒰 : X.OpenCover)
    (h : ∀ i, HasUniversalProperty (I.comap (𝒰.f i)) (pullback.snd f (𝒰.f i))) :
    HasUniversalProperty I f := by
  constructor
  · apply (IdealSheaf.isCartier_iff_of_openCover (𝒰.pullback₁ f)).mpr
    intro i
    change IdealSheaf.IsCartier ((I.comap f).comap (pullback.fst f (𝒰.f i)))
    rw [← comap_comp, pullback.condition, comap_comp]
    exact (h i).isCartier
  · intro T g hg
    apply existsUnique_lift_of_openCover _ _ (𝒰.pullback₁ g)
    intro i S j _
    apply existsUnique_lift_of_baseChange (h i) _ _ (j ≫ pullback.snd g (𝒰.f i))
    · erw [Category.assoc]
      exact congrArg (fun k => j ≫ k) (pullback.condition (f := g) (g := 𝒰.f i)).symm
    · rw [comap_comp, comap_comp]
      exact (hg.comap _).comap _

section Directed

variable (𝒰 : X.OpenCover) [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀]
  [Quiver.IsThin 𝒰.I₀]

private lemma of_gluing (d : 𝒰.RelativeGluingData)
    (h : ∀ i, HasUniversalProperty (I.comap (𝒰.f i)) (d.natTrans.app i)) :
    HasUniversalProperty I d.toBase := by
  refine of_openCover 𝒰 fun i => ?_
  have sq := (d.isPullback_natTrans_ι_toBase i).flip
  have := sq.isoPullback.isIso_inv
  exact (h i).of_iso sq.isoPullback.inv sq.isoPullback_inv_snd

/-- Existence of a blowup from existence over each member of a
locally directed cover. -/
lemma exists_of_locallyDirected
    (h : ∀ i, ∃ (Y : Scheme.{u}) (f : Y ⟶ 𝒰.X i), HasUniversalProperty (I.comap (𝒰.f i)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), HasUniversalProperty I f := by
  choose Y f hf using h
  -- Obtain transition morphisms using flat base change and uniqueness.
  have hbase (i j) (a : i ⟶ j) :
      HasUniversalProperty ((I.comap (𝒰.f j)).comap (𝒰.trans a)) (f i) := by
    rw [← comap_comp, 𝒰.trans_map]
    exact hf i
  have hex (i j) (a : i ⟶ j) : ∃ b, IsPullback b (f i) (f j) (𝒰.trans a) :=
    (hf j).exists_isPullback (hbase i j a)
  choose b hb using hex
  -- The gluing compatibilities are automatic.
  have hc (i j) (a : i ⟶ j) : IdealSheaf.IsCartier ((I.comap (𝒰.f j)).comap (f i ≫ 𝒰.trans a)) := by
    rw [comap_comp]
    exact (hbase i j a).isCartier
  let F : 𝒰.I₀ ⥤ Scheme.{u} := {
    obj := Y
    map := fun {i j} => b i j
    map_id i := by
      apply (hf i).lift_unique _ (hc i i _) (hb i i _).w
      rw [Category.id_comp, 𝒰.trans_id, Category.comp_id]
    map_comp {i j k} a a' := by
      apply (hf k).lift_unique _ (hc i k _) (hb i k _).w
      rw [𝒰.trans_comp]
      exact ((hb i j a).paste_horiz (hb j k a')).w
  }
  let d : 𝒰.RelativeGluingData := {
    functor := F
    natTrans := {
      app := f
      naturality i j a := (hb i j a).w
    }
    equifibered := fun {i j} a => hb i j a
  }
  exact ⟨_, _, of_gluing 𝒰 d hf⟩

end Directed

end HasUniversalProperty

/-! ## The affine Rees blowup -/

section Affine

variable {R : CommRingCat.{u}} {I : (Spec R).IdealSheafData}

lemma isCartier_iff_of_specEquiv_eq_span {a : R} (h : IdealSheaf.specEquiv I = Ideal.span {a}) :
    IdealSheaf.IsCartier I ↔ IsRegular a := by
  let e := Scheme.ΓSpecIso R
  let U : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have eq : I.ideal U = Ideal.span {e.inv.hom a} := by
    have he : (IdealSheaf.specEquiv I).map e.inv.hom = I.ideal U := by
      rw [IdealSheaf.specEquiv_apply, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
        CommRingCat.hom_id, Ideal.map_id]
    rw [← he, h, Ideal.map_span, Set.image_singleton]
  rw [isRegular_iff_mem_nonZeroDivisors]
  constructor
  · intro hI
    have ha := RingTheory.FlatIdeal.map_mem_nonZeroDivisors
      (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.hom))
      (hI.mem_nonZeroDivisors eq)
    have : e.hom.hom (e.inv.hom a) = a := ConcreteCategory.congr_hom e.inv_hom_id a
    exact this ▸ ha
  · exact fun ha _ => ⟨U, trivial, _, RingTheory.FlatIdeal.map_mem_nonZeroDivisors
      (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)) ha, eq⟩

private lemma of_atlas {Y : Scheme} {f : Y ⟶ Spec R}
    (T : AffineAtlas (IdealSheaf.specEquiv I) f) : HasUniversalProperty I f where
  isCartier := by
    intro y
    obtain ⟨a, x, rfl⟩ := T.cover y
    apply (IdealSheaf.isCartierAt_comap_of_isOpenImmersion _).mp
    rw [← comap_comp, T.over]
    have h := isBlowupChart a.property
    apply IdealSheaf.IsCartier.isCartierAt
    refine (isCartier_iff_of_specEquiv_eq_span ?_).mpr h.regular
    rw [IdealSheaf.specEquiv_comap_SpecMap]
    exact h.map_eq_span
  universal := by
    intro X g hg
    apply T.lift
    intro x
    obtain ⟨U, hx, d, hd, he⟩ := hg x
    refine ⟨_, U.property.fromSpec, Spec.preimage (U.property.fromSpec ≫ g), d,
      U.property.isOpenImmersion_fromSpec, ?_, (Spec.map_preimage _).symm,
      isRegular_iff_mem_nonZeroDivisors.mpr hd, ?_⟩
    · erw [IsAffineOpen.range_fromSpec]; exact hx
    · rw [← IdealSheaf.specEquiv_comap_SpecMap, Spec.map_preimage, comap_comp,
        IdealSheaf.specEquiv_comap_fromSpec, he]

/-- The structural morphism from the Rees Proj satisfies the universal property. -/
theorem hasUniversalProperty_affineBlowupToSpec (I : (Spec R).IdealSheafData) :
    HasUniversalProperty I (affineBlowupToSpec (IdealSheaf.specEquiv I)) :=
  of_atlas (affineAtlas _)

theorem exists_universal_blowup_spec (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme) (f : Y ⟶ Spec R), HasUniversalProperty I f :=
  ⟨_, _, hasUniversalProperty_affineBlowupToSpec I⟩

end Affine

/-! ## Properness -/

namespace HasUniversalProperty

private lemma proper_spec {R : CommRingCat.{u}} {Y : Scheme} {I : (Spec R).IdealSheafData}
    {f : Y ⟶ Spec R} (hf : HasUniversalProperty I f) (hn : IsLocallyNoetherian (Spec R)) :
    IsProper f := by
  have := isLocallyNoetherian_Spec.mp hn
  rw [← hf.iso_hom_fac (hasUniversalProperty_affineBlowupToSpec I)]
  infer_instance

theorem isProper (hf : HasUniversalProperty I f) [IsLocallyNoetherian X] : IsProper f := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover X.affineCover).mpr fun i => ?_
  have h := hf.pullback_snd (X.affineCover.f i)
  have hn := isLocallyNoetherian_of_isOpenImmersion (X.affineCover.f i)
  exact proper_spec h hn

theorem isLocallyNoetherian (hf : HasUniversalProperty I f) [IsLocallyNoetherian X] :
    IsLocallyNoetherian Y := by
  have := hf.isProper
  exact LocallyOfFiniteType.isLocallyNoetherian f

theorem isNoetherian (hf : HasUniversalProperty I f) [IsNoetherian X] : IsNoetherian Y := by
  have := hf.isProper
  rw [AlgebraicGeometry.isNoetherian_iff]
  exact ⟨hf.isLocallyNoetherian, QuasiCompact.compactSpace_of_compactSpace f⟩

end HasUniversalProperty

/-! ## Global existence -/

private lemma exists_universal_blowup_of_isAffine [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), HasUniversalProperty I f := by
  obtain ⟨Y, f, hf⟩ := exists_universal_blowup_spec (I.comap X.isoSpec.inv)
  have := hf.pullback_snd X.isoSpec.hom
  rw [← comap_comp, Iso.hom_inv_id, comap_id] at this
  exact ⟨_, _, this⟩

theorem exists_universal_blowup (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), HasUniversalProperty I f := by
  apply HasUniversalProperty.exists_of_locallyDirected X.directedAffineCover
  intro i
  have : IsAffine (X.directedAffineCover.X i) :=
    (show X.affineOpens from i).property
  exact exists_universal_blowup_of_isAffine _

theorem hasUniversalProperty_projection (I : X.IdealSheafData) : HasUniversalProperty I (projection I) :=
  hasUniversalProperty_projection_of_exists I (exists_universal_blowup I)

/-!
## fpqc descent of blowups

Under a flat, quasi-compact and surjective base change, being a blowup descends.
No Noetherian hypotheses.
-/

private lemma desc {p : X' ⟶ X} [EffectiveEpi p] (g : X' ⟶ Y)
    (eq : pullback.fst p p ≫ g = pullback.snd p p ≫ g) : ∃ f, p ≫ f = g := by
  refine ⟨_, EffectiveEpi.fac p g ?_⟩
  intro T a b e
  simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
    congrArg (pullback.lift a b e ≫ ·) eq

theorem HasUniversalProperty.of_fpqc {i : X' ⟶ X} {i' : Y' ⟶ Y} {f' : Y' ⟶ X'}
    (hf' : HasUniversalProperty (I.comap i) f') (sq : IsPullback i' f' f i)
    [Flat i] [QuasiCompact i] [Surjective i] : HasUniversalProperty I f := by
  have : Flat i' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : QuasiCompact i' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective i' := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨Z, g, hg⟩ := exists_universal_blowup I
  obtain ⟨j, hj⟩ := hg.exists_isPullback hf'
  -- The comparison map j descends by uniqueness on overlaps.
  have he : pullback.fst i' i' ≫ j = pullback.snd i' i' ≫ j := by
    apply hg.hom_ext
    · rw [Category.assoc, hj.w, comap_comp, comap_comp]
      exact hf'.isCartier.comap _
    · rw [Category.assoc, Category.assoc, hj.w, ← sq.w, pullback.condition_assoc]
  obtain ⟨a, ha⟩ := desc j he
  have ag : a ≫ g = f := by
    rw [← cancel_epi i', ← Category.assoc, ha, hj.w, ← sq.w]
  -- This map becomes identity after the fpqc base change.
  have h : IsPullback i' (𝟙 Y') a j := .of_bot
    (by rw [Category.id_comp, ag]; exact sq)
    (by rw [ha, Category.id_comp]) hj
  have hj' : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) j :=
    ⟨⟨show Surjective j from MorphismProperty.of_isPullback hj.flip inferInstance,
      show Flat j from MorphismProperty.of_isPullback hj.flip inferInstance⟩,
      show QuasiCompact j from MorphismProperty.of_isPullback hj.flip inferInstance⟩
  have : IsIso a := MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms _) h.flip hj' (show IsIso _ by infer_instance)
  exact hg.of_iso _ ag

/-! ## Equivalence with the affine-local characterization -/

private lemma affine_restriction (I : X.IdealSheafData) (U : X.affineOpens) :
    HasUniversalProperty (I.comap U.property.fromSpec) (affineBlowupToSpec (I.ideal U)) := by
  rw [← IdealSheaf.specEquiv_comap_fromSpec]
  exact hasUniversalProperty_affineBlowupToSpec _

/-- The universal property of a blowup is equivalent to the affine-local description
as the Proj of the Rees algebra. No finiteness or reducedness is required. -/
theorem hasUniversalProperty_iff_isBlowup : HasUniversalProperty I f ↔ IsBlowup I f := by
  constructor
  · intro hf U _
    have := U.property.isOpenImmersion_fromSpec
    exact hf.exists_isPullback (affine_restriction I U)
  · intro hf
    choose U hx using show ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 from by
      intro x
      obtain ⟨V, hV, hx, -⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
      exact ⟨⟨V, hV⟩, hx⟩
    let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X _
      (fun x => (U x).property.fromSpec) (by
        intro x
        refine ⟨x, ?_⟩
        change x ∈ Set.range (U x).property.fromSpec
        erw [IsAffineOpen.range_fromSpec]
        exact hx x) (fun x => (U x).property.isOpenImmersion_fromSpec)
    apply HasUniversalProperty.of_openCover 𝒰
    intro x
    obtain ⟨g, hg⟩ := hf (U x) ⟨x, hx x⟩
    have := hg.isoPullback.isIso_inv
    exact (affine_restriction I (U x)).of_iso hg.isoPullback.inv hg.isoPullback_inv_snd

end OAI.AlgebraicGeometry.Blowup
