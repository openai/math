import OAI.CategoryTheory.DG.HomotopicalEquivalences
import OAI.CategoryTheory.DG.MarkingSystem
import OAI.CategoryTheory.DG.PrismExtension
import OAI.CategoryTheory.DG.SmallSlotModel
import OAI.Geometry.Skein.SpatialAlgebra.Reflection
import OAI.Geometry.Skein.SpatialAlgebra.SmallSignatures

/-!
Disk density and locality are formulated for phase pairs, together with the conditions for extending
a diagram and its reflection.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.DGCat
universe u v
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {M N L R : Manifold.Collars.CollaredPiece 2}
variable {P Q : Topology.Prism}

structure GeneratedLocal (F : GlobalDiagram h) : Prop where
  isLocal : IsLocal F
  generated : Generated F

structure LocalOnDisks (F : GlobalDiagram h) : Prop where
  prismLocal : PrismLocal F
  diskLocal : IsLocal ((restrictSignatures (diskSignatures h)).obj F)

lemma GeneratedLocal.localOnDisks {F : GlobalDiagram h} (f : GeneratedLocal F) : LocalOnDisks F :=
  ⟨f.isLocal.prismLocal, f.isLocal.restrictSignatures _⟩

def DiskEquivalence {F G : GlobalDiagram h} (f : F ⟶ G) : Prop :=
  WeakEq ((restrictSignatures (diskSignatures h)).map f)

lemma generatedLocal_iff {F G : GlobalDiagram h} {f : F ⟶ G} (w : WeakEq f) :
    GeneratedLocal F ↔ GeneratedLocal G :=
  ⟨fun s => ⟨(isLocal_iff w).mp s.isLocal, (generated_iff w).mp s.generated⟩,
    fun s => ⟨(isLocal_iff w).mpr s.isLocal, (generated_iff w).mpr s.generated⟩⟩

lemma forgetDiskEquivalence_iff_diskEquivalence {F : GlobalDiagram h} {G : GlobalDiagram .bare}
    (e : ForgetPhase F G) :
    e.ForgetDiskEquivalence ↔ DiskEquivalence e :=
  ⟨fun r x => r ⟨x⟩, fun r x => r x.underlying⟩

structure DensityExtension (h : PhaseMode) [HasCofFactorization DGCat]
    [CategoryTheory.Limits.HasColimitsOfSize.{0, 0} DGCat] where
  replacement : GlobalDiagram h ⥤ GlobalDiagram h
  extensionFunctor : GlobalDiagram h ⥤ GlobalDiagram h
  η : 𝟭 _ ⟶ replacement
  reach : extensionFunctor ⟶ replacement
  puffy_eta (X : GlobalDiagram h) :
    SplitDiagram.underlyingCof _ _ ((restrictSignatures (smallSignatures h)).map (η.app X))
  we_eta {X} : LocalOnDisks X → WeakEq (η.app X)
  diskEquivalence_reach {X} : LocalOnDisks X → DiskEquivalence (reach.app X)
  we_reach {X} : GeneratedLocal X → WeakEq (reach.app X)
  we_map {X Y} {f : X ⟶ Y} : DiskEquivalence f → WeakEq (extensionFunctor.map f)
  generatedLocal {X} : LocalOnDisks X → GeneratedLocal (extensionFunctor.obj X)

structure StableUnderReflection : Prop where
  reflectGeneratedLocal {h : PhaseMode} {F} : GeneratedLocal F → GeneratedLocal ((reflect h).R.obj F)
  reflectDiskEquivalence {h : PhaseMode} {F G : GlobalDiagram h} {f : F ⟶ G} : DiskEquivalence f → DiskEquivalence ((reflect h).R.map f)
  localOnDisks_dim {F} : GeneratedLocal F → LocalOnDisks ((dimPull .lifted).obj F)

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle
universe w

def smallSignaturesRemake (h : PhaseMode) : SmallSlotModel (Index (allSignatures h)) where
  Index := Index (smallSignatures h)
  inclusion := enter (smallPalette h)
  preservesSlots := tight_enter _

attribute [local instance] DGCat.relativeDK

def HasReflectedLift [HasCofFactorization DGCat] [Limits.HasColimitsOfSize.{0, 0} DGCat] : Prop :=
  ∀ (_ : DensityExtension .lifted) (b : StableUnderReflection)
    (L : MarkingSystem.{_, _, w} (C := GlobalDiagram .bare) GeneratedLocal)
    (z : L.Involution (reflect _) (fun s => b.reflectGeneratedLocal s)),
  DiagramConnected L.Space →
  ∃ (S : PhasePair) (r : S.Reflection) (g : S.DiskGenerated),
    ∃ p : L.Tag (S.globalDiagram .bare) ⟨S.isLocal _, g.full _⟩,
      L.Preserved (r.mirror .bare).hom p (z.turn p)

end

end OAI.Geometry.Skein.SpatialAlgebra

/-! Uses `ExtensionLaws`, a package of abstract results on `DiskEmbedding`, proved available
separately. -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG Envelope Limits
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V}

section Retract

open OAI.CategoryTheory.DG.DGCat.EquivalenceTest in
lemma ess_of_section {A B : DGCat} (f : A ⟶ B) (s : DerivedHom B A)
    (e : s ≫ ho f = 𝟙 _) : EssSurjH₀ f := by
  let X := HCategory true B
  have w : (equivs DGCat).IsInvertedBy (test X true) :=
    fun _ _ _ w => (dk_iff _).mp w _ _
  let g := (Ho.ext _ w).map s
  have a : g ≫ (test X true).map f = 𝟙 _ := by
    rw [← Ho.ext_map_ho _ w]
    dsimp only [g]
    rw [← (Ho.ext _ w).map_comp s (ho f), e, (Ho.ext _ w).map_id]
  let y : FunctorIsoClasses X X := Quotient.mk _ (𝟭 X)
  obtain ⟨k, hk⟩ := Quotient.exists_rep (g y)
  have h : IsIsomorphic (k ⋙ HCategory.map true f) (𝟭 X) :=
    Quotient.exact (s := isIsomorphicSetoid _) <| by
      change ((test X true).map f) (Quotient.mk _ k) = y
      rw [hk]
      exact ConcreteCategory.congr_hom a y
  obtain ⟨i⟩ := h
  intro b
  exact ⟨_, ⟨HCategory.toIso (i.app ⟨b⟩)⟩⟩

variable {Y : SpatialAlgebra.Diagram T}

private abbrev projection (Y : SpatialAlgebra.Diagram T) :
    (labelledDiagram Y).activeCat ⟶ Y.activeCat :=
  (SplitDiagram.forget _ _).map (labelInclusion Y)

lemma labelledDiagram_here (hy : (prismAction T).IsLocal Y.activeCat) :
    (prismAction T).IsLocal (labelledDiagram Y).activeCat := by
  intro x p
  let f := (prismAction T).ray x p
  obtain ⟨r, e, _⟩ := (cocart_step x (Topology.Prism.fst x.cell p.unop)).exists_lift
    (𝟙 x) (Topology.Prism.onLeft _ p.unop.point).op rfl
  change f ≫ r = _ at e
  have w : WeakEq (Y.activeCat.map r) := by
    apply (hy x p).right.mp
    erw [← Y.activeCat.map_comp f r, e, Y.activeCat.map_id]
    exact WeakEq.id _
  have wr : WeakEq ((labelledDiagram Y).activeCat.map r) := by
    constructor
    · have ff : ∀ z, QuasiFullyFaithful ((projection Y).app z) := fun _ => qff_inducedInclusion _
      apply QuasiFullyFaithful.left _ (ff _)
      rw [(projection Y).naturality]
      exact (ff _).comp w.1
    · apply ess_of_section _ (ho ((labelledDiagram Y).activeCat.map f))
      rw [← ho_comp, ← (labelledDiagram Y).activeCat.map_comp, e,
          (labelledDiagram Y).activeCat.map_id, ho_id]
  apply wr.left.mp
  erw [← (labelledDiagram Y).activeCat.map_comp f r, e, (labelledDiagram Y).activeCat.map_id]
  exact WeakEq.id _

variable [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]

lemma labelsEssSurj_of_diskDensity {u : Index W ⥤ Index T} (s : PreservesCuts u)
    (m : (prismAction T).ReflectsRestriction s.activeCat Y.activeCat)
    (p : LabelsEssSurj (s.pullObj Y)) : LabelsEssSurj Y := by
  have : IsIso (res s.activeCat (ho (projection Y))) := by
    rw [res_ho]
    apply WeakEq.isIso
    intro x
    let l := (s.pull _).map (labelInclusion Y)
    change DKEquivalence (l.app x.underlying)
    refine ⟨qff_inducedInclusion _, fun a => ?_⟩
    obtain ⟨n, h⟩ := p x.underlying a
    exact ⟨_, (mark_natural l n).symm ▸ h⟩
  have ml := PrismAction.ReflectedLan.marked m (real_prismAction T)
  have hy := PrismAction.ReflectedLan.isLocal m (real_prismAction T)
  obtain ⟨a, ha⟩ := ml.exists_desc (labelledDiagram_here hy).inverts
    (inv (res s.activeCat (ho (projection Y))))
  have h : a ≫ ho (projection Y) = 𝟙 _ := ml.ext hy.inverts
    (by rw [HoAction.comp, ← assoc, ha, IsIso.inv_hom_id, HoAction.id, id_comp])
  intro x
  exact ess_of_section ((projection Y).app ⟨x⟩) (hoEval ⟨x⟩ a)
    (by rw [← hoEval_ho, ← HoAction.comp, h, HoAction.id])

end Retract

namespace SyntaxMap

abbrev layout (p : SyntaxMap T W) := p.strictOnSlots.preservesSlots.toPreservesCuts

abbrev pullDiagram (p : SyntaxMap T W) := p.layout.pull DGCat

abbrev GeneratedByRestriction (p : SyntaxMap T W) (Y : SpatialAlgebra.Diagram W) :=
  (prismAction W).ReflectsRestriction p.layout.activeCat Y.activeCat

def diskDecomposition (p : SyntaxMap T W) : ObjectProperty (SpatialAlgebra.Diagram W) :=
  fun Y => IsLocal Y ∧ p.GeneratedByRestriction Y

end SyntaxMap

lemma weInvariant_isLocal : FullSubcat.WeakEqInvariant (C := SpatialAlgebra.Diagram T) IsLocal :=
  fun _ _ {_} => isLocal_iff

namespace SyntaxMap

variable (p : SyntaxMap T W)

lemma weInvariant_generatedByRestriction : FullSubcat.WeakEqInvariant p.GeneratedByRestriction := by
  intro Y Z f w
  let e := SplitDiagram.derivedForget (ho f)
  have := w.isIso
  constructor
  · intro h
    simpa using ((PrismAction.ReflectedLan.post h e).pre (inv (res p.layout.activeCat e)))
  · intro h
    simpa using ((PrismAction.ReflectedLan.post h (inv e)).pre
        (inv (res p.layout.activeCat (inv e))))

lemma weInvariant_diskDecomposition : FullSubcat.WeakEqInvariant p.diskDecomposition :=
  fun _ _ {_} w =>
  and_congr (isLocal_iff w) (p.weInvariant_generatedByRestriction w)

end SyntaxMap

section
variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]

class ExtensionLaws : Prop where
  exists_prismExtension {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V} (p : SyntaxMap T W) :
    ∃ l : CategoryTheory.DG.PrismExtension DGCat p.layout (prismAction W),
      ∀ Y, SplitDiagram.underlyingCof _ _ (l.η.app Y)
  preserves_segal {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V}
    (p : SyntaxMap T W) {Y : SpatialAlgebra.Diagram W} :
    p.GeneratedByRestriction Y → (p.layout.pullObj Y).Segal → Y.Segal

end

lemma PrismLocal.localOnPrisms {X : SpatialAlgebra.Diagram T} (h : PrismLocal X) :
    (prismAction T).IsLocal X.activeCat :=
  fun x p => h x.underlying (Topology.Prism.fst _ p.unop)

namespace SyntaxMap

structure FullyFaithfulExtension (p : SyntaxMap T W) : Prop where
  ff : (prismAction T).WeightFF p.layout.activeCat
  commutes : (prismAction T).Commutes (prismAction W) p.layout.activeCat
  prismLocal {Y} : (prismAction W).IsLocal (SplitDiagram.activeCat Y) → PrismLocal Y
  pull {Y} : IsLocal Y → IsLocal (p.layout.pullObj Y)

namespace FullyFaithfulExtension

variable {p : SyntaxMap T W} (b : FullyFaithfulExtension p)
variable [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]
  [HasPresheafModels DGCat]
variable {X : SpatialAlgebra.Diagram T} {Y : SpatialAlgebra.Diagram W}
  (l : CategoryTheory.DG.PrismExtension DGCat p.layout (prismAction W))
include b

lemma give (s : PrismLocal X) : WeakEq (l.unitLeg.app X) := by
  apply (p.layout.weakEq_iff_underlyingMap _).mpr
  exact b.ff.reflectedLan_iso b.commutes (real_prismAction T) (l.reflectedLan X)
    ((prismLocal_iff (l.weakEq_replacementMap X)).mpr s).localOnPrisms

lemma generatedByRestriction (X : SpatialAlgebra.Diagram T) :
    p.GeneratedByRestriction (l.E.obj X) :=
  b.ff.reflectsRestriction b.commutes (real_prismAction T) (real_prismAction W) (l.reflectedLan X)

lemma we_pulled_land (s : (prismAction W).IsLocal Y.activeCat) :
    WeakEq (p.pullDiagram.map (l.counitLeg.app Y)) := by
  have t : WeakEq (l.unitLeg.app (p.pullDiagram.obj Y)) := by
    apply (p.layout.weakEq_iff_underlyingMap _).mpr
    refine b.ff.reflectedLan_iso b.commutes (real_prismAction T) (l.reflectedLan _) ?_
    exact (PrismAction.weakEqInvariant_localDiagrams (m := prismAction T)
        (l.weakEq_replacementMap _)).mpr (s.res b.commutes)
  erw [← t.right, l.compat]
  exact (l.weakEq_replacementMap _).comp (p.layout.homotopical_pull DGCat
      ((l.weakEq_eta_iff Y).mpr s))

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [ExtensionLaws]

omit [HasPresheafModels DGCat] in
lemma isLocal (m : p.GeneratedByRestriction Y) (s : IsLocal (p.layout.pullObj Y)) : IsLocal Y :=
  ⟨ExtensionLaws.preserves_segal p m s.segal,
    b.prismLocal (PrismAction.ReflectedLan.isLocal m (real_prismAction W)),
    labelsEssSurj_of_diskDensity p.layout m s.labelsEssSurj⟩

lemma diskDecomposition_E (s : IsLocal X) :
    p.diskDecomposition (l.E.obj X) :=
  ⟨b.isLocal (b.generatedByRestriction l X) <|
      (isLocal_iff (b.give l s.prismLocal)).mp ((isLocal_iff (l.weakEq_replacementMap X)).mpr s),
    b.generatedByRestriction l X⟩

lemma zigzagEquivalence :
    ZigzagEquivalence (p.layout.restrictFullSubcat (P := p.diskDecomposition) (Q := IsLocal)
      (fun _ s => b.pull s.1)) := by
  obtain ⟨e, _⟩ := ExtensionLaws.exists_prismExtension p
  exact e.zigzagEquivalence_of p.weInvariant_diskDecomposition weInvariant_isLocal
    (fun _ s => s.1.prismLocal.localOnPrisms) _ (fun _ => b.diskDecomposition_E e)
    (fun _ s => b.give e s.prismLocal)
    (fun _ s => e.weakEq_counitLeg_of_id _ s.2)

end FullyFaithfulExtension
end SyntaxMap
end Geometry.Skein.SpatialAlgebra

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG Envelope Limits
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V}

abbrev diskInclusion (h : PhaseMode) : SyntaxMap (diskSignatures h) (smallSignatures h) :=
  (addDiskCylinder Manifold.Collars.ManifoldCodes.representative).widen

lemma diskInclusion_restrictSignatures (h : PhaseMode) :
    restrictSignatures (smallSignatures h) ⋙ (diskInclusion h).pullDiagram = restrictSignatures (diskSignatures h) :=
  ((diskInclusion h).layout.comp_pull DGCat
      (present (smallSignatures h)).strictOnSlots.preservesSlots.toPreservesCuts).symm

class FlatIndex : Prop where
  flat {h : PhaseMode} (U : Signatures.{0} h) : Grothendieck.GeneratedAtPoint (IndexedSubstitution.indexedCat (ColorsOverPrism (plain U)))

lemma broad_diskInclusion [FlatIndex] (h : PhaseMode) :
    (diskInclusion h).FullyFaithfulExtension where
  ff := includeDisk_weightFF _
  commutes := includeDisk_commutes _
  prismLocal hy := fun x _ f =>
    (FlatIndex.flat _).activeLocal hy f.op x.fiber
  pull {Y} hY := by
    let Z := (restrictSignatures (smallSignatures h)).objPreimage Y
    let i : (restrictSignatures (smallSignatures h)).obj Z ≅ Y :=
      (restrictSignatures _).objObjPreimageIso Y
    have z := (isLocal_smallSignatures_iff Z).mp ((isLocal_iff (WeakEq.iso i.hom)).mpr hY)
    exact (isLocal_iff (WeakEq.iso (((diskInclusion h).pullDiagram.mapIso i).hom))).mp
      (z.restrictSignatures (diskSignatures h))

abbrev restrictToDisk (h : PhaseMode) :
    FullSubcat (C := GlobalDiagram h) GeneratedLocal ⥤ FullSubcat (C := SpatialAlgebra.Diagram
        (diskSignatures h)) IsLocal :=
  FullSubcat.map (restrictSignatures _) (homotopical_restrictSignatures _) (fun _ s => s.isLocal.restrictSignatures _)

variable [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]
  [HasPresheafModels DGCat] [HasPresheafModels SmallSSet] [FlatIndex]

lemma generatedLocal_smallSignatures_iff (F : GlobalDiagram h) :
    (diskInclusion h).diskDecomposition ((restrictSignatures (smallSignatures h)).obj F) ↔
      GeneratedLocal F := by
  constructor
  · intro g
    have s := (isLocal_smallSignatures_iff F).mp g.1
    exact ⟨s, (generated_iff_diskDensitySmallSignatures (FlatIndex.flat _) s.prismLocal).mpr g.2⟩
  · intro s
    exact ⟨s.isLocal.restrictSignatures _, s.generated.diskDensity _⟩

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [ExtensionLaws]

lemma zigzagEquivalence_restrictToDisk (h : PhaseMode) : ZigzagEquivalence (restrictToDisk h) :=
  FullSubcat.zigzagEquivalence_map_equiv_pre (restrictSignatures (smallSignatures h)) weakEq_restrictSignatures_iff
    (diskInclusion h).weInvariant_diskDecomposition generatedLocal_smallSignatures_iff
      (diskInclusion h).pullDiagram
    (s := fun _ s => (broad_diskInclusion h).pull s.1) (w :=
        (diskInclusion h).layout.homotopical_pull _)
    (broad_diskInclusion h).zigzagEquivalence (restrictSignatures (diskSignatures h))
      (diskInclusion_restrictSignatures h) _ _

open _root_.CategoryTheory.Functor

omit [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat] [HasPresheafModels DGCat]
  [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [ExtensionLaws] [HasPresheafModels SmallSSet] [FlatIndex] in
private lemma changeShell {C D : Type*} [Category* C] [Category* D]
    (c : C ⥤ D) [c.IsEquivalence] {r s : D ⥤ D}
    (u : 𝟭 _ ⟶ r) (v : s ⟶ r) :
    ∃ (R H : C ⥤ C) (η : 𝟭 _ ⟶ R) (ε : H ⟶ R)
      (i : R ⋙ c ≅ c ⋙ r) (j : H ⋙ c ≅ c ⋙ s),
      (∀ x, c.map (η.app x) = u.app _ ≫ i.inv.app x) ∧
      (∀ x, c.map (ε.app x) = j.hom.app x ≫ v.app _ ≫ i.inv.app x) := by
  let w := (whiskeringRight C C D).obj c
  let R := w.objPreimage (c ⋙ r)
  let H := w.objPreimage (c ⋙ s)
  let i := w.objObjPreimageIso (c ⋙ r)
  let j := w.objObjPreimageIso (c ⋙ s)
  obtain ⟨a, ha⟩ := w.map_surjective (X := 𝟭 _) (whiskerLeft c u ≫ i.inv)
  obtain ⟨b, hb⟩ := w.map_surjective (j.hom ≫ whiskerLeft c v ≫ i.inv)
  exact ⟨R, H, a, b, i, j,
    fun x => congrArg (fun t => t.app x) ha, fun x => congrArg (fun t => t.app x) hb⟩

lemma densityExtension (h : PhaseMode) : Nonempty (DensityExtension h) := by
  let p := diskInclusion h
  let b := broad_diskInclusion h
  let c := restrictSignatures (smallSignatures h)
  have g {X Y : GlobalDiagram h} (f : X ⟶ Y) :
      DiskEquivalence f ↔ WeakEq (p.pullDiagram.map (c.map f)) := by
    rw [DiskEquivalence, ← diskInclusion_restrictSignatures h]; rfl
  have here {X : GlobalDiagram h} (t : LocalOnDisks X) :
      (prismAction _).IsLocal (c.obj X).activeCat :=
    ((prismLocal_smallSignatures_iff X).mpr t.prismLocal).localOnPrisms
  obtain ⟨l, puf⟩ := ExtensionLaws.exists_prismExtension p
  obtain ⟨R, H, η, ε, i, j, n, k⟩ := changeShell c l.η l.counitLeg
  refine ⟨⟨R, H, η, ε, fun X => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [n X]
    exact (SplitDiagram.underlyingCof _ _).comp_mem _ _ (puf _)
      ((SplitDiagram.underlyingCof _ _).of_isIso _)
  · intro X s
    rw [← weakEq_restrictSignatures_iff, n]
    exact ((l.weakEq_eta_iff _).mpr (here s)).comp (WeakEq.iso _)
  · intro X s
    rw [g, k, map_comp, map_comp]
    exact (WeakEq.iso _).comp ((b.we_pulled_land l (here s)).comp (WeakEq.iso _))
  · intro X s
    rw [← weakEq_restrictSignatures_iff, k]
    exact (WeakEq.iso _).comp ((l.weakEq_counitLeg_of_id _
          ((generatedLocal_smallSignatures_iff _).mpr s).2).comp (WeakEq.iso _))
  · intro X Y f e
    rw [← weakEq_restrictSignatures_iff]
    apply (WeakEq.iso (j.hom.app Y)).left.mp
    erw [j.hom.naturality]
    exact (WeakEq.iso _).comp (l.homotopical_E ((g f).mp e))
  · intro X s
    rw [← generatedLocal_smallSignatures_iff]
    apply (p.weInvariant_diskDecomposition (WeakEq.iso (j.hom.app X))).mpr
    apply b.diskDecomposition_E l
    change IsLocal (((restrictSignatures (smallSignatures h)) ⋙ (diskInclusion h).pullDiagram).obj X)
    rw [diskInclusion_restrictSignatures]
    exact s.diskLocal

end Geometry.Skein.SpatialAlgebra

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG Envelope Limits
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V}

open CylinderMovie

variable {P : Topology.Prism}

class DiskLifting : Prop where
  reflected_in_disk {h : PhaseMode} {P : Topology.Prism} (a : Color (diskSignatures h) P) :
    ∃ (b : Color (diskSignatures h) P)
      (f : SpatialAlgebra.Unary a.out.minus b.out)
      (g : SpatialAlgebra.Unary b.out a.out.minus),
      f.seq g = Unary.id _ ∧ g.seq f = Unary.id _
  phases_lift {P : Topology.Prism} (a : Color (diskSignatures .lifted) P) (x : ObjectFamily a.out.dim) :
    ∃ n : ObjectFamily a, n.out.dim = x

abbrev reflectEnvelope (h : PhaseMode) := (tight_minus h).activeCat

open Index in
private def changeUnaryTuple {U : Signatures h} {T : Decorations U} (x : Index T)
    {b : x.Pos → Color T x.cell}
    (f : ∀ i, SpatialAlgebra.Unary (x.colors i) (b i))
    (g : ∀ i, SpatialAlgebra.Unary (b i) (x.colors i))
    (e : ∀ i, (f i).seq (g i) = Unary.id _)
    (d : ∀ i, (g i).seq (f i) = Unary.id _) :
    x ≅ x.recolor b where
  hom := unaryTuple f
  inv := unaryTuple (x := x.recolor b) g
  hom_inv_id := by
    rw [← unaryTuple_seq, funext e, unaryTuple_id]
  inv_hom_id := by
    erw [← unaryTuple_seq, funext d]
    exact unaryTuple_id _

variable [DiskLifting]

lemma reflectEnvelope_peak (a : Background h diskCylinder) (k : Nonempty (DecoratedTangle a)) :
    ∃ (b : Background h diskCylinder) (f : PhasedTangle.Unary a.opposite b)
      (g : PhasedTangle.Unary b a.opposite),
      nest g f = selfOp _ ∧ nest f g = selfOp _ := by
  let x : Color (diskSignatures h) Topology.Prism.unit := ⟨(), fun _ => a, fun _ => k, .const _⟩
  obtain ⟨b, f, g, e, d⟩ := DiskLifting.reflected_in_disk x
  let p := Topology.Prism.unit.point
  exact ⟨b.signature p, f.op p, g.op p, congrArg (fun z => z.op p) e, congrArg (fun z => z.op p) d⟩

lemma reflectEnvelope_audit (a : DiskTest h) :
    ∃ b : DiskTest h, Nonempty ((reflectEnvelope h).obj a.testObject ≅ b.testObject) := by
  choose b f g e d using (fun i => reflectEnvelope_peak (a.signature i) ⟨a.fill i⟩)
  refine ⟨⟨_, b, fun i => applyUnary (f i) (a.fill i).opposite⟩, ⟨ActiveCat.ofIso ?_⟩⟩
  exact changeUnaryTuple ((minus h).obj a.testObject.underlying)
    (b := fun i => vertex (b i)) (fun i => vertexUnary (f i)) (fun i => vertexUnary (g i))
    (fun i => congrArg vertexUnary (e i)) (fun i => congrArg vertexUnary (d i))

lemma reflectEnvelope_box (x : Envelope (diskSignatures h)) :
    ∃ y, Nonempty ((reflectEnvelope h).obj ((diskEnvelopeInclusion h).obj x) ≅
        (diskEnvelopeInclusion h).obj y) := by
  choose b f g e d using (fun i => DiskLifting.reflected_in_disk (x.underlying.colors i))
  exact ⟨⟨x.underlying.recolor b⟩, ⟨ActiveCat.ofIso <|
    changeUnaryTuple ((minus h).obj ((diskEnvelopeInclusion h).obj x).underlying)
      (b := fun i => (b i).out) f g e d⟩⟩

end Geometry.Skein.SpatialAlgebra

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG Envelope Limits
open EnhancedSewing PhasedTangle OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U V : Signatures.{0} h} {T : Decorations U} {W : Decorations V}

lemma reflectEnvelope_twice (h : PhaseMode) : reflectEnvelope h ⋙ reflectEnvelope h = 𝟭 _ := by
  suffices ∀ (A B : Index (allSignatures h) ⥤ Index (allSignatures h))
    (p : PreservesCuts A) (q : PreservesCuts B), A = B → p.activeCat = q.activeCat by
    exact this _ _ ((tight_minus h).toPreservesCuts.comp (tight_minus h).toPreservesCuts)
      (PreservesCuts.id _) (minus_sq h)
  intro _ _ _ _ e
  subst e
  rfl

lemma reflectEnvelope_equivalence (h : PhaseMode) : (reflectEnvelope h).IsEquivalence :=
  .mk' (reflectEnvelope h) (eqToIso (reflectEnvelope_twice h).symm)
    (eqToIso (reflectEnvelope_twice h))

private lemma surj_objectFamily_minus {P : Topology.Prism} (c : Color (allSignatures h) P) :
    Function.Surjective (ObjectFamily.minus (c := c)) := by
  intro n
  exact ⟨⟨fun p => decoratedTangleBack _ (n.get p), Filter.Eventually.mono n.pp
        (fun _ k ρ h => (k ρ h).back)⟩, rfl⟩

lemma surj_renameMinus (x : Index (allSignatures h)) :
    Function.Surjective ((renameMinus h).go (x := x)) :=
  fun n => ⟨fun i => (surj_objectFamily_minus (x.colors i) (n i)).choose,
    funext fun i => (surj_objectFamily_minus (x.colors i) (n i)).choose_spec⟩

variable {F G : GlobalDiagram h}

lemma reflectEnvelope_step {x : Envelope (allSignatures h)} {P : Topology.Prism} (r : P ⟶ x.cell) :
    (reflectEnvelope h).map (x.step r) = Envelope.step ((reflectEnvelope h).obj x) r :=
  ActiveCat.Hom.ext (step_minus _)

lemma IsLocal.reflect (s : IsLocal F) : IsLocal ((reflect h).R.obj F) where
  segal := opInvolution.segal_diagramInvolution (reversal h) homotopicalOppDK s.segal
  prismLocal x _ f := by
    change DKEquivalence (opp.map (F.activeCat.map ((reflectEnvelope h).map (Envelope.step ⟨x⟩ f))))
    rw [reflectEnvelope_step]
    exact (s.prismLocal ((minus h).obj x) f).opp
  labelsEssSurj x a := by
    obtain ⟨n, r⟩ := s.labelsEssSurj ((minus h).obj x) a
    obtain ⟨n, rfl⟩ := surj_renameMinus x n
    refine ⟨n, ?_⟩
    erw [HasObjectLabels.mark_flip (i := reversal h) (F := F) (renameMinus h) n]
    exact isomorphicH₀_opp r

open _root_.CategoryTheory.Functor

lemma RespectsDiskTests.reflect [DiskLifting] (r : RespectsDiskTests F) :
    RespectsDiskTests ((reflect h).R.obj F) := by
  intro I J _ _ y z k α hy
  let u := reflectEnvelope h
  let := reflectEnvelope_equivalence h
  have sq (x : DiskTest h) :
      MatchesPrismExtension x.testObject k (z := z ⋙ u) (whiskerRight α u) := by
    obtain ⟨y', ⟨i⟩⟩ := reflectEnvelope_audit x
    have e : x.testObject ≅ u.obj y'.testObject :=
      ((eqToIso (reflectEnvelope_twice h).symm).app x.testObject) ≪≫ u.mapIso i
    refine (matchesPrismExtension_iso e _ _).mpr ?_
    exact (matchesPrismExtension_whisker (u := u) (Iso.refl _) y'.testObject k α).mpr (hy y')
  have v := homotopicalOppDK.hocolimEquiv_flip oppSquare k
    (r k (z := z ⋙ u) (whiskerRight α u) sq)
  rw [Homotopical.post_ho] at v
  exact v

lemma DiskEquivalence.reflect [DiskLifting] {f : F ⟶ G} (g : DiskEquivalence f) :
    DiskEquivalence ((reflect h).R.map f) := by
  let u := diskEnvelopeInclusion h
  let t : F.activeCat ⟶ G.activeCat := (SplitDiagram.forget _ _).map f
  intro x
  obtain ⟨y, ⟨i⟩⟩ := reflectEnvelope_box ⟨x⟩
  apply DKEquivalence.opp
  change WeakEq (t.app ((reflectEnvelope h).obj (u.obj ⟨x⟩)))
  rw [← WeakEq.left (WeakEq.iso (G.activeCat.map i.hom)), ← t.naturality]
  exact (WeakEq.iso _).comp (g y.underlying)

lemma PrismLocal.dimPull {F : GlobalDiagram .bare} (s : PrismLocal F) :
    PrismLocal ((dimPull h).obj F) := by
  intro x P r
  let u := (tight_dim h).activeCat
  change DKEquivalence (F.activeCat.map (u.map (Envelope.step ⟨x⟩ r)))
  have e : u.map (Envelope.step ⟨x⟩ r) = Envelope.step (u.obj ⟨x⟩) r :=
    ActiveCat.Hom.ext (dim_step _)
  rw [e]
  exact s ((dim h).obj x) _

lemma IsLocal.dim_localOnDisks [DiskLifting] {F : GlobalDiagram .bare} (s : IsLocal F) :
    LocalOnDisks ((dimPull .lifted).obj F) := by
  let k := (present (diskSignatures .lifted)).strictOnSlots.preservesSlots
  let d := (tight_dim .lifted).toPreservesCuts
  refine ⟨s.prismLocal.dimPull,
    (s.segal.pull d).pull k.toPreservesCuts,
    fun x _ r => s.prismLocal.dimPull ((present _).totalMap.obj x) r, ?_⟩
  intro x a
  obtain ⟨n, e⟩ := s.labelsEssSurj ((dim .lifted).obj ((present _).totalMap.obj x)) a
  have h : ∃ w : ObjectTuple x, (renameDim .lifted).go (outObjectTuple w) = n :=
    ⟨fun i => (DiskLifting.phases_lift (x.colors i) (n i)).choose,
      funext (fun i => (DiskLifting.phases_lift (x.colors i) (n i)).choose_spec)⟩
  obtain ⟨w, rfl⟩ := h
  refine ⟨w, ?_⟩
  erw [mark_restrictSignatures, mark_pull d (renameDim .lifted) F]
  exact e

lemma stableUnderReflection [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat]
    [Finality DGCat]
    [HasPresheafModels SmallSSet] [DiskLifting] : StableUnderReflection where
  reflectGeneratedLocal f := ⟨f.isLocal.reflect, RespectsDiskTests.generated (RespectsDiskTests.reflect f.generated.respectsDiskTests) f.isLocal.reflect.prismLocal⟩
  reflectDiskEquivalence h := h.reflect
  localOnDisks_dim f := f.isLocal.dim_localOnDisks

end Geometry.Skein.SpatialAlgebra

end

end OAI
