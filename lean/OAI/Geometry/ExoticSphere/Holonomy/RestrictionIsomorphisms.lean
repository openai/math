import OAI.CategoryTheory.DG.GradedTruncation.Diagrams
import OAI.Geometry.ExoticSphere.Holonomy.MarkedDiagrams
import OAI.Geometry.ExoticSphere.Holonomy.ReflectedContexts
import OAI.Geometry.ExoticSphere.Holonomy.SegalExtension

/-!
Derived maps between extended diagrams can be compared on disks, including their markings and
reflection actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [Relative C] {A : Atlas}

variable [MonoidalCategory C] [SymmetricCategory C]
open OAI.CategoryTheory.DG.PrismAction OAI.CategoryTheory.DG.SplitDiagram

section
variable [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C]

def extensionAdjunction {k : A.Key} (e : SegalExtension C A k) :
    DerivedAdjunction ((includeDisk A k).pull C) where
  extend := e.E
  Q := e.Q
  R := e.R
  q := e.replacementMap
  r := e.η
  unit := e.unitLeg
  counit := e.counitLeg
  natural := e.compat
  restriction_derives := (includeDisk A k).homotopical_pull _
  extension_derives := e.homotopical_E
  Q_derives := e.homotopical_Q
  R_derives := e.homotopical_R
  q_weakEquivalence := e.weakEq_replacementMap

variable [AdmitsExtension C]

theorem bijective_transport_map (k : A.Key)
    {X Y : SplitDiagram (AtlasContexts A.withDisk) C}
    (x : ExtendedFromDisk A X.activeCat) (y : (contextEnvironment A.withDisk).IsLocal Y.activeCat) :
    Function.Bijective ((includeDisk A k).derivedPull.map (x := X) (y := Y)) :=
  let e := segalExtension C A k
  (extensionAdjunction e).bijective (x := X) (y := Y) (e.we_onDisk x) (e.we_eta y)

theorem unchain_iso (k : A.Key)
    {X Y : SplitDiagram (AtlasContexts A.withDisk) C}
    (x : ExtendedFromDisk A X.activeCat) (y : ExtendedFromDisk A Y.activeCat)
    {f : DerivedHom X Y} (w : IsIso ((includeDisk A k).derivedPull f)) : IsIso f := by
  obtain ⟨a, ha⟩ :=
    (bijective_transport_map k y x.prism_local).2 (inv ((includeDisk A k).derivedPull f))
  exact ⟨a, (bijective_transport_map k x x.prism_local).1 (by
    rw [HoAction.comp, HoAction.id, ha, IsIso.hom_inv_id]),
    (bijective_transport_map k y y.prism_local).1 (by
    rw [HoAction.comp, HoAction.id, ha, IsIso.inv_hom_id])⟩

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local instance] DGCat.relativeDK
variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [AdmitsExtension DGCat]

def UnderlyingProperty {I J : Type} [SmallCategory J] [HasProjections J] (r : I → J)
    (P : MorphismProperty (SplitDiagram J DGCat)) : MorphismProperty (MarkedDiagram r) :=
  fun _ _ f => P f.base

variable {I : Type} (r : I → AtlasContexts diskAtlas) (k : A.Key)
  {X Y : MarkedDiagram ((morningAtlasContexts A k).obj ∘ r)}

theorem bijective_pull_map (x : ExtendedFromDisk A X.base.activeCat)
    (y : (contextEnvironment A.withDisk).IsLocal Y.base.activeCat) :
    Function.Bijective ((MarkedDiagram.derives_pull r (includeDisk A k)).map (x := X) (y := Y)) :=
  let e := segalExtension DGCat A k
  MarkedDiagram.pass r (includeDisk A k) (extensionAdjunction e) (e.we_onDisk x) (e.we_eta y)

theorem generatedBy_flagged
    (P : MorphismProperty (SplitDiagram (AtlasContexts diskAtlas) DGCat))
    (Q : MorphismProperty (SplitDiagram (AtlasContexts A.withDisk) DGCat))
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), P f → Q ((segalExtension DGCat A k).E.map f))
    (x : ExtendedFromDisk A X.base.activeCat) (y : ExtendedFromDisk A Y.base.activeCat)
      {b : DerivedHom X Y}
    (s : GeneratedBy (UnderlyingProperty r P) ((MarkedDiagram.derives_pull r (includeDisk A k)).map
          b)) :
    GeneratedBy (UnderlyingProperty _ Q) b :=
  let e := segalExtension DGCat A k
  ((extensionAdjunction e).labelTransport (objectFamilies_calm r)).generatedBy_source
    (P := UnderlyingProperty r P) (Q := UnderlyingProperty _ Q) b
    (fun _ _ f => h f.base)
    (e.we_eta x.prism_local) (e.we_eta y.prism_local)
    (e.we_onDisk x) (e.we_onDisk y) s

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function
open OAI.CategoryTheory.DG.GradedTruncation

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

def mapDegree {X Y : Cochain} (d : Degree) (f : Morita.CohomologyMap X Y) :
    GradedPiece d X → GradedPiece d Y :=
  fun x => ⟨f x.val, f.map_degree x.property⟩

theorem mapDegree_strict {A B : DGCat} (f : A ⟶ B) (i j) (d : Degree) :
    mapDegree d ((MarkedDG.strict f).map (i := i) (j := j)) = send d (f.map i j) :=
  funext fun _ => Subtype.ext (MarkedDG.strict_map ..)

namespace Evaluation
variable {A : Type*} [Category* A] [Relative A]
  (U : Evaluation A) (p q : U.Spot)
  {x y z : A} (d : Degree)

theorem hint_bij_ho (f : x ⟶ y)
    (e : Bijective (mapDegree d ((U.evaluate.map f).map (i := U.label p x) (j := U.label q x)))) :
    Bijective (mapDegree d (U.mapClass p q (ho f))) := by
  refine ⟨fun u v h => e.1 (Subtype.ext (ArrowMonoid.tag_inj ?_)), ?_⟩
  · apply (U.tag q f).isUnit.mul_right_cancel
    change ArrowMonoid.tag ((U.evaluate.map f).map u.val) * _ = ArrowMonoid.tag
      ((U.evaluate.map f).map v.val) * _
    rw [← MarkedDG.Hom.monoidMap_tag, ← MarkedDG.Hom.monoidMap_tag]

    rw [← U.mapClass_strict p q _ u.val, ← U.mapClass_strict p q _ v.val]
    rw [show U.mapClass p q (ho f) u.val = U.mapClass p q (ho f) v.val from congrArg Subtype.val h]
  · intro v
    obtain ⟨a, ea⟩ := U.say p f
    obtain ⟨b, eb⟩ := U.say q f
    have g : Morita.Homogeneous d (b.inv ⋄ v.val ⋄ a.val) := by
      simpa only [zero_add, add_zero] using b.inv_degree.mul (v.property.mul a.degree)
    obtain ⟨u, h⟩ := e.2 ⟨_, g⟩
    refine ⟨u, Subtype.ext (ArrowMonoid.tag_inj ?_)⟩
    apply (U.tag p f).isUnit.mul_left_cancel
    change _ * U.tagClass p q (U.mapClass p q (ho f) u.val) = _ * ArrowMonoid.tag v.val
    rw [U.mapClass_strict]
    have m : (U.evaluate.map f).map u.val = _ := congrArg Subtype.val h
    change (U.evaluate.map f).map u.val = b.inv ⋄ v.val ⋄ a.val at m
    rw [tagClass, MarkedDG.Hom.monoidMap_tag, m, ArrowMonoid.tag_mul, ArrowMonoid.tag_mul]
    rw [← ea, ← eb, mul_assoc]
    rw [ArrowUnit.val_ofIso b, ← ArrowMonoid.tag_mul b.val b.inv, b.inverse_laws.1,
        ArrowMonoid.tag_one, mul_one]
    rfl

theorem hint_comp (a : DerivedHom x y) (b : DerivedHom y z) :
    mapDegree d (U.mapClass p q (a ≫ b)) =
      mapDegree d (U.mapClass p q b) ∘ mapDegree d (U.mapClass p q a) :=
  funext fun _ => Subtype.ext (U.mapClass_comp ..)

theorem hint_id :
    mapDegree d (U.mapClass p q (𝟙 (Ho.of x))) = id :=
  funext fun _ => Subtype.ext (U.mapClass_id ..)

theorem hint_iso (a : DerivedHom x y) [IsIso a] :
    Bijective (mapDegree d (U.mapClass p q a)) := by
  constructor
  · have k := U.hint_comp p q d a (inv a)
    rw [IsIso.hom_inv_id, hint_id] at k
    exact Function.LeftInverse.injective (congrFun k.symm)
  · have k := U.hint_comp p q d (inv a) a
    rw [IsIso.inv_hom_id, hint_id] at k
    exact fun v => ⟨_, congrFun k.symm v⟩

end Evaluation

variable {I J : Type} [SmallCategory J] [HasProjections J]

def smoothly : MorphismProperty (SplitDiagram J DGCat) :=
  fun _ _ f => ∀ x, ZeroQuantumEquiv (f.app x)

section
variable {r : I → J} {X Y : MarkedDiagram r}

abbrev GeneratedPointwise (a : DerivedHom X Y) : Prop :=
  GeneratedBy (UnderlyingProperty r smoothly) a

theorem generatedPointwise_mapDegree {a : DerivedHom X Y} (h : GeneratedPointwise a) {x : J}
    (p q : MarkedDiagram.Spot r x)
    (d : Degree) (hd : d.2 = 0) :
    Bijective (mapDegree d ((MarkedDiagram.watch r x).mapClass p q a)) := by
  induction h with
  | arrow e =>
    refine (MarkedDiagram.watch r x).hint_bij_ho p q d _ ?_
    change Bijective (mapDegree d ((MarkedDG.strict _).map (i := _) (j := _)))
    rw [mapDegree_strict]
    exact (e x).fullyFaithfulAtZero _ _ d hd
  | we w =>
    have := w.isIso
    exact (MarkedDiagram.watch r x).hint_iso ..
  | back w => exact (MarkedDiagram.watch r x).hint_iso ..
  | comp _ _ a b =>
    rw [Evaluation.hint_comp]
    exact b.comp a

theorem generatedPointwise_positive {a : DerivedHom X Y} (h : GeneratedPointwise a) (x : J) :
    QuadrantSupported (X.base.obj x) ↔ QuadrantSupported (Y.base.obj x) := by
  induction h with
  | arrow e => exact iff_of_true (e x).source (e x).target
  | we w => exact quadrant.supported_sends (w x)
  | back w => exact (quadrant.supported_sends (w x)).symm
  | comp _ _ a b => exact a.trans b

end
variable {A : Atlas}
  [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
    [AdmitsExtension DGCat]
  (r : I → AtlasContexts diskAtlas) (k : A.Key)
  {X Y : MarkedDiagram ((morningAtlasContexts A k).obj ∘ r)}

theorem generatedPointwise_includeDisk
    (x : ExtendedFromDisk A X.base.activeCat) (y : ExtendedFromDisk A Y.base.activeCat)
      {b : DerivedHom X Y}
    (s : GeneratedPointwise ((MarkedDiagram.derives_pull r (includeDisk A k)).map b)) :
    GeneratedPointwise b :=
  generatedBy_flagged r k smoothly smoothly
    (fun _ _ _ h => zeroQuantumEquiv_prismExtension (segalExtension DGCat A k).toPrismExtension h)
    x y s

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [Relative C] {A : Atlas}

variable [MonoidalCategory C] [SymmetricCategory C]
open OAI.CategoryTheory.DG.PrismAction OAI.CategoryTheory.DG.SplitDiagram

theorem reflectionFunctor_preservesCuts (n : Reflections A) : PreservesCuts (reflectionFunctor n) :=
  (reflectionFunctorTrim n).preservesSlots.toPreservesCuts

theorem reflect_commutes (n : Reflections A) :
    (contextEnvironment A).Commutes (contextEnvironment A) (reflectionFunctor_preservesCuts n).activeCat :=
  SplitPrismAction.commutes_activeCat (reflect n).change.commutes_prismAction _

theorem includeDirect_preservesCuts (n : Reflections A) : PreservesCuts (includeDirect n) :=
  (includeDirectTrim n).preservesSlots.toPreservesCuts

/-- An arrow X → X shadowed. -/
abbrev DerivedReflection (n : Reflections A) (X : SplitDiagram (AtlasContexts A) C) :=
  DerivedHom X ((reflectionFunctor_preservesCuts n).pullObj X)

variable {n : Reflections A}

section Here
variable {X Y Z : SplitDiagram (AtlasContexts A) C}
    (x : DerivedReflection n X) (y : DerivedReflection n Y) (z : DerivedReflection n Z)

def ReflectionEquivariant (f : DerivedHom X Y) : Prop := f ≫ y = x ≫ (reflectionFunctor_preservesCuts n).derivedPull f

lemma ReflectionEquivariant.comp {f : DerivedHom X Y} {g : DerivedHom Y Z}
    (hf : ReflectionEquivariant x y f) (hg : ReflectionEquivariant y z g) :
    ReflectionEquivariant x z (f ≫ g) := by
  unfold ReflectionEquivariant at *
  rw [HoAction.comp, assoc, hg, ← assoc, hf, assoc]

lemma ReflectionEquivariant.inv {f : DerivedHom X Y} [IsIso f] (hf : ReflectionEquivariant x y f) :
    ReflectionEquivariant y x (CategoryTheory.inv f) := by
  unfold ReflectionEquivariant at *
  rw [← cancel_epi f, IsIso.hom_inv_id_assoc, ← assoc, hf, assoc,
    ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, comp_id]

end Here

abbrev signedAction (X : SplitDiagram (ReflectionContexts n) C) :
    DerivedReflection n ((includeDirect_preservesCuts n).pullObj X) :=
  ho (((includeDirect_preservesCuts n).pullNat C ((reflectionFunctor_preservesCuts n).comp (includeDirect_preservesCuts n))
    (turn n) (active_turn n)).app X)

lemma reflectionContexts_reflectionEquivariant {X Y : SplitDiagram (ReflectionContexts n) C}
    (f : DerivedHom X Y) :
    ReflectionEquivariant (signedAction X) (signedAction Y)
      ((includeDirect_preservesCuts n).derivedPull f) := by
  unfold ReflectionEquivariant
  rw [← PreservesCuts.comp_derivedPull]
  refine HoAction.natural _ _ signedAction ?_ f
  intro _ _ g
  rw [PreservesCuts.derivedPull_ho, PreservesCuts.derivedPull_ho]
  exact (ho_comp ..).symm.trans
    ((congrArg ho (((includeDirect_preservesCuts n).pullNat C ((reflectionFunctor_preservesCuts n).comp (includeDirect_preservesCuts n))
      (turn n) (active_turn n)).naturality g)).trans (ho_comp ..))

variable (k : A.Key) {X Y : SplitDiagram (AtlasContexts A.withDisk) C}

abbrev restrictAction (x : DerivedReflection n.withDisk X) :
    DerivedReflection diskReflections ((includeDisk A k).pullObj X) :=
  (includeDisk A k).derivedPull x

lemma restrictAction_eq (x : DerivedReflection n.withDisk X) (f : DerivedHom X Y) :
    (includeDisk A k).derivedPull (x ≫ (reflectionFunctor_preservesCuts n.withDisk).derivedPull f) =
      restrictAction k x ≫ (reflectionFunctor_preservesCuts diskReflections).derivedPull
        ((includeDisk A k).derivedPull f) := by
  rw [HoAction.comp, ← PreservesCuts.comp_derivedPull, ← PreservesCuts.comp_derivedPull]

lemma ReflectionEquivariant.restrictAction {x : DerivedReflection n.withDisk X}
    {y : DerivedReflection n.withDisk Y}
    {f : DerivedHom X Y} (h : ReflectionEquivariant x y f) :
    ReflectionEquivariant (restrictAction k x) (restrictAction k y)
      ((includeDisk A k).derivedPull f) := by
  unfold ReflectionEquivariant at *
  rw [← restrictAction_eq k x f, ← h, HoAction.comp]

variable [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C] [AdmitsExtension C]

lemma reflectionEquivariant_iff (wx : ExtendedFromDisk A X.activeCat)
    (hy : (contextEnvironment A.withDisk).IsLocal Y.activeCat)
    (x : DerivedReflection n.withDisk X) (y : DerivedReflection n.withDisk Y) (f : DerivedHom X Y) :
    ReflectionEquivariant x y f ↔ ReflectionEquivariant (restrictAction k x) (restrictAction k y)
      ((includeDisk A k).derivedPull f) := by
  refine ⟨ReflectionEquivariant.restrictAction k, fun h => ?_⟩
  have g :
      (contextEnvironment A.withDisk).IsLocal ((reflectionFunctor_preservesCuts n.withDisk).pullObj Y).activeCat :=
    hy.res (reflect_commutes _)
  apply (bijective_transport_map k wx g).1
  rw [restrictAction_eq, HoAction.comp]
  exact h

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [HasProjections I] [HasProjections J] [HasProjections K]
  {C : Type*} [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
  {u : I ⥤ J}

structure RestrictionIso (p : PreservesCuts u) (X : SplitDiagram I C) (Y : SplitDiagram J C) where
  arrow : DerivedHom (p.pullObj Y) X
  [iso : IsIso arrow]

attribute [instance] RestrictionIso.iso

namespace RestrictionIso
variable {X X' X'' : SplitDiagram I C} {Y Y' Y'' : SplitDiagram J C}
  {p : PreservesCuts u}
  (r : RestrictionIso p X Y) (s : RestrictionIso p X' Y') (t : RestrictionIso p X'' Y'')

/-- Horizontal maps compatible through restriction. -/
def Commutes (f : DerivedHom X X') (g : DerivedHom Y Y') : Prop :=
  p.derivedPull g ≫ s.arrow = r.arrow ≫ f

section
variable {r s t}
  {f : DerivedHom X X'} {g : DerivedHom Y Y'} {f' : DerivedHom X' X''} {g' : DerivedHom Y' Y''}

lemma Commutes.comp (h : r.Commutes s f g) (k : s.Commutes t f' g') :
    r.Commutes t (f ≫ f') (g ≫ g') := by
  unfold Commutes at *
  rw [HoAction.comp, assoc, k, ← assoc, h, assoc]

lemma Commutes.inv (h : r.Commutes s f g) [IsIso f] [IsIso g] :
    s.Commutes r (inv f) (inv g) := by
  unfold Commutes at *
  rw [← cancel_epi (p.derivedPull g), ← assoc, ← HoAction.comp,
    IsIso.hom_inv_id, HoAction.id, id_comp, ← assoc, h, assoc, IsIso.hom_inv_id, comp_id]

lemma Commutes.isIso_transport (h : r.Commutes s f g) [IsIso f] : IsIso (p.derivedPull g) :=
  IsIso.of_isIso_fac_right h

lemma Commutes.eq {g₂ : DerivedHom Y Y'} (h : r.Commutes s f g) (k : r.Commutes s f g₂)
    (i : Function.Injective (p.derivedPull.map (x := Y) (y := Y'))) :
    g = g₂ :=
  i ((cancel_mono s.arrow).mp (Eq.trans h k.symm))

lemma Commutes.isIso_target (h : r.Commutes s f g) [IsIso f]
    (reflect : ∀ g' : DerivedHom Y Y', IsIso (p.derivedPull g') → IsIso g') :
    IsIso g :=
  reflect _ h.isIso_transport

end

lemma exists_commutes (i : Function.Surjective (p.derivedPull.map (x := Y) (y := Y')))
    (f : DerivedHom X X') : ∃ g, r.Commutes s f g := by
  obtain ⟨g, h⟩ := i (r.arrow ≫ f ≫ inv s.arrow)
  exact ⟨g, by rw [Commutes, h, assoc, assoc, IsIso.inv_hom_id, comp_id]⟩

def refl (p : PreservesCuts u) (Y : SplitDiagram J C) : RestrictionIso p (p.pullObj Y) Y :=
  { arrow := 𝟙 _ }

def comp {v : J ⥤ K} {q : PreservesCuts v} {Z : SplitDiagram K C} (a : RestrictionIso q Y Z) :
    RestrictionIso (p.comp q) X Z where
  arrow := p.derivedPull a.arrow ≫ r.arrow
  iso := by change IsIso (p.derivedPull a.arrow ≫ r.arrow); infer_instance

variable {D : Type*} [Category* D] [Relative D] [MonoidalCategory D] [SymmetricCategory D]
  {F : C ⥤ D} [F.Braided] (d : Homotopical F)

def post : RestrictionIso p (postObj F X) (postObj F Y) where
  arrow := d.hoPostSplit r.arrow
  iso := d.hoPostSplit.isIso r.arrow

lemma Commutes.post {r s} {f : DerivedHom X X'} {g : DerivedHom Y Y'}
    (h : Commutes (p := p) r s f g) :
    (r.post d).Commutes (s.post d) (d.hoPostSplit f) (d.hoPostSplit g) := by
  unfold Commutes at *
  rw [d.drag_hoPostSplit]
  change d.hoPostSplit (p.derivedPull g) ≫ d.hoPostSplit s.arrow = d.hoPostSplit r.arrow ≫
    d.hoPostSplit f
  rw [← HoAction.comp, h, HoAction.comp]

end RestrictionIso

variable [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C] [AdmitsExtension C]
  {A : Atlas} {k : A.Key}
  {X₀ Y₀ : SplitDiagram (AtlasContexts diskAtlas) C} {X Y : SplitDiagram
      (AtlasContexts A.withDisk) C}

namespace RestrictionIso
variable (r : RestrictionIso (includeDisk A k) X₀ X) (s : RestrictionIso (includeDisk A k) Y₀ Y)
  (x : ExtendedFromDisk A X.activeCat) (y : ExtendedFromDisk A Y.activeCat)

def liftMap (f : DerivedHom X₀ Y₀) : DerivedHom X Y :=
  (r.exists_commutes s (bijective_transport_map k x y.prism_local).2 f).choose

lemma commutes_liftMap (f : DerivedHom X₀ Y₀) : r.Commutes s f (r.liftMap s x y f) :=
  (r.exists_commutes s (bijective_transport_map k x y.prism_local).2 f).choose_spec

lemma Commutes.same {r : RestrictionIso (includeDisk A k) X₀ X}
    {s : RestrictionIso (includeDisk A k) Y₀ Y}
    {f : DerivedHom X₀ Y₀} {g g' : DerivedHom X Y}
    (h : r.Commutes s f g) (h' : r.Commutes s f g')
    (x : ExtendedFromDisk A X.activeCat) (y : ExtendedFromDisk A Y.activeCat) :
    g = g' :=
  h.eq h' (bijective_transport_map k x y.prism_local).1

instance (f : DerivedHom X₀ Y₀) [IsIso f] : IsIso (r.liftMap s x y f) :=
  (r.commutes_liftMap s x y f).isIso_target (fun _ => unchain_iso k x y)

end RestrictionIso

variable (A k)

def extendFromDisk (X : SplitDiagram (AtlasContexts diskAtlas) C) :
    SplitDiagram (AtlasContexts A.withDisk) C :=
  (segalExtension C A k).E.obj X

def extendFromDiskRestrictionIso (x : (contextEnvironment diskAtlas).IsLocal X₀.activeCat) :
    RestrictionIso (includeDisk A k) X₀ (extendFromDisk A k X₀) :=
  have : IsIso ((segalExtension C A k).arrow X₀) := SegalExtension.arrow_iso _ x
  { arrow := inv ((segalExtension C A k).arrow X₀)
    iso := IsIso.inv_isIso }

lemma extension_extendedFromDisk (x : (contextEnvironment diskAtlas).IsLocal X₀.activeCat) :
    ExtendedFromDisk A (extendFromDisk A k X₀).activeCat :=
  (segalExtension C A k).extendedFromDisk x

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram
namespace RestrictionIso

variable {I J : Type} [SmallCategory I] [SmallCategory J] [HasProjections I] [HasProjections J]
  {u : I ⥤ J} {p : PreservesCuts u}
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
  {C₁ : Type*} [Category* C₁] [MonoidalCategory C₁] [SymmetricCategory C₁]
  {C₂ : Type*} [Category* C₂] [MonoidalCategory C₂] [SymmetricCategory C₂]
  {F G : C ⥤ D}
  {F₁ : C ⥤ C₁} {G₁ : C ⥤ C₂}
  {F₂ : C₁ ⥤ D} {G₂ : C₂ ⥤ D}
  [F.Braided] [G.Braided] [F₁.Braided] [G₁.Braided] [F₂.Braided] [G₂.Braided]
  [Relative C] [Relative D] [Relative C₁] [Relative C₂]
  {X X' : SplitDiagram I C} {Y Y' : SplitDiagram J C}
  (r : RestrictionIso p X Y)

lemma commutes_postNat (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
    (d : Homotopical F) (e : Homotopical G) :
    (r.post d).Commutes (r.post e) (ho (postNat τ X)) (ho (postNat τ Y)) := by
  rw [Commutes, PreservesCuts.derivedPull_ho]
  exact (postNat_derivedPost τ d e r.arrow).symm

def app (x : I) : DerivedHom (Y.obj (u.obj x)) (X.obj x) :=
  derivedEval x r.arrow

instance (x : I) : IsIso (r.app x) :=
  (derivedEval x).isIso _

@[reassoc]
lemma Commutes.app {r : RestrictionIso p X Y} {s : RestrictionIso p X' Y'}
    {f : DerivedHom X X'} {g : DerivedHom Y Y'} (h : r.Commutes s f g) (x : I) :
    derivedEval (u.obj x) g ≫ s.app x = r.app x ≫ derivedEval x f := by
  have e := congrArg (derivedEval x).map h
  rw [HoAction.comp, HoAction.comp, PreservesCuts.derivedEval_derivedPull] at e
  exact e

lemma app_post (d : Homotopical F) (x : I) :
    (r.post d).app x = d.map (r.app x) :=
  d.view_hoPostSplit ..

variable [HasInitialNullary I] [HasInitialNullary J]

def pointed (a : Pointing X) (b : Pointing Y) : RestrictionIso p a.pointed b.pointed where
  arrow := (b.pull p).lift a r.arrow
  iso := inferInstanceAs (IsIso ((b.pull p).lift a r.arrow))

lemma Commutes.place_comparison {r : RestrictionIso p X Y} {s : RestrictionIso p X' Y'}
    {f : DerivedHom X X'} {g : DerivedHom Y Y'} (h : r.Commutes s f g)
    (a : Pointing X) (b : Pointing Y) (c : Pointing X') (d : Pointing Y') :
    (r.pointed a b).Commutes (s.pointed c d) (a.lift c f) (b.lift d g) := by
  have e := congrArg ((b.pull p).lift c) h
  rw [Pointing.lift_comp _ (d.pull p), Pointing.lift_comp _ a, Pointing.lift_derivedPull] at e
  exact e

attribute [local instance] DGCat.relativeDK

variable {X X' : SplitDiagram I DGCat} {Y Y' : SplitDiagram J DGCat}

def endomorphisms (r : RestrictionIso p X Y) (a : Pointing X) (b : Pointing Y) :
    RestrictionIso p a.endAlgebra b.endAlgebra :=
  (r.pointed a b).post Pointing.endAlg_preservesDK

lemma Commutes.whiskerLabels {r : RestrictionIso p X Y} {s : RestrictionIso p X' Y'}
    {f : DerivedHom X X'} {g : DerivedHom Y Y'} (h : r.Commutes s f g)
    (a : Pointing X) (b : Pointing Y) (c : Pointing X') (d : Pointing Y') :
    (r.endomorphisms a b).Commutes (s.endomorphisms c d) (a.derivedEnd c f) (b.derivedEnd d g) :=
  (h.place_comparison a b c d).post _

omit [HasInitialNullary J] in
lemma app_endomorphisms (r : RestrictionIso p X Y) (a : Pointing X) (b : Pointing Y) (x : I) :
    (r.endomorphisms a b).app x = derivedEval x ((b.pull p).derivedEnd a r.arrow) := by
  rw [Pointing.derivedEval_derivedEnd]
  exact (r.pointed a b).app_post Pointing.endAlg_preservesDK x

end RestrictionIso
end Holonomy

end

end OAI.Geometry.ExoticSphere
