import OAI.CategoryTheory.DG.PrismWeights
import OAI.CategoryTheory.DG.RestrictionEquivalence
import OAI.Geometry.Manifold.Collars.CollarEquivalences
import OAI.Geometry.Skein.SpatialAlgebra.Envelope

/-!
A small system of chamber representatives gives an equivalent spatial index and detects disk
density.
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

abbrev smallPalette (h : PhaseMode) := extendByDisk h Manifold.Collars.ManifoldCodes.representative

abbrev smallSignatures (h : PhaseMode) := plain (smallPalette h)

namespace SmallSignatures
variable (a : Color (allSignatures h) P)

/-- Representative color. -/
def smallColor : Color (smallSignatures h) P where
  i := some (Manifold.Collars.ManifoldCodes.encodePiece a.chamber)
  signature p := (Manifold.Collars.ManifoldCodes.collarEquiv a.chamber).pull (a.signature p)
  allowed _ := trivial
  pp := Filter.Eventually.mono a.pp (fun _ k => (Manifold.Collars.ManifoldCodes.collarEquiv _).pull_family k)

/-- Representative color in the world. -/
abbrev fixColor : Color (allSignatures h) P :=
  (ambientSignatures (smallPalette h)).color (smallColor a)

def lo : SpatialAlgebra.Unary a (fixColor a) :=
  plainOperationFamily (fun p => (Manifold.Collars.ManifoldCodes.collarEquiv _).pullOp
      (a.signature p) ())
    (Filter.Eventually.mono a.pp (fun _ k => (Manifold.Collars.ManifoldCodes.collarEquiv
            _).pullOp_family k ()))

def hi : SpatialAlgebra.Unary (fixColor a) a :=
  plainOperationFamily (fun p => (Manifold.Collars.ManifoldCodes.collarEquiv _).pushOp
      (a.signature p) ())
    (Filter.Eventually.mono a.pp (fun _ k => (Manifold.Collars.ManifoldCodes.collarEquiv
            _).pushOp_family k ()))

private lemma short {a b : Color (allSignatures h) P} (x : SpatialAlgebra.Unary a b)
    (y : SpatialAlgebra.Unary b a)
    (e : ∀ p, (y.embedding p).f ∘ (x.embedding p).f = id)
    (g : ∀ p, (x.legAt p).gauge = 1)
    (h : ∀ p, (y.legAt p).gauge = 1) :
    x.seq y = Unary.id _ := by
  refine OperationFamily.ext (fun p => Insertion.eq_unit ?_ ?_) rfl
  · change ((x.seq y).embedding p).f = id
    rw [Unary.embedding_seq]; exact e p
  · change ((x.seq y).legAt p).gauge = 1
    rw [Unary.legAt_seq]
    change _ ∘ _ * _ = _
    rw [h, g, mul_one]
    rfl

lemma rising : (lo a).seq (hi a) = Unary.id _ :=
  short _ _ (fun _ => (Manifold.Collars.ManifoldCodes.collarEquiv _).inside.self_comp_symm)
    (fun _ => rfl) (fun _ => rfl)

lemma setting : (hi a).seq (lo a) = Unary.id _ :=
  short _ _ (fun _ => (Manifold.Collars.ManifoldCodes.collarEquiv _).inside.symm_comp_self)
    (fun _ => rfl) (fun _ => rfl)

variable (x : Index (allSignatures h))

def representative : Index (smallSignatures h) :=
  Index.atCell ⟨_, fun i => smallColor (x.colors i)⟩

open Index

def representativeIso : (enter (smallPalette h)).obj (representative x) ≅ x where
  hom := unaryTuple (x := x.recolor (fixColor ∘ x.colors)) (fun i => hi (x.colors i))
  inv := unaryTuple (x := x) (fun i => lo (x.colors i))
  hom_inv_id := by
    erw [← unaryTuple_seq, funext (fun i => setting (x.colors i))]
    exact unaryTuple_id _
  inv_hom_id := by
    rw [← unaryTuple_seq, funext (fun i => rising (x.colors i))]
    exact unaryTuple_id _

lemma spot_step (r : P ⟶ x.cell) :
    (representativeIso x).hom ≫ x.step r =
      (enter (smallPalette h)).map ((representative x).step r) ≫
        (representativeIso (x.pull r)).hom :=
  unaryTuple_step (x := x.recolor (fixColor ∘ x.colors)) (fun i => hi (x.colors i)) r

end SmallSignatures

instance enter_equivalence (h : PhaseMode) : (enter (smallPalette h)).IsEquivalence where
  faithful := (ambientSignatures (smallPalette h)).ff.faithful
  full := (ambientSignatures (smallPalette h)).ff.full
  essSurj := ⟨fun x => ⟨SmallSignatures.representative x, ⟨SmallSignatures.representativeIso x⟩⟩⟩

lemma tight_enter (U : Signatures h) : PreservesSlots (enter U) :=
  (ambientSignatures _).tight

instance isEquivalence_restrictSignatures (h : PhaseMode) :
    (restrictSignatures (smallSignatures h)).IsEquivalence :=
  (tight_enter (smallPalette h)).isEquivalence_pull

lemma weakEq_restrictSignatures_iff {F G : GlobalDiagram h} (f : F ⟶ G) :
    WeakEq ((restrictSignatures (smallSignatures h)).map f) ↔ WeakEq f :=
  (tight_enter (smallPalette h)).weakEq_pull_iff f

lemma labelsEssSurj_of_smallSignatures {F : GlobalDiagram h}
    (p : LabelsEssSurj ((restrictSignatures (smallSignatures h)).obj F)) : LabelsEssSurj F := by
  rw [← weakEq_labelInclusion, ← weakEq_restrictSignatures_iff]
  refine fun x => ⟨qff_inducedInclusion _, fun b => ?_⟩
  obtain ⟨n, e⟩ := p x b
  erw [mark_restrictSignatures] at e
  exact ⟨_, e⟩

namespace SmallSignatures
variable (x : Index (allSignatures h))

def envRepresentativeIso :
    (ambientInclusion (smallPalette h)).obj ⟨representative x⟩ ≅
      (⟨x⟩ : Envelope (allSignatures h)) :=
  ActiveCat.ofIso (representativeIso x)

lemma there_step (r : P ⟶ x.cell) :
    (envRepresentativeIso x).hom ≫ Envelope.step _ r =
      (ambientInclusion (smallPalette h)).map (Envelope.step ⟨representative x⟩ r) ≫
        (envRepresentativeIso (x.pull r)).hom :=
  ActiveCat.Hom.ext (spot_step x r)

end SmallSignatures

open SmallSignatures

lemma prismLocal_smallSignatures_iff (F : GlobalDiagram h) :
    PrismLocal ((restrictSignatures (smallSignatures h)).obj F) ↔ PrismLocal F := by
  constructor
  · intro w x P r
    change WeakEq (F.activeCat.map (Envelope.step ⟨x⟩ r))
    rw [← WeakEq.right (WeakEq.iso (F.activeCat.map (envRepresentativeIso x).hom)),
      ← F.activeCat.map_comp, there_step, F.activeCat.map_comp]
    refine WeakEq.comp ?_ (WeakEq.iso _)
    exact w (representative x) r
  · intro w x P r; exact w ((enter (smallPalette h)).obj x) r

lemma isLocal_smallSignatures_iff (F : GlobalDiagram h) :
    IsLocal ((restrictSignatures (smallSignatures h)).obj F) ↔ IsLocal F :=
  ⟨fun s => ⟨((tight_enter (smallPalette h)).segal_pull_iff F).mp s.segal,
    (prismLocal_smallSignatures_iff F).mp s.prismLocal, labelsEssSurj_of_smallSignatures s.labelsEssSurj⟩, fun s => s.restrictSignatures _⟩

variable {U : Signatures h}

def SignatureInclusion.envFullyFaithful (s : SignatureInclusion U) :
    (s.tight.activeCat).FullyFaithful where
  preimage f := ⟨s.ff.preimage f.underlying, by
    rw [Index.active_iff]
    exact (Index.active_iff f.underlying).mp f.active⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

def ambientInclusionFF (U : Signatures h) : (ambientInclusion U).FullyFaithful :=
  (ambientSignatures U).envFullyFaithful

instance ambientInclusion_equivalence (h : PhaseMode) :
    (ambientInclusion (smallPalette h)).IsEquivalence where
  faithful := (ambientInclusionFF _).faithful
  full := (ambientInclusionFF _).full
  essSurj := ⟨fun y => ⟨_, ⟨envRepresentativeIso y.underlying⟩⟩⟩

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace CategoryTheory.DG

open _root_.CategoryTheory Category Functor
universe v u

variable {I J A B : Type} [SmallCategory I] [SmallCategory J]
  [SmallCategory A] [SmallCategory B]
  {C : Type u} [Category.{v} C] [Relative C]
  {X : I ⥤ C} {Y : J ⥤ C}
  {m : PrismAction I} {n : PrismAction J} {u : I ⥤ J}

namespace PrismAction

abbrev ReflectsRestriction (n : PrismAction J) (u : I ⥤ J) (Y : J ⥤ C) :=
  n.ReflectedLan u (Y := Y) (𝟙 _)

variable [PointwiseConservative C] [ExtendsLeft C] [Saturated C] [Finality C]

open Comma

lemma reflectsRestriction_iff (s : n.CompatibleJoin) (hy : n.IsLocal Y) :
    n.ReflectsRestriction u Y ↔ ∀ j,
      ComputesOn (snd u (n.rays j)) (n.rays j) (natTrans u (n.rays j)) Y := by
  rw [ReflectsRestriction, actionComma_iff s hy]
  refine forall_congr' fun j => ?_
  rw [actionCommaCocone, commaBaseChange, HoAction.id, id_comp,
    ComputesOn, HocolimEquiv.test _ _ (hy.inverseUnit_cocone j)]
  rfl

lemma WeightFF.reflectsRestriction [HasPresheafModels C] (f : m.WeightFF u) (c : m.Commutes n u)
    (r : m.CompatibleJoin) (s : n.CompatibleJoin) {a : DerivedHom X (u ⋙ Y)}
    (g : n.ReflectedLan u a) : n.ReflectsRestriction u Y := by
  apply ((f.reflectedLan_unit c r g).reflectedLan_pre_iff r s (fun h => h.res c) _).mp
  rwa [comp_id]

variable [HasPresheafModels SmallSSet]

lemma WeightFF.actionComma (f : m.WeightFF u) (c : m.Commutes n u)
    (r : m.CompatibleJoin) (s : n.CompatibleJoin) (i : I) (j : J) :
    n.WeightTest (u.obj i) (snd u (n.rays j)) (natTrans u (n.rays j)) := by
  obtain ⟨Y, _, h⟩ := n.prismReflection_exists (discreteCorepresentable (u.obj i))
  rw [weightTest_iff h]
  exact (reflectsRestriction_iff s (h.isLocal s)).mp (f.reflectsRestriction c r s
    (h.reflectedLan (discreteCorepresentable.lan u i))) j

end PrismAction
end CategoryTheory.DG

namespace Geometry.Skein.SpatialAlgebra

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Functor
open EnhancedSewing PhasedTangle Envelope

universe u₁
variable {h : PhaseMode} {U : Signatures.{u₁} h} {T : Decorations U}
variable {P Q : Topology.Prism}
variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {y y' : I ⥤ Envelope T} {z z' : J ⥤ Envelope T}

private lemma swap {X X' : I ⥤ Type} {Y Y' : J ⥤ Type}
    {k : I ⥤ J} {f : X ⟶ k ⋙ Y} {g : X' ⟶ k ⋙ Y'}
    (a : X ⟶ X') [IsIso a] (b : Y ⟶ Y') [IsIso b]
    (e : f ≫ whiskerLeft k b = a ≫ g) :
    DiscreteHocolimEquiv k f ↔ DiscreteHocolimEquiv k g := by
  rw [← DiscreteHocolimEquiv.post_iff (Resolves.iso b), e, DiscreteHocolimEquiv.pre_iff
      (Resolves.iso a)]

private abbrev prismExtensionMap (a : y ⟶ y') : prismDiagram y ⟶ prismDiagram y' :=
  whiskerRight (a.prod (𝟙 _)) (extendPrism T)

private instance (a : y ⟶ y') [IsIso a] : IsIso (prismExtensionMap a) := by
  have : IsIso (a.prod (𝟙 (𝟭 Topology.Prismᵒᵖ))) := by
    refine ⟨(inv a).prod (𝟙 _),NatTrans.ext <| funext fun i => Prod.hom_ext ?_ (id_comp _),
      NatTrans.ext <| funext fun i => Prod.hom_ext ?_ (id_comp _)⟩
    · exact congrArg (fun t => t.app i.1) (IsIso.hom_inv_id a)
    · exact congrArg (fun t => t.app i.1) (IsIso.inv_hom_id a)
  exact inferInstanceAs (IsIso (whiskerRight ..))

lemma Envelope.matchesPrismExtension_square {k : I ⥤ J} {α : y ⟶ k ⋙ z} {β : y' ⟶ k ⋙ z'}
    (a : y ⟶ y') [IsIso a] (b : z ⟶ z') [IsIso b]
    (e : α ≫ whiskerLeft k b = a ≫ β) (x : Envelope T) :
    MatchesPrismExtension x k α ↔ MatchesPrismExtension x k β := by
  unfold MatchesPrismExtension MatchesRepresentable
  refine swap (whiskerRight (prismExtensionMap a) x.representable)
    (whiskerRight (prismExtensionMap b) x.representable) ?_
  refine NatTrans.ext <| funext fun i => ?_
  change x.representable.map ((extendPrism T).map _) ≫ x.representable.map ((extendPrism T).map _) =
      x.representable.map ((extendPrism T).map _) ≫ x.representable.map ((extendPrism T).map _)
  erw [← x.representable.map_comp, ← x.representable.map_comp, ← map_comp, ← map_comp]
  refine congrArg x.representable.map (congrArg (extendPrism T).map (Prod.hom_ext ?_ rfl))
  exact congrArg (fun t => t.app i.1) e

namespace Envelope

variable {h' : PhaseMode}
universe u₂
variable {U' : Signatures.{u₂} h'} {T' : Decorations U'} {u : Envelope T ⥤ Envelope T'}

/-- Vertical transport of representables. -/
def representableLift (u : Envelope T ⥤ Envelope T') (x : Envelope T) :
    x.representable ⟶ u ⋙ (u.obj x).representable where
  app _ := ↾(u.map)
  naturality _ _ _ := by ext; exact u.map_comp ..

instance [u.Full] [u.Faithful] (x : Envelope T) : IsIso (representableLift u x) := by
  have (y : Envelope T) : IsIso ((representableLift u x).app y) :=
    (isIso_iff_bijective _).mpr ⟨u.map_injective, u.map_surjective⟩
  exact NatIso.isIso_of_isIso_app _

variable (s : extendPrism T ⋙ u ≅ u.prod (𝟭 _) ⋙ extendPrism T')

private abbrev representablePrismMap (x : Envelope T) :
    extendPrism T ⋙ x.representable ⟶ (u.prod (𝟭 _) ⋙ extendPrism T') ⋙ (u.obj x).representable :=
  whiskerLeft (extendPrism T) (representableLift u x) ≫ whiskerRight s.hom (u.obj x).representable

private abbrev representableDiagramMap (x : Envelope T) (y : I ⥤ Envelope T) :
    prismDiagram y ⋙ x.representable ⟶ prismDiagram (y ⋙ u) ⋙ (u.obj x).representable :=
  whiskerLeft (y.prod (𝟭 _)) (representablePrismMap s x)

variable [u.Full] [u.Faithful]

private instance (x : Envelope T) : IsIso (representablePrismMap s x) := by
  unfold representablePrismMap
  infer_instance

private instance (x : Envelope T) (y : I ⥤ Envelope T) :
    IsIso (representableDiagramMap s x y) :=
  inferInstanceAs (IsIso (whiskerLeft _ _))

include s in
lemma matchesPrismExtension_whisker (x : Envelope T) (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    MatchesPrismExtension (u.obj x) k (z := z ⋙ u) (whiskerRight α u) ↔
      MatchesPrismExtension x k α := by
  unfold MatchesPrismExtension MatchesRepresentable
  refine (swap (representableDiagramMap s x y) (representableDiagramMap s x z) ?_).symm
  exact NatTrans.ext <| funext fun i =>
    (representablePrismMap s x).naturality ((α.prod (𝟙 (𝟭 Topology.Prismᵒᵖ))).app i)

lemma matchesPrismExtension_iso {x x' : Envelope T} (e : x ≅ x') (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    MatchesPrismExtension x k α ↔ MatchesPrismExtension x' k α := by
  let i : x.representable ≅ x'.representable := coyoneda.mapIso e.symm.op
  unfold MatchesPrismExtension MatchesRepresentable
  refine swap (whiskerLeft _ i.hom) (whiskerLeft _ i.hom)
      (NatTrans.ext <| funext fun _ => i.hom.naturality _)

end Envelope

lemma breadthTest_ambientInclusion {y : I ⥤ Envelope (plain U)} {z : J ⥤ Envelope (plain U)}
    (x : Envelope (plain U)) (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    MatchesPrismExtension ((ambientInclusion U).obj x) k (z := z ⋙ ambientInclusion U)
      (whiskerRight α (ambientInclusion U)) ↔ MatchesPrismExtension x k α :=
  letI := (ambientInclusionFF U).faithful
  letI := (ambientInclusionFF U).full
  matchesPrismExtension_whisker (u := ambientInclusion U) (Iso.refl _) x k α

universe v u

lemma matchSquare {A : Type u} [Category.{v} A]
    {C : Type*} [Category* C] [Relative C] (F : A ⥤ C)
    {k : I ⥤ J} {y y' : I ⥤ A} {z z' : J ⥤ A}
    {α : y ⟶ k ⋙ z} {β : y' ⟶ k ⋙ z'}
    (a : y ⟶ y') [IsIso a] (b : z ⟶ z') [IsIso b]
    (e : α ≫ whiskerLeft k b = a ≫ β) :
    HocolimEquiv k (Y := z ⋙ F) (ho (whiskerRight α F)) ↔
      HocolimEquiv k (Y := z' ⋙ F) (ho (whiskerRight β F)) := by
  have : IsIso (ho (whiskerRight a F)) := (WeakEq.iso _).isIso
  have : IsIso (ho (whiskerRight b F)) := (WeakEq.iso _).isIso
  rw [← HocolimEquiv.post_iff _ _ (ho (whiskerRight b F)), res_ho, ← ho_comp]
  erw [← whiskerRight_comp α (whiskerLeft k b), e, whiskerRight_comp, ho_comp,
    HocolimEquiv.pre_iff]

attribute [local instance] DGCat.relativeDK

variable {F : GlobalDiagram h}

abbrev DiskDensitySmallSignatures (F : GlobalDiagram h) :=
  (prismAction (smallSignatures h)).ReflectsRestriction
    (includeDisk h Manifold.Collars.ManifoldCodes.representative)
    ((restrictSignatures (smallSignatures h)).obj F).activeCat

variable {B : Type}

lemma includeDisk_commutes (R : B → Manifold.Collars.CollaredPiece 2) :
    (prismAction (diskSignatures h)).Commutes (prismAction (extendedSignatures h R))
      (includeDisk h R) :=
  ⟨Iso.refl _, fun _ _ => comp_id _⟩

lemma includeDisk_weightFF (R : B → Manifold.Collars.CollaredPiece 2) :
    (prismAction (diskSignatures h)).WeightFF (includeDisk h R) := by
  intro x y
  have := (addDiskCylinder (h := h) R).envFullyFaithful.full
  have := (addDiskCylinder (h := h) R).envFullyFaithful.faithful
  exact Resolves.iso (whiskerLeft ((prismAction _).rays y)
    (representableLift (includeDisk h R) x))

lemma PrismLocal.ambientInclusion_here (s : PrismLocal F) (V : Signatures.{0} h) :
    (prismAction (plain V)).IsLocal (ambientInclusion V ⋙ F.activeCat) :=
  fun x _ => s ((ambientInclusion V).obj x).underlying _

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Saturated DGCat] [Finality DGCat]

lemma RespectsDiskTests.generated [HasPresheafModels SmallSSet] (r : RespectsDiskTests F)
    (s : PrismLocal F) :
    Generated F := by
  refine ⟨r, fun R => ?_⟩
  apply (PrismAction.reflectsRestriction_iff (real_prismAction _) (s.ambientInclusion_here
        (extendByDisk h R))).mpr
  intro j
  let m := prismAction (extendedSignatures h R)
  let u := includeDisk h R
  let α := Comma.natTrans u (m.rays j)
  let g := ambientInclusion (extendByDisk h R)
  exact r _ (z := m.rays j ⋙ g) (whiskerRight α g)
    (fun a =>
      (breadthTest_ambientInclusion (u.obj a.small) _ α).mpr
        ((includeDisk_weightFF R).actionComma (includeDisk_commutes R)
          (real_prismAction _) (real_prismAction _) a.small j))

omit [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Saturated DGCat] [Finality DGCat] in
lemma diskCylinder_test (f : Grothendieck.GeneratedAtPoint (IndexedSubstitution.indexedCat
        (ColorsOverPrism (diskSignatures h))))
    {y : I ⥤ Envelope (smallSignatures h)} {z : J ⥤ Envelope (smallSignatures h)}
    (k : I ⥤ J) (α : y ⟶ k ⋙ z)
    (t : ∀ a : DiskTest h, MatchesPrismExtension
        ((includeDisk h Manifold.Collars.ManifoldCodes.representative).obj a.small) k α)
    (x : Envelope (diskSignatures h)) :
    (prismAction _).WeightTest ((includeDisk h Manifold.Collars.ManifoldCodes.representative).obj x)
      k α := by
  let p := x.cell.point
  let a : DiskTest h := {
    n := x.underlying.fiber.len
    signature i := (x.underlying.colors i).signature p
    fill i := Classical.choice ((x.underlying.colors i).allowed p)
  }
  let u := x.step (Topology.Prism.const Topology.Prism.unit p)
  have d : (prismAction _).locallyInverted u :=
    fun _ hg => f.activeLocal hg (Topology.Prism.const Topology.Prism.unit p).op _
  have v := (includeDisk_commutes Manifold.Collars.ManifoldCodes.representative).locallyInverted d
  exact (v.weightTest_iff (real_prismAction _) α).mpr (t a)

variable [HasPresheafModels DGCat]

omit [Saturated DGCat] in
lemma DiskDensitySmallSignatures.respectsDiskTests (m : DiskDensitySmallSignatures F)
    (f : Grothendieck.GeneratedAtPoint (IndexedSubstitution.indexedCat
          (ColorsOverPrism (diskSignatures h)))) :
    RespectsDiskTests F := by
  intro I J _ _ y z k α t
  let u := ambientInclusion (smallPalette h)
  let e := u.asEquivalence
  let y' := y ⋙ e.inverse
  let z' := z ⋙ e.inverse
  let β : y' ⟶ k ⋙ z' := whiskerRight α e.inverse
  let a : y' ⋙ u ≅ y := isoWhiskerLeft y e.counitIso
  let b : z' ⋙ u ≅ z := isoWhiskerLeft z e.counitIso
  let v : y' ⋙ u ⟶ k ⋙ z' ⋙ u := whiskerRight β u
  have w : v ≫ whiskerLeft k b.hom = a.hom ≫ α :=
    NatTrans.ext <| funext fun i => e.counit.naturality (α.app i)
  have p (c : DiskTest h) :
      MatchesPrismExtension ((includeDisk h Manifold.Collars.ManifoldCodes.representative).obj
          c.small) k β :=
    (breadthTest_ambientInclusion _ k β).mp ((matchesPrismExtension_square a.hom b.hom w _).mpr (t c))
  apply (matchSquare F.activeCat a.hom b.hom w).mp
  exact PrismAction.ReflectedLan.computes m β (diskCylinder_test f k β p)

lemma generated_iff_diskDensitySmallSignatures [HasPresheafModels SmallSSet]
    (f : Grothendieck.GeneratedAtPoint (IndexedSubstitution.indexedCat
          (ColorsOverPrism (diskSignatures h)))) (s : PrismLocal F) :
    Generated F ↔ DiskDensitySmallSignatures F :=
  ⟨fun m => m.diskDensity Manifold.Collars.ManifoldCodes.representative,
      fun m => RespectsDiskTests.generated (m.respectsDiskTests f) s⟩

end Geometry.Skein.SpatialAlgebra
end

end OAI
