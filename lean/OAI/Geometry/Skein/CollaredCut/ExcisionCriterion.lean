import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.PresheafModels
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.Geometry.Skein.CollaredCut.CollarLabels
import OAI.Geometry.Skein.SpatialAlgebra.Envelope

/-!
A local comparison on diagrams of cuts implies excision when the transition maps satisfy the
required Morita equivalences.
-/

/-! ## From moving colimits to vertex colimits using `VertexString` -/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Opposite
open _root_.CategoryTheory.Functor

lemma LabeledScale.uFinal_surj {V W : Type} {f : V → W} (hf : Function.Surjective f) :
    HomotopyFinal (map f ⋙ forget W) := by
  intro w
  apply Aspheric.of_finset
  intro s
  obtain ⟨Y, ⟨a⟩, b, ⟨c⟩⟩ := contractComma hf w (FiniteParts.pred s).ι
  exact ⟨b, (Zigzag.of_hom a).symm.trans (Zigzag.of_hom c)⟩

lemma LabeledScale.uFinal_forget (V : Type) : HomotopyFinal (LabeledScale.forget V) :=
  LabeledScale.uFinal_surj Function.surjective_id

universe v u
variable {C : Type u} [Category.{v} C] [Relative C]

section
open Category

private lemma iso_of_matches_const {I : Type} [SmallCategory I]
    {X Y : I ⥤ C} {x y : C}
    (a : DerivedHom ((const I).obj x) X) (b : DerivedHom ((const I).obj y) Y)
    [IsIso a] [IsIso b]
    (f : DerivedHom X Y) (h : HocolimEquiv (𝟭 I) (Y := Y) f) :
    IsIso f := by
  obtain ⟨g, e⟩ := (h x).2 (inv a)
  simp only [HocolimEquiv.pull, res_id] at e
  refine ⟨g ≫ a, ?_, ?_⟩
  · rw [← assoc, e, IsIso.inv_hom_id]
  · rw [← cancel_mono (inv b)]
    apply (h y).1
    simp only [HocolimEquiv.pull, res_id, assoc]
    rw [← assoc, e, IsIso.inv_hom_id_assoc, id_comp]

end

section
open OAI.CategoryTheory.DG.Grothendieck Limits
variable [PointwiseConservative C] [ExtendsLeft C]
variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)] {s : IndexedCat B}
  {A : Grothendieck s ⥤ C} {Z : I ⥤ C}
  {i : I}

lemma fiber_of_specializes (ti : IsInitial i)
    (f : DerivedHom A (projection s ⋙ Z))
    (a : InvertsCocart A) (z : ∀ j, WeakEq (Z.map (ti.to j)))
    (m : HocolimEquiv (projection s) f)
    (p : ∀ j, ∃ r : j ⟶ i, PreservesHocolim (s.act r) (fiberInclusion s i ⋙ A)) :
    IsLan (projection s) f := by
  obtain ⟨Y, g, hg⟩ := lan_exists (projection s) A
  have hy : IsIso (ho (rootLeg ti Y)) := PointwiseConservative.pointwise _ (by
    intro j
    obtain ⟨r, k⟩ := p j
    have : IsIso (ho (whiskerRight (liftNat (s := s) r) A)) :=
      WeakEq.isIso (fun b => a r b)
    have : IsIso (ho (Y.map r)) := (map_iso_iff hg r).mpr (k.hocolimEquiv _)
    rw [hoEval_ho]
    change IsIso (ho (Y.map (ti.to j)))
    rw [← isIso_comp_right_iff _ (ho (Y.map r)), ← ho_comp, ← Y.map_comp,
        ti.hom_ext (ti.to j ≫ r) (𝟙 i), Y.map_id, ho_id]
    infer_instance)
  have : IsIso (ho (rootLeg ti Z)) := WeakEq.isIso z
  apply ((hg.iff_isIso_desc f)).mpr
  apply iso_of_matches_const (ho (rootLeg ti Y)) (ho (rootLeg ti Z))
  refine (hg.hocolimEquiv.then_iff _ _).mp ?_
  erw [hg.fac]
  exact m

end

open OAI.CategoryTheory.DG.Grothendieck CutDiagram EnhancedSewing PhasedTangle
variable {h : PhaseMode}

private lemma gives_constant (G : CutCollar h)
    (X : LabeledScale (G.LabelFamily Topology.Prism.unit) ⥤ C) :
    PreservesHocolim (CutDiagram.constant G) X := by
  apply PreservesHocolim.of_adjunction (v := LabeledScale.map (fun a :
        G.LabelFamily Topology.Prism.unit => a.pointLabel Topology.Prism.unit.point))
  exact {
    unit := {
      app l := ⟨𝟙 _, fun i =>
        Label.ext (fun p => congrArg (l.label i).pointLabel (Topology.Prism.unit_eq p _))⟩
      naturality _ _ _ := Subsingleton.elim ..
    }
    counit := 𝟙 _
    left_triangle_components _ := Subsingleton.elim ..
    right_triangle_components _ := Subsingleton.elim ..
  }

abbrev Label.labelSpace (G : CutCollar h) := Grothendieck (Label.shift h G.Y)

/-- `LocalExcisionTest` from the moving diagram forces excision of the `VertexString` diagram. -/
lemma of_localExcisionTest [ExtendsLeft C] [PointwiseConservative C] [Finality C]
    {G : CutCollar h}
    {A : Label.labelSpace G ⥤ C} (a : InvertsCocart A)
    {Z : Topology.Prismᵒᵖ ⥤ C} (z : ∀ j, WeakEq (Z.map (PrismAction.initialUnit.to j)))
    {f : DerivedHom A (projection _ ⋙ Z)} (m : HocolimEquiv (projection _) f)
    {X : VertexString (PhasedPoints h G.Y) ⥤ C} {x : C}
    (t : DerivedHom X ((CategoryTheory.Functor.const _).obj x))
    (e : IsomorphicCocones (res (LabeledScale.forget _) t)
      (res (CutDiagram.constant G) (fiberInclusionCocone f (op Topology.Prism.unit)))) :
    IsHocolim t := by
  have k := (LabeledScale.uFinal_forget _).preservesHocolim X
  apply (k.cocone_iff t).mp
  apply e.symm.move
  apply (gives_constant G _).cocone
  apply (lan_iff f).mp _ _
  refine fiber_of_specializes PrismAction.initialUnit f a z m (fun p => ?_)
  refine ⟨(Topology.Prism.const Topology.Prism.unit p.unop.point).op, ?_⟩
  let ev := fun x : G.LabelFamily p.unop => x.pointLabel p.unop.point
  obtain ⟨b, _, hb, _⟩ := e
  apply (gives_constant G _).before_iff (LabeledScale.map ev) |>.mpr
  apply (PreservesHocolim.iso_iff _ b).mp
  apply (k.before_iff _).mp
  exact (LabeledScale.uFinal_surj (f := ev) (fun y => ⟨Label.steady _ y, rfl⟩)).preservesHocolim X

open SpatialAlgebra

/-- All target charts as a diagram over prisms. -/
def CutCollar.sweep (G : CutCollar h) : Topology.Prismᵒᵖ ⥤ ActiveCat (Index (allSignatures h)) where
  obj p := CutDiagram.uncut G p.unop
  map {p _} r := ⟨_, (CutDiagram.uncut G p.unop).underlying.active_step r.unop⟩
  map_id _ := rfl
  map_comp {p _ _} r s := ActiveCat.Hom.ext ((CutDiagram.uncut G p.unop).underlying.step_comp r.unop s.unop)

namespace CutDiagram

variable {G : CutCollar h} (D : CutDiagram G)

private lemma activeCast {J : Type*} [Category* J] [HasProjections J]
    {x y : J} (h : x = y) : Active (eqToHom h) := by
  subst y; exact Active.id x

def totalDiagram : Label.labelSpace G ⥤ ActiveCat (Index (allSignatures h)) where
  obj i := ⟨D.toChange.totalMap.obj i⟩
  map f := ⟨D.toChange.totalMap.map f, by
    change Active (D.toChange.totalMap.map f).fiber
    rw [IndexedCat.Change.totalMap_fiber]
    exact (activeCast _).comp (D.active _ f.fiber)⟩
  map_id i := ActiveCat.Hom.ext (D.toChange.totalMap.map_id i)
  map_comp f g := ActiveCat.Hom.ext (D.toChange.totalMap.map_comp f g)

lemma totalDiagram_fiber (q : Topology.Prismᵒᵖ) {l m : LabeledScale (G.LabelFamily q.unop)}
    (f : l ⟶ m) :
    D.totalDiagram.map ((Grothendieck.fiberInclusion _ q).map f) = (D.fiberDiagram q.unop).map f :=
  ActiveCat.Hom.ext (D.toChange.map_fiber f)

/-- The augmentation. -/
def closeAll : D.totalDiagram ⟶ projection _ ⋙ G.sweep where
  app i := D.cutMap _ i.fiber
  naturality i j f := by
    apply ActiveCat.Hom.ext
    change D.toChange.totalMap.map f ≫
      (Grothendieck.fiberInclusion _ j.base).map (D.close _ j.fiber) =
        (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat (ColorsOverPrism (allSignatures h))) i.base).map (D.close _ i.fiber) ≫ lift _ f.base _
    have e : (D.toChange.totalMap.map f).fiber ≫ D.close _ j.fiber =
        ((IndexedSubstitution.indexedCat (ColorsOverPrism (allSignatures h))).act f.base).map (D.close _ i.fiber) := by
      erw [IndexedCat.Change.totalMap_fiber, Category.assoc, D.natural]
      exact (D.reindex f.base.unop i.fiber).symm
    erw [lift_nat, ← Grothendieck.factor _ (D.toChange.totalMap.map f), Category.assoc,
      ← CategoryTheory.Functor.map_comp, e]
    rfl

lemma totalDiagram_step {i j : Topology.Prismᵒᵖ} (g : i ⟶ j)
    (l : LabeledScale (G.LabelFamily i.unop)) :
    IsIso (D.totalDiagram.map (lift _ g l)).underlying.fiber := by
  change IsIso (D.toChange.totalMap.map _).fiber
  erw [IndexedCat.Change.totalMap_fiber, lift_fiber, CategoryTheory.Functor.map_id]
  infer_instance

variable (F : ActiveCat (Index (allSignatures h)) ⥤ C)

lemma vertex_localExcisionTest :
    IsomorphicCocones (ho (D.vertexClose F))
      (res (CutDiagram.constant G)
        (fiberInclusionCocone (Y := G.sweep ⋙ F) (ho (whiskerRight D.closeAll F))
          (op Topology.Prism.unit))) := by
  let a : D.vertex F ⟶
      CutDiagram.constant G ⋙ Grothendieck.fiberInclusion (Label.shift h G.Y) (op Topology.Prism.unit) ⋙ D.totalDiagram ⋙ F :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => by
        change F.map ((D.fiberDiagram _).map _) ≫ 𝟙 _ =
          𝟙 _ ≫ F.map (D.totalDiagram.map ((Grothendieck.fiberInclusion _ _).map _))
        erw [Category.comp_id, Category.id_comp, D.totalDiagram_fiber] }
  rw [fiberInclusionCocone, res_ho, ← ho_comp, res_ho]
  exact IsomorphicCocones.of_we a (𝟙 _) (fun _ => WeakEq.id _) (WeakEq.id _) (fun l => by
    change 𝟙 _ ≫ F.map _ ≫ 𝟙 _ = F.map _ ≫ 𝟙 _
    exact Category.id_comp _)

end CutDiagram

/-- Excision once the moving augmentations match. -/
lemma excises_of_localExcisionTest [ExtendsLeft C] [PointwiseConservative C] [Finality C]
    (F : ActiveCat (Index (allSignatures h)) ⥤ C)
    (s : ∀ {x y : ActiveCat (Index (allSignatures h))} (f : x ⟶ y), IsIso f.underlying.fiber →
        WeakEq (F.map f))
    (m : ∀ {G : CutCollar h} (D : CutDiagram G),
      HocolimEquiv (projection _) (Y := G.sweep ⋙ F)
        (ho (whiskerRight D.closeAll F))) :
    Excises F := by
  intro G D _ _ t e
  exact of_localExcisionTest (fun _ _ r l => s _ (D.totalDiagram_step r l))
    (fun j => s _ (IsIso.id _)) (m D) t (e.trans (D.vertex_localExcisionTest F))

open SpatialAlgebra.Envelope

lemma CutCollar.homotopyInvariant_sweep (G : CutCollar h) : HasPrismExtension G.sweep :=
  ⟨_, PrismAction.compatibleJoin_standardAction, commutesWithPrisms_plain _ rfl fun _
      _ => cocart_step ..⟩

lemma CutDiagram.tightrope_totalDiagram {G : CutCollar h} (D : CutDiagram G) :
    HasPrismExtension D.totalDiagram :=
  ⟨_, Grothendieck.real_prismAction (Label.shift h G.Y), (commutesWithPrisms_iff _ _).mpr
    ⟨(preservesLift_prismAction _).commutes,
      fun _ _ => (Envelope.cocart_iff _).mpr (D.totalDiagram_step _ _)⟩⟩

def LocalExcisionTest (h : PhaseMode) : Prop :=
  ∀ {G : CutCollar h} (D : CutDiagram G) (a : DiskTest h),
    MatchesRepresentable a.testObject (projection _) D.closeAll

variable {F : GlobalDiagram h}

section
attribute [local instance] DGCat.relativeDK

lemma LocalExcisionTest.dk_matches (q : LocalExcisionTest h) (r : RespectsDiskTests F)
    {G : CutCollar h} (D : CutDiagram G) :
    HocolimEquiv (projection _) (Y := G.sweep ⋙ F.activeCat)
      (ho (whiskerRight D.closeAll F.activeCat)) :=
  r.narrow D.tightrope_totalDiagram G.homotopyInvariant_sweep _ D.closeAll (q D)

private lemma stable_dk (s : IsLocal F)
    {x y : Envelope (allSignatures h)} (f : x ⟶ y) (i : IsIso f.underlying.fiber) :
    DGCat.DKEquivalence (F.activeCat.map f) := by
  have hf := (Envelope.cocart_iff f).mpr i
  have c := cocart_step x f.underlying.base.unop
  obtain ⟨k, e, d⟩ := c.exists_lift f (𝟙 _) (by rw [Category.comp_id]; rfl)
  rw [← e] at hf
  have : IsIso k := (c.right hf).isIso (by rw [d]; infer_instance)
  rw [← e, F.activeCat.map_comp]
  rw [← DGCat.weakEq_dk]
  exact WeakEq.comp (s.prismLocal _ _) (WeakEq.iso _)

end

open _root_.CategoryTheory.Limits

/-- Transfer strict matches across relative structures. -/
lemma liftMatches
    {C : Type*} [Category* C] [Relative C] [HasCofFactorization C]
    [HasColimitsOfSize.{0, 0} C] [CofCategory C] [ExtendsLeft C]
    {D : Type*} [Category* D] [Relative D] [HasCofFactorization D]
    [HasColimitsOfSize.{0, 0} D] [CofCategory D]
    (F : C ⥤ D) (d : Homotopical F) (p : PreservesCof F)
    [PreservesColimitsOfSize.{0, 0} F]
    {I J : Type} [SmallCategory I] [SmallCategory J] {k : I ⥤ J}
    {X : I ⥤ C} {Y : J ⥤ C} {f : X ⟶ k ⋙ Y}
    (m : HocolimEquiv k (ho f)) :
    HocolimEquiv k (Y := Y ⋙ F) (ho (whiskerRight f F)) := by
  rw [← d.post_ho]
  exact Homotopical.KeepsColimits.hocolimEquiv (d.keeps_of_preserves p) m

lemma LocalExcisionTest.morita_matches (q : LocalExcisionTest h) (r : RespectsDiskTests F)
    {G : CutCollar h} (D : CutDiagram G) :
    HocolimEquiv (projection _) (Y := G.sweep ⋙ F.activeCat)
      (ho (whiskerRight D.closeAll F.activeCat)) :=
  @liftMatches DGCat _ DGCat.relativeDK _ _ _ _ DGCat _ _ _ _ _ (𝟭 _)
    (fun _ _ {_} => DGCat.DKEquivalence.morita) (fun {_ _} _ g => g) _ _ _ _ _
    (projection _) _ (G.sweep ⋙ F.activeCat) (whiskerRight D.closeAll F.activeCat)
      (q.dk_matches r D)

lemma LocalExcisionTest.excises (q : LocalExcisionTest h) (r : RespectsDiskTests F)
    (s : IsLocal F) :
    Excises F.activeCat :=
  excises_of_localExcisionTest F.activeCat (fun f i => (stable_dk s f i).morita)
    (q.morita_matches r)

end

end OAI.Geometry.Skein.CollaredCut
