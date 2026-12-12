import OAI.CategoryTheory.BigradedDG.SectionExtension.Markings
import OAI.Geometry.Skein.GradedMarkings

/-!
Active operations preserve the graded marking constructed from singleton values.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.BigradedDG.SectionExtension
open _root_.CategoryTheory Category DG
open DG.TotalRepOver DG.RepLift
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.CupDescent
open OAI.Geometry.Skein.MirrorComparison OAI.Geometry.Skein.ReflectedComposition
open OAI.Geometry.Skein.SpatialAlgebra hiding Color
open OAI.Geometry.Skein.CupCap
open scoped DG.GrassmannH

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}
  {P R : Topology.Prism} {F : OAI.Geometry.Skein.SpatialAlgebra.GlobalDiagram h} {r : Mirror F}

section

lemma arity_len (x : SpacedBoundaries h Y) : arity x = len x :=
  Nat.card_fin _

lemma arity_singleton (a : Geometry.Skein.MirrorComparison.Color h Y P) :
    arity (Geometry.Skein.MirrorComparison.singleton a) = 1 :=
  arity_len _

def first (x : SpacedBoundaries h Y) (u : arity x = 1) : Geometry.Skein.MirrorComparison.Color h Y x.base.unop :=
  color x ⟨0, by rw [← arity_len, u]; exact Nat.zero_lt_one⟩

lemma singleton_first (x : SpacedBoundaries h Y) (u : arity x = 1) :
    Geometry.Skein.MirrorComparison.singleton (first x u) = x := by
  have l := (arity_len x).symm.trans u
  obtain ⟨p, ⟨⟨n, z⟩, _⟩⟩ := x
  change n = _ at l; subst n
  have e : (fun _ : Fin 1 => z 0) = z :=
    funext fun i => congrArg z (Subsingleton.elim ..)
  exact congrArg (fun z' => (⟨p, ⟨⟨1, z'⟩, trivial⟩⟩ : SpacedBoundaries h Y)) e

def from_singleton (D : SpacedBoundaries h Y → Type*)
    (s : ∀ {P : Topology.Prism} (a : Geometry.Skein.MirrorComparison.Color h Y P),
        D (Geometry.Skein.MirrorComparison.singleton a))
    (x : SpacedBoundaries h Y) (u : arity x = 1) : D x :=
  singleton_first x u ▸ s (first x u)

end

abbrev layer {E : UnframedDiagram h Y} (k : MarkingData E) :=
  k.pairedMarking.reindex (eraseSpacingS h Y)

lemma binaryCompatible {E : UnframedDiagram h Y} (k : MarkingData E) : BinaryCompatible (layer k) :=
  fun _ _ _ _ _ c => k.clear ((fixedDoubleS h Y).cuts c)

lemma cartesianConditions {E : UnframedDiagram h Y} (k : MarkingData E)
    (a : Geometry.Skein.MirrorComparison.Color h Y P) :
    CartesianConditions k.K (fixedCospan a) :=
  ⟨k.cartesian a, k.cocartesian a⟩

variable [Geometry.Skein.CylinderReparam.IntervalOperations]
  {t : ComparisonSpan (framedDiagram Y F)} (e : CupSystem r) (sf : IsLocal F)
  (k : MarkingData t.E)

include sf in
lemma cocartesian (a : Geometry.Skein.MirrorComparison.Color h Y P)
    (u : AdmissibleObject (alignedObjects r t) (Geometry.Skein.MirrorComparison.singleton a)) :
    ∃! m, RealizesCup t e a u.d m := by
  have h := (alignedObjects_singleton_iff r t a u.d).mp u.ok
  obtain ⟨m, p, q⟩ := unique_representsCup a t.main u.d e sf t.main_we h
  exact ⟨m, ⟨h, p⟩, fun _ h' => q _ h'.2⟩

def singleton (a : Geometry.Skein.MirrorComparison.Color h Y P) :
    SectionValue (alignedObjects r t) (layer k) t.pairedForgetMap
      (Geometry.Skein.MirrorComparison.singleton a) where
  eval u := (cartesianConditions k a).markOfArrow (output t a u.d (cocartesian e sf a u).exists.choose)
  compatible _ := rfl

include sf in
lemma sectionData : ∃ m : GradedMarking r t k, CompatibleMarks m e := by
  obtain ⟨m, hm⟩ :=
    stretch (binaryCompatible k) (from_singleton _ (SectionExtension.singleton e sf k))
  refine ⟨m, ?_⟩
  intro P a d l w hw
  let u :
      AdmissibleObject (alignedObjects r t) (Geometry.Skein.MirrorComparison.singleton a) := ⟨d, l⟩
  obtain rfl : w = (cocartesian e sf a u).exists.choose :=
    (cocartesian e sf a u).unique hw (cocartesian e sf a u).exists.choose_spec
  exact hm (Geometry.Skein.MirrorComparison.singleton a) (arity_singleton a) u

variable {k e} {m : GradedMarking r t k}

lemma sectionMap (b : CompatibleMarks m e)
    (a : Geometry.Skein.MirrorComparison.Color h Y P) (u : AdmissibleObject (alignedObjects r t)
        (Geometry.Skein.MirrorComparison.singleton a))
    {w} (hw : RealizesCup t e a u.d w) :
    evalSection m u = (cartesianConditions k a).markOfArrow (output t a u.d w) :=
  b _ _ _ _ hw

include sf in

lemma check (b : CompatibleMarks m e) {x : SpacedBoundaries h Y}
    (a : Geometry.Skein.MirrorComparison.Color h Y P)
    {f : x ⟶ Geometry.Skein.MirrorComparison.singleton a} (hf : Active f)
    (h : ∀ u : AdmissibleObject (alignedObjects r t) x,
      let d := (u.push hf).d
      let z := activeMap k.K.total ((fixedDoubleS _ _).active hf) (evalSection m u)
      ∀ w, RealizesCup t e a d w → z.at' = eraseObj t a d →
        z = (cartesianConditions k a).markOfArrow (output t a d w)) :
    m.NaturalAt hf := by
  rw [natural_iff]
  intro u
  obtain ⟨w, hw⟩ := (cocartesian e sf a (u.push hf)).exists
  have eqr := sectionMap b _ _ hw
  exact (h u w hw ((push_at m hf u).trans (evalSection_at m _))).trans eqr.symm

include sf in

lemma natural_compose (b : CompatibleMarks m e)
    (a : Geometry.Skein.MirrorComparison.Color h Y P) (a' : Geometry.Skein.MirrorComparison.Color h
        Y R)
    {f : Geometry.Skein.MirrorComparison.singleton a ⟶ Geometry.Skein.MirrorComparison.singleton a'}
      (hf : Active f) (g : CospanTransport f)
    (hg : PreservesCups t e hf g) : m.NaturalAt hf := by
  apply check sf b _ hf
  intro u d z w hw
  obtain ⟨v, hv⟩ := (cocartesian e sf a u).exists
  unfold z activeMap
  rw [map_eq _ _ g.toMap.src_active g.source_eq.symm, sectionMap b a u hv]
  exact CartesianConditions.map_mark_eq _ _ g.toMap _ _ (hg u.d v w hv hw)

include sf in
lemma components (b : CompatibleMarks m e) (battery : CupLaws t e)
    (a : Geometry.Skein.MirrorComparison.Color h Y P) (p : R ⟶ P) :
    m.NaturalAt (active_paramChange a p) ∧ FiberQuasi ((layer k).total.map
        (active_paramChange a p)) := by
  obtain ⟨g, hg, hb⟩ := battery.paramChange a p
  refine ⟨natural_compose sf b _ _ _ g hg, ?_⟩
  change FiberQuasi (k.K.total.map ((fixedDoubleS _ _).active (active_paramChange a p)))
  rw [map_eq _ _ g.toMap.src_active g.source_eq.symm]
  exact (cartesianConditions k a).fiberQuasi_of_fullyFaithful (cartesianConditions k _) g.toMap hb

include sf in
lemma natural_via (b : CompatibleMarks m e) (battery : CupLaws t e)
    (i : I) (p : EndpointFamily h (Y i) P) : m.NaturalAt (unitArrow_a Y i p) := by
  let a := boundaryColor Y i (.unit p)
  let ha := unitArrow_a Y i p
  obtain ⟨eqn, h⟩ := battery.unitDecoration i p
  apply check sf b a ha
  intro u d z w hw hz
  apply (cartesianConditions k a).recognize _ hz
  have hsz :
      activeMap k.K.total (fixedCospan a).active z = inducedElement k.K.total (fixedCospan a) := by
    unfold z
    rw [activeMap_after _ _ _ (fixedCospan a).pointMap_active eqn]
    unfold inducedElement
    congr 1
    apply of_iso (k.K.total.unit (fixedCospan a).emptyBase).hom
    rw [unitElement_in]
    exact evalSection_unit m (singletonTest a).emptyBase u
  refine Transports.heq ?_ (h u.d w hw).symm rfl ?_
  · rw [hsz]
    exact Transports.one _ rfl
  · exact congrArg (targetCospan t a).arrow.obj hz

section

omit [Geometry.Skein.CylinderReparam.IntervalOperations]
variable {s : ComposablePair h Y P} (q : Factorization s)
    (T : SplitDiagram (FixedDiagrams h Y) TotalRep)

lemma extended (v : BundledFiberH (T.obj (fixedCospan s.rightColor).src)) :
    BundledFiberH.map (T.split q.cuts) (activeMap T q.active_open v) =
      BundledFiberH.pair (inducedElement T (fixedCospan s.leftColor)) v := by
  have z := activeMap_split T q.discard_cuts q.cuts q.active_open
    (fixedCospan s.leftColor).pointMap_active (Active.id _)
    q.inner_open (q.outer_open.trans (id_comp _).symm)
    v _ _ (unitElement_cut T (fixedCospan s.leftColor).emptyBase q.discard_cuts v)
  rw [activeMap_id] at z; exact z

lemma compatible (u : BundledFiberH (T.obj (fixedDouble.obj s.both)))
    (l : BundledFiberH (T.obj (fixedCospan s.leftColor).src))
    (v : BundledFiberH (T.obj (fixedCospan s.rightColor).src))
    (hu : BundledFiberH.map (T.split ((fixedDoubleS _ _).cuts s.cuts)) u = BundledFiberH.pair l v) :
    BundledFiberH.map (T.split q.cuts) (activeMap T q.active_close u) =
      BundledFiberH.pair (activeMap T (fixedCospan s.leftColor).active l) v := by
  have z := activeMap_split T ((fixedDoubleS _ _).cuts s.cuts) q.cuts q.active_close
    (fixedCospan s.leftColor).active (Active.id _)
    q.inner_close (q.outer_close.trans (comp_id _).symm)
    u l v hu
  rw [activeMap_id] at z; exact z

end

include sf in
lemma natural_snap (b : CompatibleMarks m e) (battery : CupLaws t e)
    (s : ComposablePair h Y P) : m.NaturalAt s.active := by
  obtain ⟨q, hq⟩ := battery.stack s
  apply check sf b s.compositeColor s.active
  intro u d z w hw hz
  obtain ⟨x, hx⟩ := (cocartesian e sf s.leftColor (u.left s.cuts)).exists
  obtain ⟨y, hy⟩ := (cocartesian e sf s.rightColor (u.right s.cuts)).exists
  let l := (cartesianConditions k s.leftColor).markOfArrow (output t _ (s.first t u.d) x)
  let v := (cartesianConditions k s.rightColor).markOfArrow (output t _ (s.second t u.d) y)
  let T := k.K.total
  have hu :
      BundledFiberH.map (T.split ((fixedDoubleS _ _).cuts s.cuts)) (evalSection m u) =
        BundledFiberH.pair l v :=
    (evalSection_part m s.cuts u).trans
      (congrArg₂ BundledFiberH.pair (sectionMap b _ _ hx) (sectionMap b _ _ hy))
  obtain ⟨g, r, gs, gp, eqr⟩ := hq u.d x y w hx hy hw

  have mid :
      Transports (activeMap T q.active_open v) (activeMap T q.active_close (evalSection m u))
        g := by
    refine Transports.pull
      (k := without_expected_type GrassmannH.tensorHom (output t s.leftColor (s.first t u.d) x)
        (GrassmannH.ident _ (eraseObj t s.rightColor (s.second t u.d))))
      (k.clear q.cuts) rfl ?_ gs ?_
    · exact congrArg ((fixedDiagram t.E).map q.active_close).obj (evalSection_at m u)
    · rw [extended, compatible q T _ l v hu]
      exact ((cartesianConditions k s.leftColor).transports_markOfArrow _).pair
        (Transports.one v rfl)

  apply (cartesianConditions k s.compositeColor).recognize _ hz
  have step :
      Transports (activeMap T (fixedCospan s.rightColor).active v) (activeMap T (fixedCospan s.compositeColor).active z) r := by
    refine Transports.heq ?_ gp rfl (congrArg (targetCospan t s.compositeColor).arrow.obj hz)
    unfold z
    rw [← activeMap_after T q.active_open q.active_pack _ q.pack_open,
      ← activeMap_square T q.active_close q.active_pack _ _ q.pack_close]
    exact mid.map (T.map q.active_pack)
  change output t s.compositeColor d w = _ at eqr
  rw [eqr]
  exact ((cartesianConditions k s.rightColor).transports_markOfArrow _).trans step

end CategoryTheory.BigradedDG.SectionExtension

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.TotalRepOver OAI.CategoryTheory.DG.RepLift
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.CupDescent
open OAI.Geometry.Skein.MirrorComparison OAI.Geometry.Skein.ReflectedComposition
open OAI.Geometry.Skein.SpatialAlgebra hiding Color
open OAI.Geometry.Skein.CupCap
open scoped OAI.CategoryTheory.DG.GrassmannH

variable {I : Type} {h : PhaseMode} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}
  {P R : Topology.Prism} {F : OAI.Geometry.Skein.SpatialAlgebra.GlobalDiagram h} {r : Mirror F}

variable {x y : Generation.CylinderTerms h Y P}

abbrev CategoryTheory.BigradedDG.SectionExtension.pullbackSystem (p : R ⟶ P) :
    StrictOnSlots (Generation.pull (h := h) (S := Y) p) :=
  Grothendieck.strictTransport (Geometry.Skein.ReflectedComposition.shift h Y .spaced) p.op

abbrev CategoryTheory.BigradedDG.SectionExtension.step (p : R ⟶ P)
    (x : Generation.CylinderTerms h Y P) :
    includeFiber.obj x ⟶ includeFiber.obj ((Generation.pull p).obj x) :=
  Grothendieck.lift (Geometry.Skein.ReflectedComposition.shift h Y .spaced) p.op x

lemma CategoryTheory.BigradedDG.SectionExtension.step_ok (p : R ⟶ P)
    (x : Generation.CylinderTerms h Y P) :
    Active (CategoryTheory.BigradedDG.SectionExtension.step p x) :=
  Grothendieck.active_lift (Geometry.Skein.ReflectedComposition.shift h Y .spaced) p.op x

lemma CategoryTheory.BigradedDG.SectionExtension.step_nat (p : R ⟶ P) (f : x ⟶ y) :
    includeFiber.map f ≫ CategoryTheory.BigradedDG.SectionExtension.step p y =
      CategoryTheory.BigradedDG.SectionExtension.step p x ≫ includeFiber.map
        ((Generation.pull p).map f) :=
  Grothendieck.lift_nat (Geometry.Skein.ReflectedComposition.shift h Y .spaced) p.op f

lemma CategoryTheory.BigradedDG.SectionExtension.singleton_live (f : x ⟶ y) :
    live (includeFiber.map f) = live f :=
  Grothendieck.live_fiberInclusion (Geometry.Skein.ReflectedComposition.shift h Y .spaced)
    (i := .op P) f

lemma CategoryTheory.BigradedDG.SectionExtension.ExtensionCriterion.steps
    {Q : ∀ {x y : SpacedBoundaries h Y} {f : x ⟶ y}, Active f → Prop}
    (g : CategoryTheory.BigradedDG.SectionExtension.ExtensionCriterion Q) (p : R ⟶ P)
      (hall : ∀ a : Geometry.Skein.MirrorComparison.Color h Y P, Q (active_paramChange a p))
    (x : Generation.CylinderTerms h Y P) :
    Q (CategoryTheory.BigradedDG.SectionExtension.step_ok p x) := by
  apply g.all
  intro k
  change Slot x at k
  let a := x.obj.color k
  let f := Generation.cut x k
  have hf : Projects f := Generation.projects_cut _
  refine ⟨Geometry.Skein.MirrorComparison.singleton a, _, includeFiber.map f, takeParamChange a p,
      includeFiber.map ((Generation.pull p).map f),
    active_paramChange a p, singletonS.projects ((CategoryTheory.BigradedDG.SectionExtension.pullbackSystem p).proj hf), ?_, singletonS.projects hf,
    CategoryTheory.BigradedDG.SectionExtension.step_nat p f, hall a⟩
  rw [CategoryTheory.BigradedDG.SectionExtension.singleton_live]
  have : live ((Generation.pull p).map f) = live f :=
    Set.ext (fun j => (CategoryTheory.BigradedDG.SectionExtension.pullbackSystem p).live_eq f j)
  exact this.trans (Generation.live_cut k)

open OAI.Geometry.Skein.Cylinder.Generation (cyl project boundary)

lemma CategoryTheory.BigradedDG.SectionExtension.pullback_section
    (x : Generation.CylinderTerms h Y P) (t : Topology.Prism.interval) :
    CategoryTheory.BigradedDG.SectionExtension.step (project P) x ≫
      CategoryTheory.BigradedDG.SectionExtension.step (boundary P t) _ =
      𝟙 (includeFiber.obj x) := by
  refine Grothendieck.ext rfl ?_
  let y := (Generation.pull (project P)).obj x
  change (Generation.pull (boundary P t)).map (𝟙 y) ≫ 𝟙 _ = 𝟙 x ≫ 𝟙 _
  rw [(Generation.pull (boundary P t)).map_id]
  rfl

lemma CategoryTheory.BigradedDG.SectionExtension.tighten (x : Generation.CylinderTerms h Y P)
    {y : Generation.CylinderTerms h Y (cyl P)}
    (f : (Generation.pull (project P)).obj x ⟶ y) (t : Topology.Prism.interval) :
    (CategoryTheory.BigradedDG.SectionExtension.step (project P) x ≫ includeFiber.map f) ≫
      CategoryTheory.BigradedDG.SectionExtension.step (boundary P t) y =
      includeFiber.map ((Generation.pull (boundary P t)).map f) := by
  rw [assoc, CategoryTheory.BigradedDG.SectionExtension.step_nat, ← assoc,
      CategoryTheory.BigradedDG.SectionExtension.pullback_section, id_comp]

lemma CategoryTheory.BigradedDG.SectionExtension.vertical_active {x y : SpacedBoundaries h Y}
    {f : x ⟶ y} (hf : Active f) :
    Active f.fiber := hf

section
variable {x y z : SpacedBoundaries h Y} {f : x ⟶ y} {g : y ⟶ z}

variable {A B : SplitDiagram (SpacedBoundaries h Y) DGCat} {s : Marking B} {P : SplitLift A}
  {φ : B ⟶ A}

lemma CategoryTheory.BigradedDG.SectionExtension.comp_ok (m : MarkedSection s P φ) {hf : Active f}
    {hg : Active g}
    (p : m.NaturalAt hf) (q : m.NaturalAt hg) {l : x ⟶ z} {hl : Active l}
    (e : f ≫ g = l) : m.NaturalAt hl := by
  subst l; exact CategoryTheory.BigradedDG.SectionExtension.natural_comp m p q

end

variable {t : ComparisonSpan (framedDiagram Y F)}
  {k : MarkingData t.E}

/-- Predicate on the generators. -/
def CategoryTheory.BigradedDG.SectionExtension.PreservesSection (m : GradedMarking r t k) :
    MorphismProperty (Generation.CylinderTerms h Y P) :=
  fun _ _ f => ∀ hf : Active f, m.NaturalAt (singletonS.active hf)

variable [Geometry.Skein.CylinderReparam.IntervalOperations] {e : CupSystem r}
  (sf : IsLocal F) (battery : CupLaws t e)
  {m : GradedMarking r t k} (b : CompatibleMarks m e)
include sf battery b

lemma CategoryTheory.BigradedDG.SectionExtension.natural_steps (p : R ⟶ P)
    (x : Generation.CylinderTerms h Y P) :
    m.NaturalAt (CategoryTheory.BigradedDG.SectionExtension.step_ok p x) :=
  (CategoryTheory.BigradedDG.SectionExtension.natural_extensionCriterion m
      (CategoryTheory.BigradedDG.SectionExtension.binaryCompatible k)).steps p
    (fun a => (CategoryTheory.BigradedDG.SectionExtension.components sf b battery a p).1) x

lemma CategoryTheory.BigradedDG.SectionExtension.active_steps (p : R ⟶ P)
    (x : Generation.CylinderTerms h Y P) :
    FiberQuasi ((CategoryTheory.BigradedDG.SectionExtension.layer k).total.map
        (CategoryTheory.BigradedDG.SectionExtension.step_ok p x)) :=
  (CategoryTheory.BigradedDG.SectionExtension.active_extensionCriterion
      (CategoryTheory.BigradedDG.SectionExtension.binaryCompatible k)).steps p
    (fun a => (CategoryTheory.BigradedDG.SectionExtension.components sf b battery a p).2) x

lemma CategoryTheory.BigradedDG.SectionExtension.end_iff (x : Generation.CylinderTerms h Y P)
    {y : Generation.CylinderTerms h Y (cyl P)}
    (f : (Generation.pull (project P)).obj x ⟶ y) (hf : Active f) (i : Topology.Prism.interval) :
    m.NaturalAt ((CategoryTheory.BigradedDG.SectionExtension.step_ok (project P) x).comp
        (singletonS.active hf)) ↔
      CategoryTheory.BigradedDG.SectionExtension.PreservesSection m
        ((Generation.pull (boundary P i)).map f) := by
  have ha :=
    (CategoryTheory.BigradedDG.SectionExtension.pullbackSystem (boundary P i)).preservesSlots.active
      hf
  exact (CategoryTheory.BigradedDG.SectionExtension.natural_iff_after m _ _ (singletonS.active ha)
      (CategoryTheory.BigradedDG.SectionExtension.tighten x f i)
    (CategoryTheory.BigradedDG.SectionExtension.natural_steps sf battery b _ y) (CategoryTheory.BigradedDG.SectionExtension.active_steps sf battery b _ y)).trans
    ⟨fun h _ => h, fun h => h ha⟩

lemma CategoryTheory.BigradedDG.SectionExtension.preservesSection (P : Topology.Prism) :
    Generation.GenerationRules (CategoryTheory.BigradedDG.SectionExtension.PreservesSection
        (P := P) m) where
  comp f g hf hg p q _ :=
    CategoryTheory.BigradedDG.SectionExtension.comp_ok m (p hf) (q hg) (includeFiber.map_comp f g).symm
  split f hf h _ := by
    apply (CategoryTheory.BigradedDG.SectionExtension.natural_extensionCriterion m
        (CategoryTheory.BigradedDG.SectionExtension.binaryCompatible k)).all
    intro j
    obtain ⟨z, p, g, hp, hg, w, q⟩ := h j
    refine ⟨_, _, includeFiber.map p, includeFiber.map g, includeFiber.map (Generation.cut _ j),
      singletonS.active hg, singletonS.projects (Generation.projects_cut _), ?_,
      singletonS.projects hp, ?_, q hg⟩
    · exact (CategoryTheory.BigradedDG.SectionExtension.singleton_live _).trans
        (Generation.live_cut _)
    · rw [← includeFiber.map_comp, ← includeFiber.map_comp, w]
  through i p _ := CategoryTheory.BigradedDG.SectionExtension.natural_via sf b battery i p
  horizontal i j a s _ := by
    obtain ⟨g, hg⟩ := battery.horizontal i j a s
    exact CategoryTheory.BigradedDG.SectionExtension.natural_compose sf b _ _ _ g hg
  reanchor i _ _ w _ := by
    obtain ⟨g, hg⟩ := battery.reanchor i w
    exact CategoryTheory.BigradedDG.SectionExtension.natural_compose sf b _ _ _ g hg
  stackFamily i _ _ e _ := CategoryTheory.BigradedDG.SectionExtension.natural_snap sf b battery ⟨i, _, _, e⟩
  deform x _ f hf :=
    (CategoryTheory.BigradedDG.SectionExtension.end_iff sf battery b x f hf _).symm.trans (CategoryTheory.BigradedDG.SectionExtension.end_iff sf battery b x f hf _)

lemma CategoryTheory.BigradedDG.SectionExtension.naturalOfActive : m.Natural := by
  intro x y f hf
  have a := CategoryTheory.BigradedDG.SectionExtension.vertical_active hf
  exact CategoryTheory.BigradedDG.SectionExtension.comp_ok m
    (CategoryTheory.BigradedDG.SectionExtension.natural_steps sf battery b f.base.unop x.fiber)
    ((CategoryTheory.BigradedDG.SectionExtension.preservesSection sf battery b y.base.unop).all f.fiber a a)
    (Grothendieck.factor (Geometry.Skein.ReflectedComposition.shift h Y .spaced) f)

omit b in

theorem Geometry.Skein.MirrorComparison.hasGradedMarkings : HasGradedMarkings e t := by
  intro k
  obtain ⟨m, b⟩ := CategoryTheory.BigradedDG.SectionExtension.sectionData e (t := t) sf k
  exact ⟨m, CategoryTheory.BigradedDG.SectionExtension.naturalOfActive sf battery b, b⟩

end

end OAI
