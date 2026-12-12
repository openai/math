import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.Cylinder.OperationFamilies

/-!
The indexing category for restriction to disks records an active map into the specified context.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

variable (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (d : D → I)

abbrev contexts := OrderedTotalContext (IndexedBoundary h .spaced Y)

abbrev Envelope := ActiveCat (contexts h Y)

abbrev mapContexts : contexts h (Y ∘ d) ⥤ contexts h Y :=
  (IndexedBoundary.relabel h .spaced Y d).orderedTotalMap
    (IndexedBoundary.keeps_relabel h .spaced Y d)

lemma trim_mapContexts : StrictOnSlots (mapContexts h Y d) :=
  (IndexedBoundary.relabel h .spaced Y d).orderedStrictOnSlots
    (IndexedBoundary.keeps_relabel h .spaced Y d)

abbrev mapEnvelope : Envelope h (Y ∘ d) ⥤ Envelope h Y :=
  (trim_mapContexts h Y d).preservesSlots.toPreservesCuts.activeCat

abbrev contextProjection : Envelope h Y ⥤ ActiveCat (Index (allSignatures h)) :=
  (IndexedBoundary.directOperationFunctor_tight h Y).toPreservesCuts.activeCat

lemma mapContexts_directOperationFunctor :
    mapContexts h Y d ⋙ IndexedBoundary.directOperationFunctor h Y =
      IndexedBoundary.directOperationFunctor h (Y ∘ d) :=
  rfl

abbrev contextDiagram := (preservesOrderedContexts (IndexedBoundary h .spaced Y)).restriction

abbrev envelopeResolution : PrismAction (Envelope h Y) :=
  (Grothendieck.splitPrismAction (contextDiagram h Y)).activeCat

variable {h Y}

abbrev pullbackStep (x : Envelope h Y) {p : Topology.Prismᵒᵖ} (f : x.underlying.base ⟶ p) :=
  Grothendieck.activeCatLift (contextDiagram h Y) f x.underlying.fiber

abbrev Marks (x : Envelope h Y) :=
  ObjectTuple ((contextProjection h Y).obj x).underlying

abbrev mapMark {x y : Envelope h Y} (f : x ⟶ y) :
    Marks x → Marks y :=
  actOnObjects ((contextProjection h Y).map f).underlying

/-- Motion by restricting a varying name at two retractions of the same cocartesian arrow. -/
def RetractionRelated {x : Envelope h Y} (m n : Marks x) : Prop :=
  ∃ (z : Envelope h Y) (a : x ⟶ z) (b c : z ⟶ x) (k : Marks z),
    IsIso a.underlying.fiber ∧ a ≫ b = 𝟙 x ∧ a ≫ c = 𝟙 x ∧
    mapMark b k = m ∧ mapMark c k = n

def SurjectiveOnMarks (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (d : D → I) :
    Prop :=
  ∀ x : Envelope h Y, x.underlying.base = .op Topology.Prism.unit →
    ∀ m : Marks x,
      ∃ (y : Envelope h (Y ∘ d)) (u : (mapEnvelope h Y d).obj y ⟶ x)
        (n : Marks y), y.underlying.base = .op Topology.Prism.unit ∧
          Relation.EqvGen RetractionRelated (mapMark u n) m

end

end OAI.Geometry.Skein.DiskDensity

/-! ## The Kan indexing shape -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

abbrev slotContext (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)
    (p : Topology.Prismᵒᵖ) :=
  OrderedContext (IndexedBoundary h .spaced Y p)

abbrev assembled {p : Topology.Prismᵒᵖ} (x : slotContext h Y p) : Envelope h Y :=
  ⟨⟨p, x⟩⟩

abbrev pointBase := Opposite.op Topology.Prism.unit

abbrev pointArrow (p : Topology.Prismᵒᵖ) : pointBase ⟶ p :=
  (Topology.Prism.const p.unop Topology.Prism.unit.point).op

theorem pointArrow_unique {p : Topology.Prismᵒᵖ} (r : pointBase ⟶ p) :
    pointArrow p = r :=
  congrArg Quiver.Hom.op (Topology.Prism.ext (f := (pointArrow p).unop)
      (g := r.unop) fun _ => Topology.Prism.unit_eq _ _)

abbrev baseChangeAt (x : Envelope h Y) {p : Topology.Prismᵒᵖ} (f : x.underlying.base ⟶ p) :
    Envelope h Y :=
  assembled (((contextDiagram h Y).act f).obj x.underlying.fiber)

private lemma step_join
    {B : Topology.Prismᵒᵖ → Type} [∀ i, SmallCategory (B i)] (s : IndexedCat B)
    {i j k} (z : B i) (f : i ⟶ j) (g : j ⟶ k) :
    (Grothendieck.lift s f z ≫ Grothendieck.lift s g _).fiber =
      eqToHom (by simp) := by
  simp

lemma step_comp (x : Envelope h Y) {p q : Topology.Prismᵒᵖ} (f : x.underlying.base ⟶ p)
    (g : p ⟶ q) :
    pullbackStep x (f ≫ g) = pullbackStep x f ≫ pullbackStep (baseChangeAt x f) g := by
  apply ActiveCat.Hom.ext
  refine Grothendieck.ext rfl ?_
  change 𝟙 _ = 𝟙 _ ≫ (Grothendieck.lift (contextDiagram h Y) f x.underlying.fiber ≫
      Grothendieck.lift _ g _).fiber
  erw [step_join, eqToHom_refl, id_comp]

abbrev PointContext (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  slotContext h Y pointBase

/-- Stationary diagram. -/
def sectionAt (x : PointContext h Y) : Topology.Prismᵒᵖ ⥤ Envelope h Y where
  obj p := baseChangeAt (assembled x) (pointArrow p)
  map {p _} f := pullbackStep (baseChangeAt (assembled x) (pointArrow p)) f
  map_id _ := rfl
  map_comp {p _ _} f g := step_comp (baseChangeAt (assembled x) (pointArrow p)) f g

lemma sectionAt_pointBase (x : PointContext h Y) :
    (sectionAt x).obj pointBase = assembled x := by
  change baseChangeAt (assembled x) (pointArrow pointBase) = _
  rw [pointArrow_unique (𝟙 _)]
  rfl

lemma vertex (x : Envelope h Y) (hx : x.underlying.base = pointBase) :
    ∃ w : PointContext h Y, x = (sectionAt w).obj pointBase := by
  obtain ⟨⟨p, w⟩⟩ := x
  change p = _ at hx
  subst p
  exact ⟨w, (sectionAt_pointBase _).symm⟩

abbrev projection (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  Grothendieck.activeCatOut (contextDiagram h Y)

lemma cocart_step (x : Envelope h Y) {p : Topology.Prismᵒᵖ} (f : x.underlying.base ⟶ p) :
    Cocart (projection h Y) (pullbackStep x f) :=
  Grothendieck.activeCatLift_mem (s := contextDiagram h Y) f x.underlying.fiber

lemma commutes_sectionAt (x : PointContext h Y) :
    PrismAction.standardAction.Commutes (envelopeResolution h Y) (sectionAt x) :=
  (Grothendieck.preservesLift_activeCat _).commutes_of (PrismAction.commutes_id _) fun p q =>
    cocart_step ((sectionAt x).obj p) (PrismAction.standardAction.ray p q)

variable (d : D → I) (x : PointContext h Y)

abbrev imageContext (y : Envelope h (Y ∘ d)) :
    slotContext h Y y.underlying.base := ((mapEnvelope h Y d).obj y).underlying.fiber

abbrev pulledContext (p : Topology.Prismᵒᵖ) :
    slotContext h Y p := ((sectionAt x).obj p).underlying.fiber

structure KanIndex where
  edge : Envelope h (Y ∘ d)
  mapToContext : imageContext d edge ⟶ pulledContext x edge.underlying.base
  packed : Active mapToContext

variable {d x}

namespace KanIndex

abbrev grade (a : KanIndex d x) := a.edge.underlying.base

abbrev structureMap (a : KanIndex d x) :
    (mapEnvelope h Y d).obj a.edge ⟶ (sectionAt x).obj a.grade :=
  ⟨⟨𝟙 _, a.mapToContext⟩, a.packed⟩

lemma vertical (y : Envelope h (Y ∘ d))
    (u : (mapEnvelope h Y d).obj y ⟶ (sectionAt x).obj y.underlying.base)
    (h : u.underlying.base = 𝟙 _) :
    ∃ (f : imageContext d y ⟶ pulledContext x y.underlying.base) (hf : Active f),
      (mk y f hf).structureMap = u := by
  obtain ⟨⟨b, f⟩, h'⟩ := u
  change b = _ at h
  subst b
  exact ⟨f, h', rfl⟩

structure Hom (a b : KanIndex d x) where
  leg : a.edge ⟶ b.edge
  law :
    (mapEnvelope h Y d).map leg ≫ b.structureMap =
    a.structureMap ≫ (sectionAt x).map leg.underlying.base

lemma Hom.ext {a b : KanIndex d x} {f g : Hom a b} (h : f.leg = g.leg) : f = g := by
  cases f; cases g; cases h; rfl

instance : SmallCategory (KanIndex d x) where
  Hom := Hom
  id a := ⟨𝟙 a.edge, by
    change _ = _ ≫ (sectionAt x).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, comp_id, id_comp]⟩
  comp f g := ⟨f.leg ≫ g.leg, by
    change _ = _ ≫ (sectionAt x).map (_ ≫ _)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      assoc, g.law, ← assoc, f.law, assoc]⟩
  id_comp f := Hom.ext (id_comp _)
  comp_id f := Hom.ext (comp_id _)
  assoc f g k := Hom.ext (assoc ..)

variable (d x)

abbrev sourceFunctor : KanIndex d x ⥤ Envelope h (Y ∘ d) where
  obj := edge
  map := Hom.leg

abbrev project : KanIndex d x ⥤ Topology.Prismᵒᵖ :=
  sourceFunctor d x ⋙ projection _ _

abbrev triangle :
    sourceFunctor d x ⋙ mapEnvelope h Y d ⟶ project d x ⋙ sectionAt x where
  app := structureMap
  naturality _ _ := Hom.law

abbrev chart : KanIndex d x ⥤ Comma (mapEnvelope h Y d) (sectionAt x) where
  obj a := ⟨a.edge, a.grade, a.structureMap⟩
  map f := ⟨f.leg, f.leg.underlying.base, f.law⟩

variable {d x}

lemma after_step (y : Envelope h (Y ∘ d)) {p : Topology.Prismᵒᵖ} (r : y.underlying.base ⟶ p) :
    Cocart (projection h Y) ((mapEnvelope h Y d).map (pullbackStep y r)) :=
  cocart_step ((mapEnvelope h Y d).obj y) r

lemma structureMapLift (y : Envelope h (Y ∘ d)) (p : Topology.Prismᵒᵖ)
    (r : y.underlying.base ⟶ p)
    (u : (mapEnvelope h Y d).obj y ⟶ (sectionAt x).obj p) (hu : r = u.underlying.base) :
    ∃ (w : imageContext d (baseChangeAt y r) ⟶ pulledContext x p) (hw : Active w),
      (mapEnvelope h Y d).map (pullbackStep y r) ≫
        (mk (baseChangeAt y r) w hw).structureMap = u := by
  obtain ⟨g, hg, b⟩ :=
    (after_step y r).exists_lift u (𝟙 p) ((comp_id _).trans hu)
  obtain ⟨w, hw, e⟩ := vertical (baseChangeAt y r) g b
  exact ⟨w, hw, (congrArg (_ ≫ ·) e).trans hg⟩

lemma structureMapUniversal (a b : KanIndex d x) {y : Envelope h (Y ∘ d)}
    (t : y ⟶ a.edge) (ht : Cocart (projection _ _) t)
    (hv : Cocart (projection _ _) ((mapEnvelope h Y d).map t))
    (f : y ⟶ b.edge) (s : a.grade ⟶ b.grade)
    (hfs : t.underlying.base ≫ s = f.underlying.base)
    (eqn : (mapEnvelope h Y d).map f ≫ b.structureMap =
      (mapEnvelope h Y d).map t ≫ a.structureMap ≫ (sectionAt x).map s) :
    ∃ g : a ⟶ b, t ≫ g.leg = f ∧ g.leg.underlying.base = s := by
  obtain ⟨k, hk, bk⟩ := ht.exists_lift f s hfs
  change k.underlying.base = s at bk
  subst s
  refine ⟨⟨k, ?_⟩, hk, rfl⟩
  apply hv.ext
  · rw [← assoc, ← CategoryTheory.Functor.map_comp, hk]
    exact eqn
  · exact (comp_id k.underlying.base).trans (id_comp _).symm

lemma baseChange_exists (a : KanIndex d x) {p} (r : a.grade ⟶ p) :
    ∃ (w : imageContext d (baseChangeAt a.edge r) ⟶ pulledContext x p) (hw : Active w),
      (mapEnvelope h Y d).map (pullbackStep a.edge r) ≫
        (mk (baseChangeAt a.edge r) w hw).structureMap = a.structureMap ≫ (sectionAt x).map r :=
  structureMapLift a.edge p r _ (id_comp _).symm

def baseChange (a : KanIndex d x) {p} (r : a.grade ⟶ p) : KanIndex d x :=
  mk (baseChangeAt a.edge r) (baseChange_exists a r).choose
    (baseChange_exists a r).choose_spec.choose

abbrev cocartesianLift (a : KanIndex d x) {p} (r : a.grade ⟶ p) :
    a ⟶ a.baseChange r :=
  ⟨pullbackStep a.edge r, (baseChange_exists a r).choose_spec.choose_spec⟩

lemma cocart_hom {a b : KanIndex d x} (t : a ⟶ b)
    (ht : Cocart (projection _ _) t.leg)
    (hv : Cocart (projection _ _) ((mapEnvelope h Y d).map t.leg)) :
    Cocart (project d x) t where
  ext he hb :=
    Hom.ext (ht.ext (congrArg Hom.leg he) hb)
  exists_lift {c} f s hfs := by
    change t.leg.underlying.base ≫ s = f.leg.underlying.base at hfs
    obtain ⟨g, hg, bg⟩ := structureMapUniversal b c t.leg ht hv f.leg s hfs (by
      rw [← assoc, t.law, assoc, ← CategoryTheory.Functor.map_comp, hfs, f.law])
    exact ⟨g, Hom.ext hg, bg⟩

lemma cocart_cocartesianLift (a : KanIndex d x) {p} (r : a.grade ⟶ p) :
    Cocart (project d x) (a.cocartesianLift r) :=
  cocart_hom _ (cocart_step a.edge r) (after_step a.edge r)

variable (d x)

def baseChangeFunctor : PrismAction.CocartesianLift PrismAction.standardAction (project d x) where
  obj z := baseChange z.1 (PrismAction.inL z.1.grade z.2)
  insertion z := cocartesianLift z.1 _
  cocart _ := cocart_cocartesianLift ..
  «over» _ := Iso.refl _
  fac _ := comp_id _

lemma chart_unit (z : Comma (mapEnvelope h Y d) (sectionAt x)) :
    ∃ (a : KanIndex d x) (f : z ⟶ (chart d x).obj a),
      ∀ b, Function.Bijective
        (fun g : a ⟶ b => f ≫ (chart d x).map g) := by
  let r := z.hom.underlying.base
  obtain ⟨w, hw, eqn⟩ := structureMapLift z.left z.right r z.hom rfl
  let a := mk (baseChangeAt z.left r) w hw
  let f : z ⟶ (chart d x).obj a :=
    ⟨pullbackStep z.left r, 𝟙 _, by
      rw [CategoryTheory.Functor.map_id, comp_id]
      exact eqn⟩
  refine ⟨a, f, fun b => ⟨?_, ?_⟩⟩
  · intro g g' e
    refine Hom.ext ((cocart_step z.left r).ext (congrArg (fun h => h.left) e) ?_)
    exact (cancel_epi (𝟙 z.right)).mp (congrArg (fun h => h.right) e)
  · intro h
    obtain ⟨g, hg, bg⟩ := structureMapUniversal a b f.left
      (cocart_step z.left r) (after_step z.left r) h.left h.right
      ((congrArg (fun u => u.underlying.base) h.w.symm).trans (comp_id _)) (by
        rw [← assoc]
        exact h.w.trans (congrArg (· ≫ _) eqn.symm))
    exact ⟨g, CommaMorphism.ext hg ((id_comp _).trans bg)⟩

end KanIndex

end

end OAI.Geometry.Skein.DiskDensity
