import OAI.CategoryTheory.DG.LabelReflection
import OAI.Geometry.Skein.Cylinder.BoundaryPaths
import OAI.Geometry.Skein.Cylinder.Reversal

/-!
Projection to two consecutive groups of slots splits a labeled operation into compatible parts. The
source and the two projections are uniquely determined up to transport.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.IndexedSubstitution.Map
open _root_.CategoryTheory Functor
universe t t' w w' u v

variable {I : Type u} [Category.{v} I]
    {C : I → Type t} [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C]
      [∀ i, InputOrder (C i)] [OrderPreservingFamily C]
    {D : I → Type t'} [∀ i, SubstitutionSystem.{w'} (D i)] [IndexedSubstitution D]
      [∀ i, InputOrder (D i)] [OrderPreservingFamily D]

lemma reflects
    {p : IndexedSubstitution.Map C D (𝟭 _)} {hp}
    {r : IndexedSubstitution.Map C C (𝟭 _)} {hr}
    {s : IndexedSubstitution.Map D D (𝟭 _)} {hs}
    (e : ∀ i, (r.map i).raw ⋙ (p.map i).raw =
      (p.map i).raw ⋙ (s.map i).raw) :
    r.reverseTotalMap hr ⋙ p.orderedTotalMap hp = p.orderedTotalMap hp ⋙ s.reverseTotalMap hs := by
  unfold reverseTotalMap orderedTotalMap
  rw [← IndexedCat.Change.totalMap_join, ← IndexedCat.Change.totalMap_join]
  refine congrArg IndexedCat.Change.totalMap (IndexedCat.Change.fiberMap_ext fun i =>
    ProjectionSubcategory.eq_of_comp_forget ?_)
  suffices ((r.map i).raw ⋙ TermContext.mirror) ⋙ (p.map i).raw =
      (p.map i).raw ⋙ ((s.map i).raw ⋙ TermContext.mirror) from
    congrArg ((InputOrder.orderedSubcategory (C i)).forget ⋙ ·) this
  rw [Functor.assoc, SubstitutionMap.mirror_comm, ← Functor.assoc, e]
  rfl

end CategoryTheory.DG.IndexedSubstitution.Map

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder

universe u
variable {I : Type u} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

abbrev SpacedLabels := OrderedTotalContext (LabeledBoundary.SpacedBoundary h Y)

abbrev UnspacedLabels := OrderedTotalContext (LabeledBoundary.ConstantBoundary h Y)

abbrev SpacedBoundaries := OrderedTotalContext (IndexedBoundary h .spaced Y)

abbrev UnspacedBoundaries := OrderedTotalContext (IndexedBoundary h .unspaced Y)

abbrev forgetSpacing : SpacedLabels h Y ⥤ UnspacedLabels h Y :=
  (LabeledBoundary.forgetHeights h Y).orderedTotalMap (LabeledBoundary.keeps_forgetHeights h Y)

abbrev eraseSpacing : SpacedBoundaries h Y ⥤ UnspacedBoundaries h Y :=
  (IndexedBoundary.forgetHeights h .spaced Y).orderedTotalMap
    (IndexedBoundary.keeps_forgetHeights h .spaced Y)

abbrev realizeSpaced : SpacedLabels h Y ⥤ SpacedBoundaries h Y :=
  (LabeledBoundary.realizeHeightsParameterHeight h Y).orderedTotalMap
    (fun _ => LabeledBoundary.keeps_realizeHeights _)

abbrev realizeUnspaced : UnspacedLabels h Y ⥤ UnspacedBoundaries h Y :=
  (LabeledBoundary.realizeHeightsTrivialHeight h Y).orderedTotalMap
    (fun _ => LabeledBoundary.keeps_realizeHeights _)

abbrev reflectSpaced : SpacedLabels h Y ⥤ SpacedLabels h Y :=
  (LabeledBoundary.mirrorParameterHeight h Y).reverseTotalMap
    (fun _ => LabeledBoundary.mirror_reverses)

abbrev reflectUnspaced : UnspacedLabels h Y ⥤ UnspacedLabels h Y :=
  (LabeledBoundary.mirrorTrivialHeight h Y).reverseTotalMap
    (fun _ => LabeledBoundary.mirror_reverses)

abbrev reflectBoundaries (m) :
    OrderedTotalContext (IndexedBoundary h m Y) ⥤ OrderedTotalContext (IndexedBoundary h m Y) :=
  (IndexedBoundary.mirror h m Y).reverseTotalMap (IndexedBoundary.reverses_mirror h Y m)

lemma forgetSpacingS : PreservesCuts (forgetSpacing h Y) :=
  ((LabeledBoundary.forgetHeights h Y).orderedStrictOnSlots _).preservesSlots.toPreservesCuts

lemma eraseSpacingS : PreservesCuts (eraseSpacing h Y) :=
  ((IndexedBoundary.forgetHeights h .spaced Y).orderedStrictOnSlots
      _).preservesSlots.toPreservesCuts

lemma realizeSpacedS : PreservesCuts (realizeSpaced h Y) :=
  ((LabeledBoundary.realizeHeightsParameterHeight h Y).orderedStrictOnSlots
      _).preservesSlots.toPreservesCuts

lemma realizeUnspacedS : PreservesCuts (realizeUnspaced h Y) :=
  ((LabeledBoundary.realizeHeightsTrivialHeight h Y).orderedStrictOnSlots
      _).preservesSlots.toPreservesCuts

lemma spacedLabelsRS : PreservesCuts (reflectSpaced h Y) :=
  ((LabeledBoundary.mirrorParameterHeight h Y).reversePreservesSlots _).toPreservesCuts

lemma unspacedLabelsRS : PreservesCuts (reflectUnspaced h Y) :=
  ((LabeledBoundary.mirrorTrivialHeight h Y).reversePreservesSlots _).toPreservesCuts

lemma leadRS (m) : PreservesCuts (reflectBoundaries h Y m) :=
  ((IndexedBoundary.mirror h m Y).reversePreservesSlots _).toPreservesCuts

lemma realize_forgetSpacing :
    realizeSpaced h Y ⋙ eraseSpacing h Y = forgetSpacing h Y ⋙ realizeUnspaced h Y := by
  unfold realizeSpaced eraseSpacing forgetSpacing realizeUnspaced
    IndexedSubstitution.Map.orderedTotalMap
  rw [← IndexedCat.Change.totalMap_join, ← IndexedCat.Change.totalMap_join]
  refine congrArg IndexedCat.Change.totalMap (IndexedCat.Change.fiberMap_ext fun i => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ProjectionSubcategory.Mor.ext (TermContext.hom_ext
      fun _ => LabeledBoundary.Composition.realizeHeights_erase _)

lemma forgetSpacingR :
    reflectSpaced h Y ⋙ forgetSpacing h Y = forgetSpacing h Y ⋙ reflectUnspaced h Y := by
  refine IndexedSubstitution.Map.reflects (fun i => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TermContext.hom_ext fun k => LabeledBoundary.Composition.map_rev (LabeledBoundary.down _)
    (fun _ => rfl) (LabeledBoundary.read (f.term k))

lemma eraseSpacingR :
    reflectBoundaries h Y .spaced ⋙ eraseSpacing h Y = eraseSpacing h Y ⋙ reflectBoundaries h
      Y .unspaced := by
  refine IndexedSubstitution.Map.reflects (fun i => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TermContext.hom_ext fun k => Composition.erase_rev (IndexedBoundary.read (f.term k))

lemma realizeSpacedR :
    reflectSpaced h Y ⋙ realizeSpaced h Y = realizeSpaced h Y ⋙ reflectBoundaries h Y .spaced := by
  refine IndexedSubstitution.Map.reflects (fun i => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TermContext.hom_ext fun k => LabeledBoundary.Composition.realizeHeights_rev
    (LabeledBoundary.up _) (fun _ => rfl)
    (LabeledBoundary.read (f.term k))

lemma realizeUnspacedR :
    reflectUnspaced h Y ⋙ realizeUnspaced h Y = realizeUnspaced h Y ⋙ reflectBoundaries h
      Y .unspaced := by
  refine IndexedSubstitution.Map.reflects (fun i => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact TermContext.hom_ext fun k => LabeledBoundary.Composition.realizeHeights_rev
    (LabeledBoundary.trivialHeight _) (fun _ => flipHeight_one.symm)
    (LabeledBoundary.read (f.term k))

abbrev includeConstant :
    OrderedContext (LabeledBoundary.UnspacedBoundary h Y) ⥤ UnspacedLabels h Y :=
  Grothendieck.fiberInclusion (preservesOrderedContexts
      (LabeledBoundary.ConstantBoundary h Y)).restriction (.op Topology.Prism.unit)

lemma includeConstantS : PreservesCuts (includeConstant h Y) :=
  (Grothendieck.strictOnSlots_fiberInclusion _ _).preservesSlots.toPreservesCuts

lemma includeConstantR : LabeledBoundary.mirrorUnspacedBoundaryDirect h Y ⋙ includeConstant h Y =
    includeConstant h Y ⋙ reflectUnspaced h Y :=
  (((LabeledBoundary.mirrorTrivialHeight h Y).reverseChange _).totalMap_fiberInclusion _).symm

abbrev pathEmbedding (i : I) :
    OrderedContext (PathColor (SurfacePoints h (Y i))) ⥤ UnspacedLabels h Y :=
  LabeledBoundary.embed h Y i ⋙ includeConstant h Y

lemma pathEmbeddingS (i : I) : PreservesCuts (pathEmbedding h Y i) :=
  (LabeledBoundary.embed_tight h Y i).toPreservesCuts.comp (includeConstantS h Y)

lemma pathEmbeddingR (i : I) : PathColor.reverse _ ⋙ pathEmbedding h Y i =
    pathEmbedding h Y i ⋙ reflectUnspaced h Y := by
  have e : PathColor.reverse _ ⋙ LabeledBoundary.embed h Y i =
      LabeledBoundary.embed h Y i ⋙ LabeledBoundary.mirrorUnspacedBoundaryDirect h Y := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact LabeledBoundary.embed_reverse f
  unfold pathEmbedding
  rw [← Functor.assoc, e, Functor.assoc, includeConstantR]
  rfl

end Geometry.Skein.CupDescent

end

end OAI

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

abbrev BoundaryIndex (h) (Y : I → Manifold.Collars.OrientedManifold 2) (m) :=
  OrderedTotalContext (IndexedBoundary h m Y)

abbrev shift (h) (Y : I → Manifold.Collars.OrientedManifold 2) (m) :=
  (preservesOrderedContexts (IndexedBoundary h m Y)).restriction

abbrev labelContext {p : Topology.Prismᵒᵖ} := Grothendieck.fiberInclusion (shift h Y m) p

variable {p : Topology.Prismᵒᵖ} {x y z w : BoundaryIndex h Y m}

abbrev ctx (x : BoundaryIndex h Y m) := x.fiber.obj

abbrev len (x : BoundaryIndex h Y m) := (ctx x).len

abbrev Pos (x : BoundaryIndex h Y m) := Fin (len x)

abbrev color (x : BoundaryIndex h Y m) (i : Pos x) := (ctx x).color i

abbrev singleton (x : BoundaryIndex h Y m) (i : Pos x) : BoundaryIndex h Y m :=
  ⟨x.base, ⟨⟨1, fun _ => color x i⟩, trivial⟩⟩

lemma comp_fiber (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).fiber = ((shift h Y m).act g.base).map f.fiber ≫ g.fiber := rfl

abbrev word (f : x ⟶ y) (j : Pos y) :
    Composition m (fun i => (color x i).x.pull f.base.unop) (color y j).x :=
  IndexedBoundary.read (f.fiber.hom.term j)

lemma wire_word (f : x ⟶ y) (i : Pos x) (j : Pos y) :
    slotMap f i = some j ↔ i ∈ (word f j).used :=
  TermContext.slotMap_some_iff _ _ _

lemma wire_lt (f : x ⟶ y)
    {i j : Pos x} {k l : Pos y}
    (hi : slotMap f i = some k) (hj : slotMap f j = some l)
    (h : k < l) : i < j :=
  InputOrder.Ordered.across f.fiber.permit h _ ((wire_word ..).mp hi)
    _ ((wire_word ..).mp hj)

lemma word_ordered (f : x ⟶ y) (j : Pos y) :
    (word f j).order.Pairwise (· < ·) :=
  InputOrder.Ordered.localOrder f.fiber.permit j

abbrev slice (x : BoundaryIndex h Y m) (i : Pos x) : x ⟶ singleton x i :=
  labelContext.map ⟨(ctx x).pick (fun _ => i) (fun _ _ _ => Subsingleton.elim ..),
    InputOrder.proj (TermContext.projects_pick _ (fun _ _ h => (h.ne (Subsingleton.elim ..)).elim))⟩

lemma projects_slice (x : BoundaryIndex h Y m) (i : Pos x) : Projects (slice x i) :=
  Grothendieck.Proj.mk _ (TermContext.projects_pick _
      (fun _ _ h => (h.ne (Subsingleton.elim ..)).elim))

lemma arrow_ext {f g : x ⟶ y} (b : f.base = g.base)
    (tiles : ∀ j, (word f j).tiles = (word g j).tiles)
    (sheet : ∀ j, (word f j).phaseLog = (word g j).phaseLog) : f = g := by
  obtain ⟨r, f⟩ := f
  obtain ⟨s, g⟩ := g
  cases b
  exact congrArg (Grothendieck.Hom.mk r) (ProjectionSubcategory.Mor.ext
    (TermContext.hom_ext (fun j => Cylinder.Composition.ext (tiles j) (sheet j))))

lemma fiber_comp_labelContext {t : OrderedContext (IndexedBoundary h m Y y.base)} (f : x ⟶ y)
    (g : y.fiber ⟶ t) :
    (f ≫ labelContext.map g).fiber = f.fiber ≫ g := by
  rw [comp_fiber]
  have := (shift h Y m).id_map f.fiber
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at this
  rw [this]
  rfl

lemma word_comp_slice (f : x ⟶ y) (i : Pos y) (j : Fin 1) :
    word (f ≫ slice y i) j = word f i := by
  unfold word slice
  rw [fiber_comp_labelContext]
  exact SubstitutionSystem.var_sub i f.fiber.hom.term _

lemma live_slice (x : BoundaryIndex h Y m) (i : Pos x) :
    live (slice x i) = {i} :=
  Eq.trans (Grothendieck.live_fiberInclusion _ _) <| Eq.trans (TermContext.pick_live _ (fun _ _ _ => Subsingleton.elim ..)) (Set.range_const ..)

lemma slice_ext {f g : x ⟶ y} (b : f.base = g.base)
    (h : ∀ i, f ≫ slice y i = g ≫ slice y i) : f = g := by
  apply arrow_ext b
  · intro i; have := congrArg (fun a => (word a (0 : Fin 1)).tiles) (h i)
    rwa [word_comp_slice, word_comp_slice] at this
  · intro i; have := congrArg (fun a => (word a (0 : Fin 1)).phaseLog) (h i)
    rwa [word_comp_slice, word_comp_slice] at this

structure OrderedOperations (x y : BoundaryIndex h Y m) (r : x.base ⟶ y.base) where
  t (j : Pos y) : Composition m (fun i => (color x i).x.pull r.unop) (color y j).x
  sorted (j) : (t j).order.Pairwise (· < ·)
  separated {i j} (h : i < j) : ∀ a ∈ (t i).used, ∀ b ∈ (t j).used, a < b

abbrev OrderedOperations.arrow {r : x.base ⟶ y.base} (q : OrderedOperations x y r) : x ⟶ y where
  base := r
  fiber := ⟨⟨q.t, by
    intro i j a hi hj
    rcases lt_trichotomy i j with lt|eq|lt
    · cases (q.separated lt a hi a hj).false
    · exact eq
    · cases (q.separated lt a hj a hi).false⟩, ⟨q.sorted, q.separated⟩⟩

lemma measured_at (i : Pos y) {r : x.base ⟶ y.base} (f : x ⟶ singleton y i) (hf : f.base = r) :
    ∃ t : Composition m (fun j => (color x j).x.pull r.unop) (color y i).x,
      t.tiles = (word f (0 : Fin 1)).tiles ∧ t.phaseLog = (word f (0 : Fin 1)).phaseLog ∧
      t.used = live f ∧ t.order.Pairwise (· < ·) := by
  subst r
  refine ⟨_, rfl, rfl, ?_, word_ordered f (0 : Fin 1)⟩
  ext k
  constructor
  · exact fun h => ⟨_, (wire_word ..).mpr h⟩
  · rintro ⟨j, h⟩
    cases Subsingleton.elim (α := Fin 1) j 0
    exact (wire_word ..).mp h

def Before (s t : Set (Pos x)) : Prop := ∀ a ∈ s, ∀ b ∈ t, a < b

lemma assemble (r : x.base ⟶ y.base) (a : ∀ i, x ⟶ singleton y i)
    (hr : ∀ i, (a i).base = r)
    (h : ∀ i j, i < j → Before (live (a i)) (live (a j))) :
    ∃ f : x ⟶ y, f.base = r ∧ ∀ i, f ≫ slice y i = a i := by
  choose t tile sheet used sorted using fun i => measured_at i (a i) (hr i)
  let q : OrderedOperations x y r := ⟨t, sorted, fun {i j} hij => by rw [used, used]; exact h i j hij⟩

  refine ⟨q.arrow, rfl, fun i => arrow_ext (hr i).symm ?_ ?_⟩
  · intro j; cases Subsingleton.elim (α := Fin 1) j 0
    rw [word_comp_slice]; exact tile i
  · intro j; cases Subsingleton.elim (α := Fin 1) j 0
    rw [word_comp_slice]; exact sheet i

lemma slice_live (f : x ⟶ y) (i : Pos x) (j : Pos y) :
    i ∈ live (f ≫ slice y j) ↔ slotMap f i = some j := by
  change (∃ k, _) ↔ _
  rw [show (∃ k, slotMap (f ≫ slice y j) i = some k) ↔
      (∃ k, slotMap f i = some k ∧ k ∈ live (slice y j)) from ?_, live_slice]
  · simp
  · simp only [slotMap_comp, Option.bind_eq_some_iff]
    exact ⟨fun ⟨k, b, h, s⟩ => ⟨b, h, k, s⟩, fun ⟨b, h, k, s⟩ => ⟨k, b, h, s⟩⟩

lemma before_slice (f : x ⟶ y) (i j : Pos y) (h : i < j) :
    Before (live (f ≫ slice y i)) (live (f ≫ slice y j)) :=
  fun _ a _ b => wire_lt _ ((slice_live ..).mp a) ((slice_live ..).mp b) h

lemma singleton_eq {x y : OrderedContext (IndexedBoundary h m Y p)} (i : Pos (labelContext.obj x))
    (j : Pos (labelContext.obj y)) :
    singleton (labelContext.obj x) i = singleton (labelContext.obj y) j ↔ x.obj.color i =
      y.obj.color j := by
  constructor
  · intro e
    injection e with _ e
    injection e with e
    injection e with _ e
    exact congrFun e 0
  · exact fun e => congrArg (fun c => (⟨p, ⟨⟨1, fun _ => c⟩, trivial⟩⟩ : BoundaryIndex h Y m)) e

lemma projects_base {p : x ⟶ y} (hp : Projects p) :
    ∃ e, p.base = eqToHom e := by
  rcases hp with ⟨f, hf⟩
  exact ⟨rfl, rfl⟩

lemma projects_ext {p q : x ⟶ y} (hp : Projects p) (hq : Projects q)
    (e : live p = live q) : p = q := by
  obtain ⟨_, w⟩ := HasProjections.proj_unique hp hq e
  simpa using w

lemma singleton_wire {p : x ⟶ y} (hp : Projects p)
    {i : Pos x} {j : Pos y} (w : slotMap p i = some j) :
    singleton x i = singleton y j ∧
    ∃ e, p ≫ slice y j = slice x i ≫ eqToHom e := by
  have : live (p ≫ slice y j) = live (slice x i) := by
    ext k; rw [slice_live, live_slice]
    exact ⟨fun h => (HasProjections.proj_inert hp j).unique h w, fun (h : k = i) => h ▸ w⟩
  obtain ⟨e, w⟩ :=
    HasProjections.proj_unique (projects_slice x i) (proj_comp hp (projects_slice y j)) this.symm
  exact ⟨e, e, w.symm⟩

section
variable {u v : OrderedContext (IndexedBoundary h m Y p)}
  (r : v.obj.Pos → u.obj.Pos) (hr : StrictMono r)
  (hc : ∀ i, u.obj.color (r i) = v.obj.color i)

abbrev select : labelContext.obj u ⟶ labelContext.obj v :=
  labelContext.map ⟨TermContext.select _ _ r hr.injective hc,
    InputOrder.proj (TermContext.projects_select r hr hc)⟩

lemma projects_select : Projects (select r hr hc) :=
  Grothendieck.Proj.mk _ (TermContext.projects_select r hr hc)

lemma wire_select (i j) : slotMap (select r hr hc) i = some j ↔ i = r j := by
  rw [wire_word]
  change i ∈ SubstitutionSystem.used (u.obj.asVar _ _ (hc j)) ↔ _
  rw [TermContext.used_asVar]
  rfl

end

lemma projects_exists (e : x.base = y.base) (r : Pos y → Pos x)
    (hr : StrictMono r) (c : ∀ i, singleton x (r i) = singleton y i) :
    ∃ p : x ⟶ y, Projects p ∧ ∀ i j, (slotMap p i = some j ↔ i = r j) := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  cases e
  exact ⟨_, projects_select r hr (fun i => (singleton_eq ..).mp (c i)),
      wire_select r hr (fun i => (singleton_eq ..).mp (c i))⟩

lemma projects_singleton_slot {j : Pos y} {p : x ⟶ singleton y j} (hp : Projects p) :
    ∃ i : Pos x, singleton x i = singleton y j ∧ live p = {i} := by
  obtain ⟨i, wi, u⟩ := HasProjections.proj_inert hp (0 : Fin 1)
  refine ⟨i, (singleton_wire hp wi).1, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
        ⟨_, wi⟩)⟩

  rintro k ⟨j, wk⟩
  cases Subsingleton.elim (α := Fin 1) j 0
  exact u k wk

lemma projects_of_slices {f : x ⟶ y} (b : ∃ e, f.base = eqToHom e)
    (h : ∀ i, Projects (f ≫ slice y i)) : Projects f := by
  obtain ⟨e, b⟩ := b
  choose r c l using fun i => projects_singleton_slot (h i)
  have w i : slotMap f (r i) = some i := (slice_live ..).mp (by rw [l]; exact rfl)
  obtain ⟨p, hp, wp⟩ := projects_exists e r (fun i j => wire_lt _ (w i) (w j)) c
  suffices f = p from this ▸ hp
  apply slice_ext (b.trans (projects_base hp).choose_spec.symm)
  intro i
  apply projects_ext (h i) (proj_comp hp (projects_slice y i))
  ext k
  rw [l, slice_live, wp]
  rfl

lemma unitDecoration_slice {p : y ⟶ z} (hp : Projects p) {i : Pos y} (hi : i ∈ live p) :
    ∃ b : z ⟶ singleton y i, Projects b ∧ p ≫ b = slice y i := by
  obtain ⟨j, w⟩ := hi
  obtain ⟨-, e, s⟩ := singleton_wire hp w
  have : Projects (eqToHom e.symm) := by
    exact (show ∀ {x y : BoundaryIndex h Y m} (e : x = y), Projects (eqToHom e)
      from fun e => by cases e; exact proj_id _) _
  exact ⟨_, proj_comp (projects_slice z j) this, by rw [← Category.assoc, s]; simp⟩

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
variable {x y z a b : BoundaryIndex h Y m}

structure OrderedCut (p : y ⟶ a) (q : y ⟶ b) : Prop extends Cuts p q where
  before : Before (live p) (live q)

variable {p : y ⟶ a} {q : y ⟶ b}

lemma mono_base (hp : Projects p) : Mono p.base := by
  obtain ⟨e, b⟩ := projects_base hp
  rw [b]; infer_instance

lemma cut_cover (c : Cuts p q) (i : Pos y) : i ∈ live p ∨ i ∈ live q := by
  rw [c.compl]; exact Classical.em _

lemma cut_ext (c : Cuts p q) {f g : x ⟶ y}
    (l : f ≫ p = g ≫ p) (r : f ≫ q = g ≫ q) : f = g := by
  have := mono_base c.fst
  apply slice_ext ((cancel_mono p.base).mp (congrArg CategoryTheory.DG.Grothendieck.Hom.base l))
  intro i
  rcases cut_cover c i with i|i
  · obtain ⟨_, _, w⟩ := unitDecoration_slice c.fst i
    rw [← w, ← Category.assoc, ← Category.assoc, l]
  · obtain ⟨_, _, w⟩ := unitDecoration_slice c.snd i
    rw [← w, ← Category.assoc, ← Category.assoc, r]

lemma cut_projects (c : Cuts p q) {f : x ⟶ y}
    (l : Projects (f ≫ p)) (r : Projects (f ≫ q)) : Projects f := by
  apply projects_of_slices
  · obtain ⟨e, b⟩ := projects_base l
    obtain ⟨e', b'⟩ := projects_base c.fst
    rw [CategoryTheory.DG.Grothendieck.comp_base, b'] at b
    exact ⟨e.trans e'.symm, by rw [← eqToHom_trans e e'.symm, ← b]; simp⟩
  intro i
  rcases cut_cover c i with i|i
  · obtain ⟨_, h, w⟩ := unitDecoration_slice c.fst i
    rw [← w, ← Category.assoc]; exact proj_comp l h
  · obtain ⟨_, h, w⟩ := unitDecoration_slice c.snd i
    rw [← w, ← Category.assoc]; exact proj_comp r h

lemma cut_active (c : Cuts p q) (f : x ⟶ y) :
    live (f ≫ p) ∪ live (f ≫ q) = live f := by
  refine Set.Subset.antisymm (Set.union_subset (live_comp_le ..) (live_comp_le ..)) ?_
  rintro i ⟨j, w⟩
  rw [Set.mem_union, mem_live_comp w, mem_live_comp w]
  exact cut_cover c j

private def ProjectionCompatible (p : y ⟶ a) (f : x ⟶ a) {i : Pos y}
    (u : x ⟶ singleton y i) : Prop :=
  ∀ {j : Pos a}, slotMap p i = some j → ∃ e, f ≫ slice a j = u ≫ eqToHom e

private lemma gives (p : y ⟶ a) (hp : Projects p) (f : x ⟶ a)
    (s : x.base ⟶ y.base) (b : f.base = s ≫ p.base) (i : Pos y) (h : i ∈ live p) :
    ∃ u : x ⟶ singleton y i, u.base = s ∧ ProjectionCompatible p f u := by
  obtain ⟨k, -, g⟩ := unitDecoration_slice hp h
  refine ⟨f ≫ k, ?_, fun {j} w => ?_⟩
  · rw [CategoryTheory.DG.Grothendieck.comp_base, b, Category.assoc, ← CategoryTheory.DG.Grothendieck.comp_base, g]
    rfl
  · obtain ⟨-, e, w'⟩ := singleton_wire hp w
    refine ⟨e, ?_⟩
    have := HasProjections.proj_epi hp
    rw [Category.assoc]
    exact congrArg (f ≫ ·) ((cancel_epi p).mp (by rw [w', ← Category.assoc, g]))

private lemma vacant (f : x ⟶ a) {i : Pos y} (h : i ∉ live p) (u : x ⟶ singleton y i) :
    ProjectionCompatible p f u := fun w => (h ⟨_, w⟩).elim

private lemma projectionCompatible_wire {f : x ⟶ a} {i : Pos y} {u : x ⟶ singleton y i}
    (h : ProjectionCompatible p f u) {j} (w : slotMap p i = some j)
    {k} (l : k ∈ live u) : slotMap f k = some j := by
  obtain ⟨e, h⟩ := h w
  rwa [← slice_live, h, (show Active (eqToHom e) from fun _ => ⟨_, slotMap_eqToHom ..⟩).live_comp]

private lemma projectionCompatible_before {f : x ⟶ a} {i j : Pos y}
    (lt : i < j) {u : x ⟶ singleton y i} {v : x ⟶ singleton y j}
    (hp : Projects p) (h : ProjectionCompatible p f u) (h' : ProjectionCompatible p f v)
    (wi : i ∈ live p) (wj : j ∈ live p) :
    Before (live u) (live v) := by
  obtain ⟨i, wi⟩ := wi
  obtain ⟨j, wj⟩ := wj
  intro k hk l hl
  apply wire_lt _ (projectionCompatible_wire h wi hk) (projectionCompatible_wire h' wj hl)
  rcases lt_trichotomy (α := Pos a) i j with h|rfl|h
  · exact h
  · cases lt.ne ((HasProjections.proj_inert hp _).unique wi wj)
  · cases lt.not_gt (wire_lt _ wj wi h)

private lemma projectionCompatible_eq (hp : Projects p) (f : x ⟶ a) (k : x ⟶ y)
    (b : k.base ≫ p.base = f.base)
    (l : ∀ i, ProjectionCompatible p f (k ≫ slice y i)) :
    k ≫ p = f := by
  apply slice_ext b
  intro j
  obtain ⟨i, w, -⟩ := HasProjections.proj_inert hp j
  obtain ⟨_, h⟩ := l i w
  obtain ⟨-, _, g⟩ := singleton_wire hp w
  rw [h, Category.assoc, g, Category.assoc]

lemma OrderedCut.split (c : OrderedCut p q) (s : x.base ⟶ y.base)
    (f : x ⟶ a) (g : x ⟶ b)
    (l : f.base = s ≫ p.base) (r : g.base = s ≫ q.base)
    (lt : Before (live f) (live g)) :
    ∃ k : x ⟶ y, k.base = s ∧ k ≫ p = f ∧ k ≫ q = g := by
  have pieces (i : Pos y) :
      ∃ u : x ⟶ singleton y i, u.base = s ∧ ProjectionCompatible p f u ∧ ProjectionCompatible q g u := by
    by_cases h : i ∈ live p
    · obtain ⟨u, b, hf⟩ := gives _ c.fst f _ l i h
      exact ⟨u, b, hf, vacant _ (by rw [c.compl]; exact fun w => w h) u⟩
    · obtain ⟨u, b, hg⟩ := gives _ c.snd g _ r i (by rw [c.compl]; exact h)
      exact ⟨u, b, vacant _ h u, hg⟩
  choose u bu left right using pieces
  obtain ⟨k, bk, ek⟩ := assemble s u bu (by
    intro i j hij
    rcases cut_cover c.toCuts i with hi|hi <;>
      rcases cut_cover c.toCuts j with hj|hj
    · exact projectionCompatible_before hij c.fst (left i) (left j) hi hj
    · obtain ⟨_, wi⟩ := hi; obtain ⟨_, wj⟩ := hj
      exact fun _ a _ b =>
        lt _ ⟨_, projectionCompatible_wire (left i) wi a⟩ _ ⟨_, projectionCompatible_wire (right j) wj b⟩
    · cases hij.not_gt (c.before _ hj _ hi)
    · exact projectionCompatible_before hij c.snd (right i) (right j) hi hj)
  subst s
  exact ⟨k, rfl,
    projectionCompatible_eq c.fst f k l.symm (fun i => by rw [ek]; exact left i),
    projectionCompatible_eq c.snd g k r.symm (fun i => by rw [ek]; exact right i)⟩

lemma OrderedCut.unique (c : OrderedCut p q) {f : x ⟶ a} {g : x ⟶ b} (d : OrderedCut f g) :
    ∃ e : x = y, f = eqToHom e ≫ p ∧ g = eqToHom e ≫ q := by
  obtain ⟨e, h⟩ := projects_base c.fst
  obtain ⟨_, h'⟩ := projects_base c.snd
  obtain ⟨i, w⟩ := projects_base d.fst
  obtain ⟨_, w'⟩ := projects_base d.snd
  obtain ⟨k, -, rfl, rfl⟩ := c.split (eqToHom (i.trans e.symm)) f g
    (by rw [h, w, eqToHom_trans]) (by rw [h', w', eqToHom_trans]) d.before
  obtain ⟨e, v⟩ := HasProjections.proj_unique (proj_id x)
    (cut_projects c.toCuts d.fst d.snd) (by rw [live_id, ← cut_active c.toCuts k, d.compl,
      Set.union_compl_self])
  rw [Category.id_comp] at v
  subst k
  exact ⟨e, rfl, rfl⟩

end

end OAI.Geometry.Skein.ReflectedComposition
