import OAI.CategoryTheory.FlaggedSlots.Finality
import OAI.Geometry.Skein.Cylinder.OrderedInputs

/-!
Horizontal transport of slot data factors uniquely along an indexed route. This gives common
refinements for pairs of routes.
-/

/-! ## `CategoryTheory.FlaggedSlots.FlagSystem` of surface placements -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.Cylinder

variable {I : Type} {Y : I → Geometry.Manifold.Collars.OrientedManifold 2}
  {p q r : Topology.Prismᵒᵖ} {h : PhaseMode}

structure CategoryTheory.FlaggedSlots.IndexedRoute
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) (p : Topology.Prismᵒᵖ) where
  src : I
  dst : I
  route : PlacementPrism p.unop (Y src) (Y dst)

namespace CategoryTheory.FlaggedSlots.IndexedRoute

def id (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) (p : Topology.Prismᵒᵖ) (i : I) :
    IndexedRoute Y p :=
  ⟨i, i, .refl ..⟩

def pull (a : IndexedRoute Y p) (f : p ⟶ q) : IndexedRoute Y q :=
  ⟨a.src, a.dst, a.route.pull f.unop⟩

inductive Seq : IndexedRoute Y p → IndexedRoute Y p → IndexedRoute Y p → Prop
| mk {i j k : I} (a b) : Seq ⟨i,j,a⟩ ⟨j,k,b⟩ ⟨i,k,a.seq b⟩

variable {a b c d : IndexedRoute Y p}

lemma Seq.unique (h : Seq a b c) (k : Seq a b d) : c = d := by
  cases h; cases k; rfl

lemma Seq.left (h : Seq a b c) {i : I} (e : a = id Y p i) :
    c = b := by
  subst a; cases h; rfl

lemma Seq.right (h : Seq a b c) {i : I} (e : b = id Y p i) :
    c = a := by
  subst b; cases h; rfl

end CategoryTheory.FlaggedSlots.IndexedRoute

section
variable {x y z : Geometry.Skein.DiskDescent.SurfaceContexts h Y}

abbrev CategoryTheory.FlaggedSlots.index (x : Geometry.Skein.DiskDescent.SurfaceContexts h Y)
    (i : Slot x) :
    I :=
  (x.fiber.obj.color i).i

abbrev CategoryTheory.FlaggedSlots.slotField (x : Geometry.Skein.DiskDescent.SurfaceContexts h Y)
    (i : Slot x) :
    BoundaryPrism h (Y (CategoryTheory.FlaggedSlots.index x i)) x.base.unop :=
  (x.fiber.obj.color i).x

abbrev CategoryTheory.FlaggedSlots.output (f : x ⟶ y) (j : Slot y) :
    Composition .spaced (fun i : Slot x => (CategoryTheory.FlaggedSlots.slotField x i).pull
        f.base.unop) (CategoryTheory.FlaggedSlots.slotField y j) :=
  IndexedBoundary.read (f.fiber.hom.term j)

lemma CategoryTheory.FlaggedSlots.wiring (f : x ⟶ y) (i : Slot x) (j : Slot y) :
    slotMap f i = some j ↔ i ∈ (CategoryTheory.FlaggedSlots.output f j).used :=
  TermContext.slotMap_some_iff f.fiber.hom i j

variable {f : x ⟶ y} {g : y ⟶ z}
variable {i : Slot x} {j : Slot y} {k : Slot z}

def CategoryTheory.FlaggedSlots.routePiece (e : slotMap f i = some j) :
    RectPrism y.base.unop (Y (CategoryTheory.FlaggedSlots.index x i))
      (Y (CategoryTheory.FlaggedSlots.index y j)) :=
  (CategoryTheory.FlaggedSlots.output f j).box ⟨i, (CategoryTheory.FlaggedSlots.wiring ..).mp e⟩

def CategoryTheory.FlaggedSlots.indexedRoute (e : slotMap f i = some j) :
    CategoryTheory.FlaggedSlots.IndexedRoute Y y.base :=
  ⟨CategoryTheory.FlaggedSlots.index x i, CategoryTheory.FlaggedSlots.index y j,
      (CategoryTheory.FlaggedSlots.routePiece e).placementPrism⟩

lemma CategoryTheory.FlaggedSlots.routePiece_mem (e : slotMap f i = some j) :
    ⟨i, CategoryTheory.FlaggedSlots.routePiece e⟩ ∈
      (CategoryTheory.FlaggedSlots.output f j).tiles :=
  (CategoryTheory.FlaggedSlots.output f j).box_mem ⟨i, (CategoryTheory.FlaggedSlots.wiring ..).mp e⟩

lemma CategoryTheory.FlaggedSlots.routePiece_eq (e : slotMap f i = some j)
    {v : RectPrism y.base.unop (Y (CategoryTheory.FlaggedSlots.index x i))
        (Y (CategoryTheory.FlaggedSlots.index y j))}
    (m : ⟨i, v⟩ ∈ (CategoryTheory.FlaggedSlots.output f j).tiles) :
      CategoryTheory.FlaggedSlots.routePiece e = v :=
  (CategoryTheory.FlaggedSlots.output f j).box_eq _ _ m

lemma CategoryTheory.FlaggedSlots.indexedRoute_eq (e : slotMap f i = some j)
    {v : RectPrism y.base.unop (Y (CategoryTheory.FlaggedSlots.index x i))
        (Y (CategoryTheory.FlaggedSlots.index y j))}
    (m : ⟨i, v⟩ ∈ (CategoryTheory.FlaggedSlots.output f j).tiles) :
    CategoryTheory.FlaggedSlots.indexedRoute e = ⟨CategoryTheory.FlaggedSlots.index x i,CategoryTheory.FlaggedSlots.index y j,v.placementPrism⟩ := by rw [CategoryTheory.FlaggedSlots.indexedRoute,CategoryTheory.FlaggedSlots.routePiece_eq e m]

lemma CategoryTheory.FlaggedSlots.wiring_of {v : RectPrism y.base.unop
      (Y (CategoryTheory.FlaggedSlots.index x i)) (Y (CategoryTheory.FlaggedSlots.index y j))}
    (m : ⟨i, v⟩ ∈ (CategoryTheory.FlaggedSlots.output f j).tiles) :
    slotMap f i = some j :=
  (CategoryTheory.FlaggedSlots.wiring ..).mpr ((InputRect.mem_used ..).mpr ⟨_, m, rfl⟩)

lemma CategoryTheory.FlaggedSlots.along (e : slotMap f i = some j) (d : slotMap g j = some k) :
    slotMap (f ≫ g) i = some k := by rw [slotMap_comp,e]; exact d

lemma CategoryTheory.FlaggedSlots.routePiece_comp (e : slotMap f i = some j)
    (d : slotMap g j = some k) :
    CategoryTheory.FlaggedSlots.routePiece (CategoryTheory.FlaggedSlots.along e d) =
      ((CategoryTheory.FlaggedSlots.routePiece e).pull g.base.unop).seq
      (CategoryTheory.FlaggedSlots.routePiece d) := by
  apply CategoryTheory.FlaggedSlots.routePiece_eq
  change _ ∈ InputRect.sub (CategoryTheory.FlaggedSlots.output g k).tiles
    (fun j => (CategoryTheory.FlaggedSlots.output f j).tiles.map (InputRect.pull g.base.unop))
  exact List.mem_flatMap.mpr ⟨_, CategoryTheory.FlaggedSlots.routePiece_mem d, List.mem_map.mpr
    ⟨_, List.mem_map.mpr ⟨_, CategoryTheory.FlaggedSlots.routePiece_mem e, rfl⟩, rfl⟩⟩

lemma CategoryTheory.FlaggedSlots.indexedRoute_comp (e : slotMap f i = some j)
    (d : slotMap g j = some k) :
    CategoryTheory.FlaggedSlots.IndexedRoute.Seq ((CategoryTheory.FlaggedSlots.indexedRoute e).pull
        g.base) (CategoryTheory.FlaggedSlots.indexedRoute d)
      (CategoryTheory.FlaggedSlots.indexedRoute (CategoryTheory.FlaggedSlots.along e d)) := by
  unfold CategoryTheory.FlaggedSlots.indexedRoute
  rw [CategoryTheory.FlaggedSlots.routePiece_comp e d]
  exact .mk _ _

structure CategoryTheory.FlaggedSlots.VerticalMap (f : x ⟶ y) : Prop where
  same : x.base = y.base
  base : f.base = eqToHom same
  endpt {i : Slot x} {j : Slot y} (e : slotMap f i = some j) :
    CategoryTheory.FlaggedSlots.indexedRoute e = CategoryTheory.FlaggedSlots.IndexedRoute.id _ _ (CategoryTheory.FlaggedSlots.index y j)

namespace CategoryTheory.FlaggedSlots.VerticalMap

lemma left (v : VerticalMap f) (e : slotMap f i = some j) (d : slotMap g j = some k) :
    indexedRoute (along e d) = indexedRoute d :=
  (indexedRoute_comp e d).left (i := index y j) (by rw [v.endpt];rfl)

lemma right (v : VerticalMap g) (e : slotMap f i = some j) (d : slotMap g j = some k) :
    indexedRoute (along e d) = (indexedRoute e).pull g.base :=
  (indexedRoute_comp e d).right (v.endpt d)

lemma comp (v : VerticalMap f) (w : VerticalMap g) : VerticalMap (f ≫ g) where
  same := v.same.trans w.same
  base := by rw [OAI.CategoryTheory.DG.Grothendieck.comp_base,v.base,w.base,eqToHom_trans]
  endpt {i k} h := by
    have s := h
    rw [slotMap_comp, Option.bind_eq_some_iff] at s
    obtain ⟨j, e, d⟩ := s
    exact (v.left e d).trans (w.endpt d)

lemma of_proj (hf : Projects f) : VerticalMap f := by
  cases hf with
  | @mk p a b q hq =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨q, ord⟩ := q
    change Projects q at hq
    obtain ⟨r, hr⟩ := hq
    refine ⟨rfl, rfl, ?_⟩
    intro i j e
    have s := (wiring ..).mp e
    change i ∈ SubstitutionSystem.used (SubstitutionSystem.var a (r j)) at s
    rw [SubstitutionSystem.used_var] at s
    cases show i = r j from s
    exact indexedRoute_eq e (List.mem_singleton.mpr rfl)

lemma pull_inj (v : VerticalMap g) :
    Function.Injective (fun a : IndexedRoute Y y.base => a.pull g.base) := by
  rw [v.base]
  obtain ⟨_, _⟩ := y
  obtain ⟨_, _⟩ := z
  cases v.same
  exact fun _ _ e => e

end CategoryTheory.FlaggedSlots.VerticalMap

def CategoryTheory.FlaggedSlots.flagSystem (h : PhaseMode)
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) :
    CategoryTheory.FlaggedSlots.FlagSystem (Geometry.Skein.DiskDescent.SurfaceContexts h Y) where
  vert _ _ f := CategoryTheory.FlaggedSlots.VerticalMap f
  mult := {
    id_mem := fun x => CategoryTheory.FlaggedSlots.VerticalMap.of_proj (Projects.id_mem x)
    comp_mem := fun _ _ => CategoryTheory.FlaggedSlots.VerticalMap.comp
  }
  compatible {x} a := CategoryTheory.FlaggedSlots.index x a.1 = CategoryTheory.FlaggedSlots.index x a.2
  agrees l := CategoryTheory.FlaggedSlots.indexedRoute l.fst = CategoryTheory.FlaggedSlots.indexedRoute l.snd
  self := by
    rintro x y f ⟨i, i'⟩ ⟨j, j'⟩ l e
    have d := l.diagonal_out e
    cases show i = i' from e
    cases show j = j' from d
    rfl
  shape _ e := ⟨congrArg CategoryTheory.FlaggedSlots.IndexedRoute.src e, congrArg CategoryTheory.FlaggedSlots.IndexedRoute.dst e⟩
  past l v e := by rw [v.endpt,v.endpt,e]
  pair l m e d := (CategoryTheory.FlaggedSlots.indexedRoute_comp l.fst m.fst).unique (by
    rw [e, d]; exact CategoryTheory.FlaggedSlots.indexedRoute_comp l.snd m.snd)
  agrees_of_comp := by
    intro x y z f g a b c l m h e
    have last := congrArg CategoryTheory.FlaggedSlots.IndexedRoute.dst e
    change CategoryTheory.FlaggedSlots.index z c.1 = CategoryTheory.FlaggedSlots.index z c.2 at last
    rcases h with hf|hg
    · have v := CategoryTheory.FlaggedSlots.VerticalMap.of_proj hf
      rw [v.left l.fst m.fst, v.left l.snd m.snd] at e
      exact ⟨by rw [v.endpt, v.endpt, show CategoryTheory.FlaggedSlots.index y b.1 = CategoryTheory.FlaggedSlots.index y b.2 from congrArg CategoryTheory.FlaggedSlots.IndexedRoute.src e], e⟩
    · rw [hg.right l.fst m.fst, hg.right l.snd m.snd] at e
      exact ⟨hg.pull_inj e, by rw [hg.endpt, hg.endpt, last]⟩

theorem CategoryTheory.FlaggedSlots.unmarked {R : (CategoryTheory.FlaggedSlots.flagSystem h Y).Flag
      x} {S : (CategoryTheory.FlaggedSlots.flagSystem h Y).Flag y}
    (hf : CategoryTheory.FlaggedSlots.FlagSystem.PreservesFlag f R S) :
      Geometry.Skein.DiskDescent.HasCommonRoutes f := by
  rintro j ⟨i, b⟩ m ⟨i', b'⟩ m'
  let l : CategoryTheory.FlaggedSlots.MapsPair f (i, i') (j, j) :=
    ⟨CategoryTheory.FlaggedSlots.wiring_of m, CategoryTheory.FlaggedSlots.wiring_of m'⟩
  have eq :
      CategoryTheory.FlaggedSlots.indexedRoute l.fst = CategoryTheory.FlaggedSlots.indexedRoute
        l.snd :=
    (hf l (S.diagonal rfl)).1
  rw [CategoryTheory.FlaggedSlots.indexedRoute_eq _ m, CategoryTheory.FlaggedSlots.indexedRoute_eq _
      m'] at eq
  rcases CategoryTheory.FlaggedSlots.IndexedRoute.mk.inj eq with ⟨e, -, d⟩
  exact ⟨e, d⟩

end

structure CategoryTheory.FlaggedSlots.TargetRoute
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) (p : Topology.Prismᵒᵖ) (i : I) where
  dst : I
  route : PlacementPrism p.unop (Y i) (Y dst)

def CategoryTheory.FlaggedSlots.TargetRoute.indexedRoute {i : I}
    (d : CategoryTheory.FlaggedSlots.TargetRoute Y p i) :
    CategoryTheory.FlaggedSlots.IndexedRoute Y p :=
  ⟨i, d.dst, d.route⟩

lemma CategoryTheory.FlaggedSlots.TargetRoute.indexedRoute_inj {i : I}
    {d e : CategoryTheory.FlaggedSlots.TargetRoute Y p i}
    (t : d.indexedRoute = e.indexedRoute) : d = e := by
  cases d; cases e; cases t; rfl

namespace CategoryTheory.FlaggedSlots.Strip

variable {ι : Type} {X : ι → I} {j : I}

abbrev SlotOperations (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) (p : Topology.Prismᵒᵖ)
    (X : ι → I) (j : I) :=
  InputRect p.unop (fun i => Y (X i)) (Y j)

def route (t : SlotOperations Y p X j) : IndexedRoute Y p :=
  ⟨X t.i, j, t.box.placementPrism⟩

def Vertical (t : SlotOperations Y p X j) : Prop :=
  route t = IndexedRoute.id Y p j

def Stacked (l : List (SlotOperations Y p X j)) : Prop :=
  ∀ t ∈ l, Vertical t

variable (d : ∀ i, TargetRoute Y p (X i))

abbrev dst (i : ι) := (d i).dst

def run (i : ι) : SlotOperations Y p X (dst d i) :=
  ⟨i, ⟨(d i).route, 1⟩⟩

def extend (t : SlotOperations Y p (dst d) j) : SlotOperations Y p X j :=
  InputRect.post t.box (run d t.i)

lemma height (t : SlotOperations Y p (dst d) j) :
    (extend d t).box.height = t.box.height := mul_one _

lemma lift (t : SlotOperations Y p X j) (e : route t = (d t.i).indexedRoute) :
    ∃ u : SlotOperations Y p (dst d) j, Vertical u ∧ extend d u = t := by
  obtain ⟨i, r, g⟩ := t
  change (⟨X i, j, r⟩ : IndexedRoute Y p) = (d i).indexedRoute at e
  cases e
  let v : SlotOperations Y p (dst d) (dst d i) := ⟨i, ⟨.refl .., g⟩⟩
  exact ⟨v, rfl, congrArg (InputRect.mk i) (RectPrism.ext rfl (height d v))⟩

lemma extend_inj {t u : SlotOperations Y p (dst d) j}
    (ht : Vertical t) (hu : Vertical u)
    (e : extend d t = extend d u) : t = u := by
  have r : route t = route u := ht.trans hu.symm
  have g : t.box.height = u.box.height := by rw [← height d t,e,height]
  have l : t.i = u.i := show (extend d t).i = (extend d u).i from congrArg InputRect.i e
  obtain ⟨i, r₁, g₁⟩ := t
  obtain ⟨k, r₂, g₂⟩ := u
  cases l
  cases r
  cases g
  rfl

lemma lift_list (l : List (SlotOperations Y p X j))
    (e : ∀ t ∈ l, route t = (d t.i).indexedRoute) :
    ∃ m, Stacked m ∧ m.map (extend d) = l := by
  induction l with
  | nil => exact ⟨[],by simp [Stacked],rfl⟩
  | cons t l ih =>
    obtain ⟨u, v, h⟩ := lift d t (e _ List.mem_cons_self)

    obtain ⟨m, w, h'⟩ := ih (fun _ a => e _ (List.mem_cons_of_mem _ a))
    refine ⟨u::m, ?_, by rw [List.map_cons, h, h']⟩
    simpa [Stacked] using And.intro v w

lemma extend_list_inj {l m : List (SlotOperations Y p (dst d) j)}
    (hl : Stacked l) (hm : Stacked m)
    (e : l.map (extend d) = m.map (extend d)) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons t l ih =>
    cases m with
    | nil => cases e
    | cons u m =>
      simp only [Stacked, List.forall_mem_cons] at hl hm
      simp only [List.map_cons, List.cons.injEq] at e
      rw [extend_inj d hl.1 hm.1 e.1, ih hl.2 hm.2 e.2]

variable (a : ∀ i, BoundaryPrism h (Y (X i)) p.unop) {b : BoundaryPrism h (Y j) p.unop}

def across (i : ι) : BoundaryPrism h (Y (dst d i)) p.unop :=
  (d i).route.boundaryPrism (a i)

def segment (i : ι) : Composition .spaced a (across d a i) where
  tiles := [run d i]
  phaseLog := 0
  fit := ⟨by simp [InputRect.order], by simp, by simp⟩
  composableAlong := ⟨rfl, rfl⟩
  valid := .zero
  phase_eq _ _ := by simp [InputRect.phases];rfl

lemma seg_used (i : ι) : (segment d a i).used = {i} := by
  ext
  change _ ∈ [i] ↔ _
  simp

lemma separate : DisjointSupports (fun i => (segment d a i).used) := by
  simp only [seg_used, DisjointSupports, Set.mem_singleton_iff]
  rintro i j k rfl rfl
  rfl

def precompose (t : Composition .spaced (across d a) b) : Composition .spaced a b :=
  t.sub (segment d a) (separate d a)

lemma precompose_tiles (t : Composition .spaced (across d a) b) :
    (precompose d a t).tiles = t.tiles.map (extend d) := by
  change t.tiles.flatMap (fun u => [extend d u]) = _
  generalize t.tiles = l
  induction l <;> simp [*]

lemma precompose_placement (t : Composition .spaced (across d a) b) :
    (precompose d a t).phaseLog = t.phaseLog := by
  change t.phaseLog + InputRect.sumLogs t.tiles (fun _ => 0) = _
  rw [InputRect.sumLogs_zero, add_zero]

lemma precompose_order (t : Composition .spaced (across d a) b) :
    (precompose d a t).order = t.order := by
  rw [Composition.order, precompose_tiles, InputRect.order, List.map_map]
  rfl

lemma precompose_inj {t u : Composition .spaced (across d a) b}
    (ht : Stacked t.tiles) (hu : Stacked u.tiles)
    (e : precompose d a t = precompose d a u) : t = u := by
  apply OAI.Geometry.Skein.Cylinder.Composition.ext
  · apply extend_list_inj d ht hu
    rw [← precompose_tiles, ← precompose_tiles, e]
  · rw [← precompose_placement, ← precompose_placement, e]

lemma slotField_extend (t : SlotOperations Y p (dst d) j) :
    InputRect.boundaryPrism a (extend d t) = InputRect.boundaryPrism (across d a) t :=
  InputRect.boundaryPrism_post ..

theorem strip (t : Composition .spaced a b)
    (ht : ∀ v ∈ t.tiles, route v = (d v.i).indexedRoute) :
    ∃ u, Stacked u.tiles ∧ precompose d a u = t := by
  obtain ⟨m, s, e⟩ := lift_list d t.tiles ht
  let u : Composition .spaced (across d a) b := {
    tiles := m
    phaseLog := t.phaseLog
    fit := {
      distinct := by
        have q := t.fit.distinct
        rw [← e, InputRect.order, List.map_map] at q
        exact q
      spaced := by
        intro _
        have q := t.fit.spaced rfl
        rw [← e, List.pairwise_map] at q
        simpa only [height] using q
      unspaced := by simp
    }
    composableAlong := by
      have q := t.composableAlong
      rw [← e, ComposableAlong.map_iff] at q
      exact q.swap (fun v _ => congrArg BoundaryPrism.s (slotField_extend d a v).symm)
        (fun v _ => congrArg BoundaryPrism.t (slotField_extend d a v).symm)
    valid := t.valid
    phase_eq z y := by
      rw [t.phase_eq, ← e, InputRect.phases, InputRect.phases, List.map_map]
      simp only [Function.comp_def, slotField_extend]
  }
  exact ⟨u, s, OAI.Geometry.Skein.Cylinder.Composition.ext ((precompose_tiles ..).trans e) (precompose_placement ..)⟩

end CategoryTheory.FlaggedSlots.Strip

/-! ## Horizontal-vertical factorization of arrows -/

variable {x y : Geometry.Skein.DiskDescent.SurfaceContexts h Y}

structure CategoryTheory.FlaggedSlots.HorizontalTransport
    (x : Geometry.Skein.DiskDescent.SurfaceContexts h Y) where
  base : Topology.Prismᵒᵖ
  go : x.base ⟶ base
  targetRoute (i : Slot x) : CategoryTheory.FlaggedSlots.TargetRoute Y base (CategoryTheory.FlaggedSlots.index x i)

namespace CategoryTheory.FlaggedSlots.HorizontalTransport
variable (p : HorizontalTransport x)

abbrev slotFields (i : Slot x) := (slotField x i).pull p.go.unop

def target : Geometry.Skein.DiskDescent.SurfaceContexts h Y :=
  ⟨p.base, ⟨⟨x.fiber.obj.len, fun i => ⟨_, Strip.across p.targetRoute p.slotFields i⟩⟩, trivial⟩⟩

def arrow : x ⟶ p.target :=
  ⟨p.go, ⟨⟨Strip.segment p.targetRoute p.slotFields, Strip.separate ..⟩, {
    localOrder i := show ([i]).Pairwise _ by simp
    across {i j} h k a l b := by
      cases List.mem_singleton.mp (show k ∈ [i] from a)
      cases List.mem_singleton.mp (show l ∈ [j] from b)
      exact h
  }⟩⟩

lemma wire_eq (i : Slot x) : slotMap p.arrow i = some i :=
  (wiring ..).mpr (List.mem_singleton.mpr rfl)

lemma active : Active p.arrow := fun i => ⟨_, p.wire_eq i⟩

lemma inert : Inert p.arrow :=
  fun i => ⟨i, p.wire_eq i, fun j e =>
    Option.some.inj ((p.wire_eq j).symm.trans e)⟩

lemma indexedRoute_targetRoute (i : Slot x) :
    indexedRoute (p.wire_eq i) = (p.targetRoute i).indexedRoute :=
  indexedRoute_eq (p.wire_eq i) (v := (Strip.run p.targetRoute i).box) (List.mem_singleton.mpr rfl)

end CategoryTheory.FlaggedSlots.HorizontalTransport

lemma CategoryTheory.FlaggedSlots.targetRoute_exists {f : x ⟶ y} (hf : Active f) :
    ∃ d : ∀ i, CategoryTheory.FlaggedSlots.TargetRoute Y y.base
      (CategoryTheory.FlaggedSlots.index x i),
      ∀ ⦃i j⦄ (e : slotMap f i = some j), CategoryTheory.FlaggedSlots.indexedRoute e =
        (d i).indexedRoute := by
  choose next ok using hf
  exact ⟨fun i => ⟨_, (CategoryTheory.FlaggedSlots.routePiece (ok i)).placementPrism⟩,
    fun i j e => by cases Option.some.inj ((ok i).symm.trans e); rfl⟩

lemma CategoryTheory.FlaggedSlots.stacked {f : x ⟶ y}
    (hf : CategoryTheory.FlaggedSlots.VerticalMap f) (j : Slot y) :
    CategoryTheory.FlaggedSlots.Strip.Stacked (CategoryTheory.FlaggedSlots.output f j).tiles :=
  fun _ m => (CategoryTheory.FlaggedSlots.indexedRoute_eq (CategoryTheory.FlaggedSlots.wiring_of m)
      m).symm.trans (hf.endpt _)

theorem CategoryTheory.FlaggedSlots.cancel (p : CategoryTheory.FlaggedSlots.HorizontalTransport x)
    {f g : p.target ⟶ y} (hf : CategoryTheory.FlaggedSlots.VerticalMap f)
      (hg : CategoryTheory.FlaggedSlots.VerticalMap g)
    (e : p.arrow ≫ f = p.arrow ≫ g) : f = g := by
  obtain ⟨_, _⟩ := y
  cases hf.same
  obtain ⟨r, fv⟩ := f
  cases show r = 𝟙 _ from hf.base
  obtain ⟨s, gv⟩ := g
  cases show s = 𝟙 _ from hg.base
  suffices fv = gv by rw [this]
  apply ProjectionSubcategory.Mor.ext
  apply TermContext.hom_ext
  intro j
  apply CategoryTheory.FlaggedSlots.Strip.precompose_inj p.targetRoute p.slotFields
    (CategoryTheory.FlaggedSlots.stacked hf j) (CategoryTheory.FlaggedSlots.stacked hg j)
  exact Grothendieck.Hom.mk.inj e |>.2 |>.eq |> congrArg (fun w => w.hom.term j)

theorem CategoryTheory.FlaggedSlots.horizontalTransport_unique
    (p : CategoryTheory.FlaggedSlots.HorizontalTransport x)
    {g : p.target ⟶ y} (v : CategoryTheory.FlaggedSlots.VerticalMap g)
    {f : x ⟶ y} (t : p.arrow ≫ g = f) (hf : Active f)
    {d : ∀ i, CategoryTheory.FlaggedSlots.TargetRoute Y y.base
        (CategoryTheory.FlaggedSlots.index x i)}
    (h : ∀ ⦃i j⦄ (e : slotMap f i = some j), CategoryTheory.FlaggedSlots.indexedRoute e =
        (d i).indexedRoute) :
    p = ⟨y.base, f.base, d⟩ := by
  subst f
  obtain ⟨_, _⟩ := y
  cases v.same
  have hd : p.targetRoute = d := by
    funext i
    apply CategoryTheory.FlaggedSlots.TargetRoute.indexedRoute_inj
    obtain ⟨j, e⟩ := hf i
    have m : slotMap g i = some j := by
      rw [slotMap_comp, p.wire_eq] at e
      exact e
    rw [← h e, v.right (p.wire_eq i) m, p.indexedRoute_targetRoute, v.base]
    rfl
  rw [← hd, OAI.CategoryTheory.DG.Grothendieck.comp_base, v.base]
  rfl

theorem CategoryTheory.FlaggedSlots.horizontalTransport_factor {f : x ⟶ y} (hf : Active f) :
    ∃ (p : CategoryTheory.FlaggedSlots.HorizontalTransport x) (g : p.target ⟶ y),
      p.arrow ≫ g = f ∧ CategoryTheory.FlaggedSlots.VerticalMap g ∧ Active g := by
  obtain ⟨d, h⟩ := CategoryTheory.FlaggedSlots.targetRoute_exists hf
  let p : CategoryTheory.FlaggedSlots.HorizontalTransport x := ⟨y.base, f.base, d⟩
  choose u s e using fun j => CategoryTheory.FlaggedSlots.Strip.strip d p.slotFields (CategoryTheory.FlaggedSlots.output f j)
    (fun _ m => (CategoryTheory.FlaggedSlots.indexedRoute_eq (CategoryTheory.FlaggedSlots.wiring_of m) m).symm.trans (h _))

  have o (j : Slot y) : (u j).order = (CategoryTheory.FlaggedSlots.output f j).order := by
    rw [← e j, CategoryTheory.FlaggedSlots.Strip.precompose_order]
  have used (j : Slot y) : (u j).used = (CategoryTheory.FlaggedSlots.output f j).used :=
    congrArg (fun l : List (Slot x) => {i | i ∈ l}) (o j)
  have sep : DisjointSupports (fun j => (u j).used) := by
    simp only [used]
    exact f.fiber.hom.apart
  have ord : InputOrder.Ordered f.fiber.hom := f.fiber.permit
  let g : p.target ⟶ y := ⟨𝟙 _, ⟨⟨u, sep⟩, {
    localOrder j := by
      change (u j).order.Pairwise _
      rw [o]
      exact ord.localOrder _
    across {j k} h := by
      change ∀ i ∈ (u j).used, ∀ i' ∈ (u k).used, _
      rw [used, used]
      exact ord.across h
  }⟩⟩
  refine ⟨p, g, ?_, ⟨rfl, rfl, ?_⟩, ?_⟩
  · exact congrArg (Grothendieck.Hom.mk f.base)
      (ProjectionSubcategory.Mor.ext (TermContext.hom_ext e))
  · intro i j w
    exact s j _ (CategoryTheory.FlaggedSlots.routePiece_mem w)
  · intro i
    obtain ⟨j, w⟩ := hf i
    refine ⟨j, (CategoryTheory.FlaggedSlots.wiring ..).mpr ?_⟩
    change i ∈ (u j).used
    rw [used]
    exact (CategoryTheory.FlaggedSlots.wiring ..).mp w

inductive CategoryTheory.FlaggedSlots.IsTransport
    (x : Geometry.Skein.DiskDescent.SurfaceContexts h Y) :
    {y : Geometry.Skein.DiskDescent.SurfaceContexts h Y} → (x ⟶ y) → Prop
| horizontalTransport (p : CategoryTheory.FlaggedSlots.HorizontalTransport x) : CategoryTheory.FlaggedSlots.IsTransport x p.arrow

def CategoryTheory.FlaggedSlots.uniqueFactorization (h : PhaseMode)
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) :
    CategoryTheory.FlaggedSlots.UniqueFactorization (CategoryTheory.FlaggedSlots.flagSystem h
        Y) where
  hor x _ := CategoryTheory.FlaggedSlots.IsTransport x
  unique {x y} f := by
    constructor
    rintro ⟨y₁, k₁, g₁, t₁, h₁, v₁, l₁, a₁, b₁⟩ ⟨y₂, k₂, g₂, t₂, h₂, v₂, l₂, a₂, b₂⟩
    have hf : Active f := t₁ ▸ a₁.comp b₁
    cases h₁ with | horizontalTransport p =>
    cases h₂ with | horizontalTransport q =>
    obtain ⟨d, m⟩ := CategoryTheory.FlaggedSlots.targetRoute_exists hf
    cases (CategoryTheory.FlaggedSlots.horizontalTransport_unique p v₁ t₁ hf m).trans (CategoryTheory.FlaggedSlots.horizontalTransport_unique q v₂ t₂ hf m).symm
    cases CategoryTheory.FlaggedSlots.cancel p v₁ v₂ (t₁.trans t₂.symm)
    rfl
  factors_active hf := by
    obtain ⟨p, g, t, v, a⟩ := CategoryTheory.FlaggedSlots.horizontalTransport_factor hf
    exact ⟨⟨_, p.arrow, g, t, .horizontalTransport _, v, p.inert, p.active, a⟩⟩

def Geometry.Skein.DiskDescent.commonRouteCover (h : PhaseMode) {I : Type}
    (Y : I → Geometry.Manifold.Collars.OrientedManifold 2) :
    Geometry.Skein.DiskDescent.CommonRouteCover h Y where
  J := (CategoryTheory.FlaggedSlots.flagSystem h Y).FlaggedObj
  U := (CategoryTheory.FlaggedSlots.flagSystem h Y).forget
  connectedCover := (CategoryTheory.FlaggedSlots.uniqueFactorization h Y).finality
  hasCommonRoutes f := CategoryTheory.FlaggedSlots.unmarked f.preservesFlag

end

end OAI
