import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.Geometry.Skein.CohomologyEnhancement
import OAI.Geometry.Skein.OrderedCylinders
import OAI.Geometry.Skein.SpatialAlgebra.TangleAction

/-!
Grid placements and vertical stacks test full faithfulness and rigidity of the action on a disk.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
open scoped OAI.CategoryTheory.DG.Multimap

open OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.CylinderReparam
open scoped MonoidalCategory

theorem CategoryTheory.DG.MarkedDG.coherentEnd_invariant : DKInvariant CoherentEnd :=
  ⟨DKEquivalence.coherentEnd_pre, fun h => h.qff.coherentEnd_post⟩

namespace Geometry.Skein.SpatialAlgebra.IsLocal
variable {F : GlobalDiagram .bare} (s : IsLocal F)

abbrev DiskEdge := Cylinder.Boundary .bare Manifold.Collars.planeDisk

abbrev DiskPlacement (n : ℕ) :=
  Cylinder.DisjointPlacements (fun _ : Fin n => Manifold.Collars.planeDisk)
    Manifold.Collars.planeDisk

structure FaithfulGrid {n : ℕ} (f : DiskPlacement n) : Prop where
  fullyFaithful_row (a : Fin n → DiskEdge) : QuasiFullyFaithful (s.insertionMultimap (f.op a)).hom
  grid {I : Type} [Finite I]
    (a : I → Fin n → DiskEdge) (b : Fin n → DiskEdge) (c : DiskEdge)
    (g : I → Interval)
    (m : Insertion (fun ij : Fin n × I => (a ij.2 ij.1).signature) c.signature)
    (l : List I)
    (full : ∀ i, i ∈ l)
    (order : l.Pairwise fun i j => (g i).hi ≤ (g j).lo)
    (columns : ∀ k, OrderedStack (fun i => a i k) (b k) l g)
    (endpoints : f.boundary b = c)
    (play : Realizes (a := fun ij : Fin n × I => a ij.2 ij.1) (b := c)
      (fun ij : Fin n × I => ⟨f.e ij.1, g ij.2⟩) 0 m) :
        CoherentEnd (s.insertionMultimap m).hom

def ExistsFaithfulGrid : Prop := ∀ n, ∃ f : DiskPlacement n, s.FaithfulGrid f

abbrev half (a b : DiskEdge) (e : a.tgt = b.src) :
    (actual F a.signature).indexed ⊗ (actual F b.signature).indexed ⟶
      (actual F (a.seq b e).signature).indexed :=
  s.pair (OrderedStack.join e .half).op

def BareStackRigid : Prop :=
  ∀ (z : ∀ a : DiskEdge, (actual F a.signature).indexed ⟶ (actual F a.signature).indexed),
    (∀ a, (z a).cohomology = 𝟙 _) →
    (∀ a b e, (z a ⊗ₘ z b) ≫ s.half a b e = s.half a b e ≫ z (a.seq b e)) →
    ∀ a, z a = 𝟙 _

end Geometry.Skein.SpatialAlgebra.IsLocal

/-! ## Horizontal projections -/

namespace Geometry.Skein.SpatialAlgebra.IsotopyComparison
open Set Function

variable {h : PhaseMode} {I : Type} {X : I → Manifold.Collars.OrientedManifold 2}
  {Y Z : Manifold.Collars.OrientedManifold 2}

def follow (f : DisjointPlacements X Y) (e : Manifold.Collars.OrientedEmbedding Y Z) :
    DisjointPlacements X Z where
  e i := (f.e i).comp e
  disjointImages {i j} h := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, p⟩
    exact disjoint_left.mp (f.disjointImages h) ⟨x, rfl⟩ ⟨y, e.inj p⟩)

theorem split : InputPartition (fun (_ : Unit) (i : I) => i) :=
  ⟨by rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ rfl; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩

variable [Finite I]

theorem followed (f : DisjointPlacements X Y) (e : Manifold.Collars.OrientedEmbedding Y Z)
    (g : DisjointPlacements X Z)
    (w : ∀ i, g.e i = (f.e i).comp e) (a : ∀ i, Cylinder.Boundary h (X i)) :
    g.boundary a = (DisjointPlacements.single e).boundary (fun _ => f.boundary a) :=
  g.boundary_subst (.single e) (fun _ => f) split (fun _ => w) a

theorem dot_inj (f : DisjointPlacements X Y) : Injective (f.markedPoint (h := h)) := by
  intro a b e
  funext i
  apply PhasedTangle.Boundary.ext
  · rw [← f.markedPoint_read a i, ← f.markedPoint_read b i, e]
  · funext x
    have q := congrArg (fun d => d.phases ((f.e i).f x)) e
    simpa only [(f.markedPoint_eqs _).2, DisjointPlacements.spread_read] using q

theorem walk_lift {E V U : Type*} {s t : E → V}
    (v : V → U) (inj : Injective v) {a b : V} {l : List E}
    (w : ComposableAlong (v ∘ s) (v ∘ t) (v a) l (v b)) :
    ComposableAlong s t a l b := by
  induction l generalizing a with
  | nil => exact inj w
  | cons _ _ ih => exact ⟨inj w.1, ih w.2⟩

theorem pile_column (f : DisjointPlacements X Y) {R : Type} (a : R → ∀ i, Cylinder.Boundary h (X i))
    (b : ∀ i, Cylinder.Boundary h (X i)) {g : R → Interval} {l}
    (m : OrderedStack (f.boundary ∘ a) (f.boundary b) l g) (i) :
    OrderedStack (fun r => a r i) (b i) l g := by
  have w : ComposableAlong (fun r i => (a r i).src) (fun r i => (a r i).tgt)
      (fun i => (b i).src) l (fun i => (b i).tgt) :=
    walk_lift f.markedPoint (dot_inj f) m.matchesEnds
  refine ⟨m.full, m.order, ?_⟩
  rw [← List.map_id l]
  exact ComposableAlong.map w (v := fun d => d i) (e := id) (fun _ _ => rfl) (fun _ _ => rfl)

end Geometry.Skein.SpatialAlgebra.IsotopyComparison

abbrev Geometry.Skein.SpatialAlgebra.hasField {h : PhaseMode}
    {Y : Geometry.Manifold.Collars.OrientedManifold 2} (a : Geometry.Skein.Cylinder.Boundary h Y) :=
  Nonempty (DecoratedTangle a.signature)

structure Geometry.Skein.SpatialAlgebra.DiskDecomposition
    (Y : Geometry.Manifold.Collars.OrientedManifold 2) where
  n : ℕ
  mux : DisjointPlacements (fun _ : Fin n => Geometry.Manifold.Collars.planeDisk) Y
  total : Geometry.Skein.DiskDensity.Total mux
  split {h : PhaseMode} (b : Geometry.Skein.Cylinder.Boundary h Y) :
    ∃ a : Fin n → Geometry.Skein.Cylinder.Boundary h Geometry.Manifold.Collars.planeDisk, mux.boundary a = b ∧ (Geometry.Skein.SpatialAlgebra.hasField b → ∀ i, Geometry.Skein.SpatialAlgebra.hasField (a i))

namespace Geometry.Skein.SpatialAlgebra.DiskDecomposition
open IsLocal IsotopyComparison

variable {h : PhaseMode} {F : GlobalDiagram h} {Y : Manifold.Collars.OrientedManifold 2}
variable (r : DiskDecomposition Y) {s : IsLocal F}

def place (f : DiskPlacement r.n) : Manifold.Collars.OrientedEmbedding Y Manifold.Collars.planeDisk := r.total.desc f

theorem placed (f : DiskPlacement r.n) (i) :
    f.e i = (r.mux.e i).comp (r.place f) := by
  have ext (a b : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk) (e : a.f = b.f) : a = b := by cases a; cases b; cases e; rfl
  exact ext _ _ (funext fun x => (r.total.desc_on f i x).symm)

theorem thick (s : IsLocal F) (c : CoverGeneratedLocal F)
    (a : Fin r.n → Cylinder.Boundary h Manifold.Collars.planeDisk) (h : ∀ i, hasField (a i)) :
    DKEquivalence (s.insertionMultimap (r.mux.op a)).hom :=
  c.horizontal _ _ s h (by simp [r.total.field])

include r in

theorem into_plate (c : CoverGeneratedLocal F) (b : s.FullyFaithfulPlacements)
    (e : Manifold.Collars.OrientedEmbedding Y Manifold.Collars.planeDisk)
      (a : Cylinder.Boundary h Y) :
    QuasiFullyFaithful (strict (push F ((DisjointPlacements.single e).op (fun _ => a)))) := by
  by_cases h : hasField a
  · obtain ⟨t, rfl, live_t⟩ := r.split a
    rw [← (r.thick s c t (live_t h)).qff_pre]
    have p := s.action_postcomp r.mux t e (follow r.mux e)
      (fun _ => rfl) _ _ rfl rfl (followed _ _ _ (fun _ => rfl) t)
    have d := b.fullyFaithful_placement _ t _ (followed _ e (follow r.mux e) (fun _ => rfl) t)
    rw [p, Multimap.post_hom] at d
    exact d
  exact fun x => (h ⟨x⟩).elim

include r in
theorem into_disk {Z : Manifold.Collars.OrientedManifold 2} (c : CoverGeneratedLocal F)
    (b : s.FullyFaithfulPlacements)
    (t : DiskDecomposition Z) (j : Manifold.Collars.OrientedEmbedding Z Manifold.Collars.planeDisk)
    (e : Manifold.Collars.OrientedEmbedding Y Z) (a : Cylinder.Boundary h Y) :
    QuasiFullyFaithful (strict (push F ((DisjointPlacements.single e).op (fun _ => a)))) := by
  let k := DisjointPlacements.single (e.comp j)
  have w := followed (.single e) j k (fun _ => rfl) (fun _ => a)
  have p := s.action_postcomp (.single e) (fun _ => a) j k (fun _ => rfl)
    _ _ rfl rfl w
  rw [← (t.into_plate c b j ((DisjointPlacements.single e).boundary (fun _ => a))).qff_post]
  have d : QuasiFullyFaithful (strict (push F (k.pushforward (fun _ => a) _ w))) := by
    clear p
    generalize (DisjointPlacements.single j).boundary _ = z at w
    subst z
    exact r.into_plate c b (e.comp j) a
  rw [← s.insertionMultimap_push, p, Multimap.post_unary, s.insertionMultimap_push] at d
  exact d

variable {I : Type} [Finite I]
variable {G : GlobalDiagram .bare} {t : IsLocal G}

private theorem layered (c : CoverGeneratedLocal G) (b : t.FullyFaithfulPlacements)
    {f} (n : t.FaithfulGrid (n := r.n) f)
    (a : I → Fin r.n → DiskEdge) (z : Fin r.n → DiskEdge)
    {l g} (m : OrderedStack (fun i => r.mux.boundary (a i)) (r.mux.boundary z) l g)
    (h : ∀ i k, hasField (a i k)) :
    CoherentEnd (t.insertionMultimap m.op).hom := by
  let e := r.place f
  let d := fun ij : Fin r.n × I => a ij.2 ij.1
  have hr : InputPartition (fun (i : I) (k : Fin r.n) => (k, i)) :=
    ⟨by rintro ⟨_,_⟩ ⟨_,_⟩; simp +contextual,
      fun (k, i) => ⟨⟨i, k⟩, rfl⟩⟩
  let mid := m.op.subst (fun ij => (d ij).signature) hr (fun i => r.mux.op (a i))
  let p := fun ij : Fin r.n × I => (⟨r.mux.e ij.1, g ij.2⟩ : Rect Manifold.Collars.planeDisk Y)
  have mp : Realizes (a := d) (b := r.mux.boundary z) p 0 mid := by
    refine m.realizes.subst (fun i => r.mux.realizes (a i)) hr ?_ (by simp)
    intro i k
    simp only [DisjointPlacements.rect, Rect.seq, Function.comp_apply, ramp, mul_one, p]
    rfl
  let vu := fun _ : Unit => r.mux.boundary z
  let ez := (DisjointPlacements.single e).boundary vu
  let top :=
    ((DisjointPlacements.single e).op vu).subst (fun ij => (d ij).signature) IsotopyComparison.split
      (fun _ => mid)
  have sat : CoherentEnd (t.insertionMultimap top).hom := by
    refine n.grid a z ez g top l m.full m.order (pile_column _ a z m)
      (followed _ _ _ (r.placed f) _) ?_
    refine ((DisjointPlacements.single e).realizes vu).subst (fun _ => mp) IsotopyComparison.split
      ?_ (by simp)
    intro _ ij
    simp only [p, Rect.seq, DisjointPlacements.rect, one_mul, r.placed f]; rfl
  rw [t.insertionMultimap_post mid, Multimap.post_hom, (r.into_plate c b e _).coherentEnd_post,
    t.insertionMultimap_subst, coherentEnd_invariant.subst _ _ (fun i => r.thick t c _ (h i))] at sat
  exact sat

include r in

/-- Vertical stacks on a round surface pass `CoherentEnd` when vertically occupied. -/
theorem stack (c : CoverGeneratedLocal G) (b : t.FullyFaithfulPlacements) (n : t.ExistsFaithfulGrid)
    {x : I → Cylinder.Boundary .bare Y} {y : Cylinder.Boundary .bare Y}
    {l g} (m : OrderedStack x y l g) (h : ∀ i, hasField (x i)) :
    CoherentEnd (t.insertionMultimap m.op).hom := by
  choose a eq occ using fun i => r.split (x i)
  obtain rfl := funext eq
  obtain ⟨z, rfl, _⟩ := r.split y
  obtain ⟨f, axis⟩ := n r.n
  exact r.layered c b axis a z m (fun i => occ i (h i))

end Geometry.Skein.SpatialAlgebra.DiskDecomposition

variable {h : PhaseMode} {F : Geometry.Skein.SpatialAlgebra.GlobalDiagram h}
  {G : Geometry.Skein.SpatialAlgebra.GlobalDiagram .bare}
variable {I : Type} [Finite I]
variable {X : I → Geometry.Manifold.Collars.OrientedManifold 2}
  {Y : Geometry.Manifold.Collars.OrientedManifold 2}
variable {a : ∀ i, Geometry.Skein.Cylinder.Boundary h (X i)}
  {b : Geometry.Skein.Cylinder.Boundary h Y}

def Geometry.Skein.SpatialAlgebra.tensorComponent {Z : I → MarkedDG}
    (x : (Multimap.tensorObj Z).Obj) (i : I) :
    (Z i).Obj :=
  let t := IndexedTensor.choose Z
  let p : DisjointUnion Set.univ {i} {i}ᶜ := ⟨disjoint_compl_right, by simp⟩
  (t.singletonIso i).hom.obj (((t.diagram.decompose p).obj x).1)

omit [Finite I] in
theorem Geometry.Skein.SpatialAlgebra.hasField_act
    (m : Insertion (fun i => (a i).signature) b.signature)
    (d : ∀ i, Geometry.Skein.SpatialAlgebra.hasField (a i)) : Geometry.Skein.SpatialAlgebra.hasField
      b :=
  ⟨m.insert fun i => (d i).some⟩

theorem Geometry.Skein.SpatialAlgebra.hasField_forget
    (d : Geometry.Skein.SpatialAlgebra.hasField b) :
    Geometry.Skein.SpatialAlgebra.hasField b.forget :=
  ⟨d.some.forget⟩

namespace Geometry.Skein.SpatialAlgebra.ForgetPhase

def EquivalenceOnEdges (e : ForgetPhase F G) (Y : Manifold.Collars.OrientedManifold 2) : Prop :=
  ∀ a : Cylinder.Boundary h Y, hasField a → DKEquivalence (strict (e.forgetPhase a.signature))

theorem equivalenceOnEdges_diskDecomposition (e : ForgetPhase F G) (s : IsLocal F) (t : IsLocal G)
    (c : CoverGeneratedLocal F) (d : CoverGeneratedLocal G)
    (u : e.EquivalenceOnEdges Manifold.Collars.planeDisk) (r : DiskDecomposition Y) :
      e.EquivalenceOnEdges Y := by
  intro z hz
  obtain ⟨a, rfl, ha⟩ := r.split z
  rw [← (r.thick s c a (ha hz)).dk_pre]
  rw [← Multimap.post_hom, e.insertionMultimap_sq s t (r.mux.op a),
    dk_invariant.pre_hom _ (fun i => u _ (ha hz i)), r.mux.op_forget]
  exact r.thick t d _ fun i => hasField_forget (ha hz i)

variable (e : ForgetPhase F G) (s : IsLocal F) (t : IsLocal G)

theorem forgetPhase_test {D : ∀ {X Y : MarkedDG}, (X ⟶ Y) → Prop} (k : DKInvariant D)
    (x : ∀ i, e.EquivalenceOnEdges (X i)) (y : e.EquivalenceOnEdges Y)
    (m : Insertion (fun i => (a i).signature) b.signature)
    (d : ∀ i, hasField (a i)) :
    D (s.insertionMultimap m).hom ↔ D (t.insertionMultimap m.forget).hom :=
  k.square (e.insertionMultimap_sq s t m) (fun i => x i _ (d i)) (y _ (hasField_act m d))

theorem fullyFaithfulPlacements (u : e.EquivalenceOnEdges Manifold.Collars.planeDisk)
    (p : t.FullyFaithfulPlacements) :
    s.FullyFaithfulPlacements := by
  intro I _ f a
  by_cases d : ∀ i, hasField (a i)
  · rw [e.forgetPhase_test s t qff_invariant (fun _ => u) u (f.op a) d, f.op_forget]
    exact p _ _
  intro x
  exact (d fun i => ⟨tensorComponent x i⟩).elim

end Geometry.Skein.SpatialAlgebra.ForgetPhase
end

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  EnhancedSewing PhasedTangle Cylinder CylinderReparam
open IsotopyComparison

namespace IsLocal

variable {I : Type} [Finite I]
variable {X : I → Manifold.Collars.OrientedManifold 2} {Y Z : Manifold.Collars.OrientedManifold 2}
variable {G : GlobalDiagram .bare} {t : IsLocal G} {l : List I}

abbrev moved {h : PhaseMode} (e : Manifold.Collars.OrientedEmbedding Z Y)
    (d : Cylinder.Boundary h Z) :
    Cylinder.Boundary h Y :=
  (DisjointPlacements.single e).boundary (fun _ => d)

private theorem start {E V : Type} {s t : E → V}
    {a b : V} {l} (w : ComposableAlong s t a l b) (ne : l ≠ []) :
    ∃ i : E, s i = a := by
  cases l
  · contradiction
  exact ⟨_, w.1.symm⟩

private theorem stacked (c : CoverGeneratedLocal G) (f : t.FullyFaithfulPlacements)
    (n : t.ExistsFaithfulGrid)
    (u : DiskDecomposition Z) (v : DiskDecomposition Y) (e : Manifold.Collars.OrientedEmbedding Z Y)
    {a : I → Cylinder.Boundary .bare Z} {b : Cylinder.Boundary .bare Y}
    {g : I → Interval} (p : OrderedStack (moved e ∘ a) b l g)
    {m : Insertion (fun i => (a i).signature) b.signature}
    (play : Realizes (a := a) (b := b) (fun i => ⟨e, g i⟩) 0 m)
    (h : ∀ i, hasField (a i)) (ne : l ≠ []) :
    CoherentEnd (t.insertionMultimap m).hom := by
  have lift : ∃ z, moved e z = b := by
    obtain ⟨i, ei⟩ := start p.matchesEnds ne
    obtain ⟨j, ej⟩ := start p.matchesEnds.reverse (by simpa)
    exact ⟨Boundary.bare (a i).s (a j).t,
      Boundary.bare_ext (congrArg Boundary.points ei) (congrArg Boundary.points ej)⟩
  obtain ⟨z, rfl⟩ := lift
  have q : OrderedStack a z l g :=
    pile_column (.single e) (fun i _ => a i) (fun _ => z) p ()
  have op : m = ((DisjointPlacements.single e).op (fun _ => z)).subst _ split (fun _ => q.op) := by
    apply play.unique
    refine ((DisjointPlacements.single e).realizes _).subst (fun _ => q.realizes) split ?_ (by simp)
    intro _ i
    simp only [Rect.seq, Function.comp_apply, ramp, DisjointPlacements.rect, one_mul]
    rfl
  obtain ⟨k, _⟩ := n v.n
  rw [op, t.insertionMultimap_post, Multimap.post_hom,
    (u.into_disk c f v (v.place k) e z).coherentEnd_post]
  exact u.stack c f n q h

variable {r : ∀ i, Rect (X i) Y}

def DisjointPlacements (r : ∀ i, Rect (X i) Y) : Prop :=
  ∀ i j, X i = X j ∧ HEq (r i).map (r j).map

variable {a : ∀ i, Cylinder.Boundary .bare (X i)} {b : Cylinder.Boundary .bare Y}
variable {m : Insertion (fun i => (a i).signature) b.signature}

omit [Finite I] in
def orderedPlacements (r : ∀ i, Rect (X i) Y)
    (a : ∀ i, Cylinder.Boundary .bare (X i)) (b : Cylinder.Boundary .bare Y)
    (l : List I) : Prop :=
  OrderedStack (fun i => moved (r i).map (a i)) b l (fun i => (r i).interval)

theorem disjointPlacements (c : CoverGeneratedLocal G) (f : t.FullyFaithfulPlacements)
    (n : t.ExistsFaithfulGrid)
    (u : ∀ i, DiskDecomposition (X i)) (v : DiskDecomposition Y)
    (play : Realizes (a := a) (b := b) r 0 m)
    (p : orderedPlacements r a b l) (e : IsLocal.DisjointPlacements r)
    (h : ∀ i, hasField (a i)) :
    CoherentEnd (t.insertionMultimap m).hom := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · obtain rfl : X = fun _ => Y := funext (fun j => isEmptyElim j)
    let g i := (r i).interval
    have q : OrderedStack a b l g := by
      unfold orderedPlacements at p
      rwa [show (fun i => moved (r i).map (a i)) = a from funext (fun j => isEmptyElim j)] at p
    have op : m = q.op :=
      play.unique ((show r = ramp Y ∘ g from funext (fun j => isEmptyElim j)).symm ▸ q.realizes)
    rw [op]
    exact v.stack c f n q h
  obtain ⟨Z, rfl⟩ : ∃ Z, X = fun _ => Z :=
    ⟨X i, funext (fun j => (e j i).1)⟩
  obtain ⟨k, g, rfl⟩ : ∃ k g, r = fun j => ⟨k, g j⟩ :=
    ⟨(r i).map, fun j => (r j).interval, funext fun j => congrArg
      (fun w => (⟨w, (r j).interval⟩ : Rect Z Y)) (eq_of_heq (e j i).2)⟩
  exact stacked c f n (u i) v k p play h (List.ne_nil_of_mem (p.full i))

def CoherentDisjointPlacements {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F) : Prop :=
  ∀ {I : Type} [Finite I] {X : I → Manifold.Collars.OrientedManifold 2}
    {Y : Manifold.Collars.OrientedManifold 2},
    (∀ i, DiskDecomposition (X i)) → DiskDecomposition Y →
      ∀ {a : ∀ i, Cylinder.Boundary h (X i)} {b : Cylinder.Boundary h Y} {r : ∀ i, Rect (X i) Y}
        {m : Insertion (fun i => (a i).signature) b.signature} {l K},
        (h = .bare → K = 0) → Realizes (a := a) (b := b) r K m →
          orderedPlacements r (fun i => (a i).forget) b.forget l →
          IsLocal.DisjointPlacements r → (∀ i, hasField (a i)) → CoherentEnd (s.insertionMultimap m).hom

end IsLocal

theorem IsLocal.insertionMultimap_heq {I : Type} [Finite I]
    {X : I → Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.CollaredPiece 2}
      {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
    {a a' : ∀ i, Background h (X i)} {b b' : Background h Y} {m : Insertion a b}
      {m' : Insertion a' b'}
    (D : ∀ {X Y : MarkedDG}, (X ⟶ Y) → Prop)
    (ha : a = a') (hb : b = b') (hm : HEq m m') :
    D (s.insertionMultimap m).hom ↔ D (s.insertionMultimap m').hom := by
  subst a'; subst b'
  cases hm; rfl

theorem ForgetPhase.coherentDisjointPlacements {h : PhaseMode} {F : GlobalDiagram h}
    {G : GlobalDiagram .bare} {t : IsLocal G}
    (e : ForgetPhase F G) (s : IsLocal F)
    (c : CoverGeneratedLocal F) (d : CoverGeneratedLocal G)
    (k : e.EquivalenceOnEdges Manifold.Collars.planeDisk) (f : t.FullyFaithfulPlacements)
      (n : t.ExistsFaithfulGrid) :
    s.CoherentDisjointPlacements := by
  intro I _ X Y u v a b r m l K _ play p eq d'
  rw [e.forgetPhase_test s t coherentEnd_invariant (fun i => e.equivalenceOnEdges_diskDecomposition
        s t c d k (u i))
    (e.equivalenceOnEdges_diskDecomposition s t c d k v) m d']
  refine (t.insertionMultimap_heq CoherentEnd (a' := fun i => (a i).forget.signature)
    (b' := b.forget.signature) (m' := m.forget) rfl rfl HEq.rfl).mpr ?_
  exact IsLocal.disjointPlacements d f n u v play.forget p eq (fun i => hasField_forget (d' i))

end Geometry.Skein.SpatialAlgebra

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  EnhancedSewing PhasedTangle
open scoped OAI.CategoryTheory.DG.Multimap

/-! ## The finite grid test -/

open Cylinder CylinderReparam

namespace IsLocal
variable {F : GlobalDiagram .bare} (s : IsLocal F)
variable {n : ℕ}

structure DetectsGridAction (f : DiskPlacement n) : Prop where
  chart (m : ℕ) (x : Fin n → Fin (m+1) → TangleCategory.Configuration Manifold.Collars.planeDisk)
    (d : ∀ i (j : Fin m), hasField (Boundary.bare (x i j.castSucc) (x i j.succ)))
    (g : Fin m → Interval) (h : ∀ i j, i < j → (g i).hi ≤ (g j).lo) :
      ∀ {I : Type} [Finite I] (e : Fin n × Fin m ≃ I)
      (a : I → DiskEdge) (b : DiskEdge) (r : I → Rect Manifold.Collars.planeDisk Manifold.Collars.planeDisk)
      (w : Insertion (fun i => (a i).signature) b.signature),
      Realizes (a := a) (b := b) r 0 w →
      (∀ i j, a (e (i, j)) = Boundary.bare (x i j.castSucc) (x i j.succ)) →
      b = f.boundary (fun i => Boundary.bare (x i 0) (x i (Fin.last m))) →
      (∀ i j, r (e (i, j)) = ⟨f.e i, g j⟩) →
      CoherentEnd (s.insertionMultimap w).hom ∧ (m = 1 → QuasiFullyFaithful (s.insertionMultimap w).hom)

private theorem columns {E V : Type} {s t : E → V} {l} {a b}
    (w : ComposableAlong s t a l b) :
    ∃ x : Fin (l.length + 1) → V, x 0 = a ∧ x (Fin.last _) = b ∧
      ∀ i : Fin l.length, x i.castSucc = s (l.get i) ∧ x i.succ = t (l.get i) := by
  induction l generalizing a with
  | nil => exact ⟨fun _ => a, rfl, w, fun i => Fin.elim0 i⟩
  | cons j l ih =>
    obtain ⟨x, e, d, h⟩ := ih w.2
    refine ⟨Fin.cons a x, rfl, ?_, ?_⟩
    · exact d
    · intro i
      refine Fin.cases ⟨w.1, e⟩ (fun i => ?_) i
      simpa [← Fin.succ_castSucc] using h i

variable {s}

theorem DetectsGridAction.faithfulGrid (null : ∀ {X Y : MarkedDG} (_ : IsEmpty X.Obj) (a : X ⟶ Y),
      CoherentEnd a)
    {f : DiskPlacement n} (v : s.DetectsGridAction f) : s.FaithfulGrid f where
  fullyFaithful_row a := by
    by_cases d : ∀ i, hasField (a i)
    swap
    · intro x
      exact (d fun i => ⟨tensorComponent x i⟩).elim
    let x (i : Fin n) : Fin 2 → TangleCategory.Configuration Manifold.Collars.planeDisk :=
      Fin.cons (a i).s (fun _ => (a i).t)
    have ei (i) : a i = Boundary.bare (x i 0) (x i 1) := Boundary.bare_ext rfl rfl
    have l (i) (j : Fin 1) : hasField (Boundary.bare (x i j.castSucc) (x i j.succ)) := by
      fin_cases j
      exact (ei i) ▸ d i
    refine (v.chart 1 x l (fun _ => 1)
      (fun _ _ h => (h.ne (Subsingleton.elim ..)).elim)
      (Equiv.prodUnique _ _) a _ _ _ (f.realizes a) ?_
      (congrArg f.boundary (funext ei)) (fun _ _ => rfl)).2 rfl
    intro i j
    fin_cases j
    exact ei _
  grid a b c g m l h o col en play := by
    rename_i I _
    have nd : l.Nodup := o.imp fun {i j} h => by rintro rfl; exact (g i).lo_lt_hi.not_ge h
    let e : Fin l.length ≃ I := Equiv.ofBijective l.get
      ⟨List.nodup_iff_injective_get.mp nd, fun i => List.mem_iff_get.mp (h i)⟩
    choose x xs xt xleg using fun k => columns (col k).matchesEnds
    let y k j := (x k j).points

    have ee (k j) : a (e j) k = Boundary.bare (y k j.castSucc) (y k j.succ) :=
      Boundary.bare_ext (without_expected_type congrArg Boundary.points (xleg k j).1.symm) (without_expected_type congrArg Boundary.points (xleg k j).2.symm)
    have eb (k) : b k = Boundary.bare (y k 0) (y k (Fin.last _)) :=
      Boundary.bare_ext (without_expected_type congrArg Boundary.points (xs k).symm) (without_expected_type congrArg Boundary.points (xt k).symm)
    by_cases d : ∀ i k, hasField (a i k)
    swap
    · exact null ⟨fun z => d fun i k => ⟨tensorComponent z (k, i)⟩⟩ _
    exact (v.chart _ y (fun k j => ee k j ▸ d _ _) (g ∘ e)
      (List.pairwise_iff_get.mp o) ((Equiv.refl _).prodCongr e) _ _ _ _ play
      ee (en.symm.trans (congrArg f.boundary (funext eb))) (fun _ _ => rfl)).1

end IsLocal

namespace IsLocal

theorem actOnObjects_change {h : PhaseMode} {F : GlobalDiagram h} (s : IsLocal F)
    {T : ∀ {X Y : MarkedDG}, (X ⟶ Y) → Prop} (k : DKInvariant T)
    {I J : Type} [Finite I] [Finite J] {Y Z : Manifold.Collars.OrientedManifold 2}
    {a : I → Cylinder.Boundary h Y} {a' : J → Cylinder.Boundary h Y} {b b' : Cylinder.Boundary h Z}
    {r : I → Rect Y Z} {r' : J → Rect Y Z}
    {D} {w : Insertion (fun i => (a i).signature) b.signature}
    {w' : Insertion (fun j => (a' j).signature) b'.signature}
    (p : Realizes (a := a) (b := b) r D w)
    (p' : Realizes (a := a') (b := b') r' D w')
    (e : J ≃ I)
    (edge : ∀ j, a (e j) = a' j) (dst : b = b')
    (rect : ∀ j, r (e j) = r' j) :
    T (s.insertionMultimap w).hom ↔ T (s.insertionMultimap w').hom := by
  obtain rfl := funext edge
  subst b'
  have hr : InputPartition (fun j (_ : Unit) => e j) :=
    ⟨by
      rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ eq
      cases e.injective eq
      rfl, fun i => ⟨⟨e.symm i, ()⟩, e.apply_symm_apply _⟩⟩
  have op : w = w'.subst _ hr (fun _ => Insertion.unit _ ()) := by
    apply p.unique
    refine p'.subst (t := fun _ _ => .refl _) (M := fun _ => 0)
      (k := fun j (_ : Unit) => e j)
      (fun j => Realizes.unit (r := fun _ => .refl _) (fun _ => a (e j)) () rfl) hr ?_ (by simp)
    intro j _
    simp only [Rect.seq, Rect.refl, rect, mul_one]; rfl
  rw [op, s.insertionMultimap_subst]
  apply k.subst
  intro j
  rw [s.insertionMultimap_unit, ← Multimap.single_var]
  exact dk_of_iso _

end IsLocal
end Geometry.Skein.SpatialAlgebra

namespace CategoryTheory.DG.MarkedDG
open _root_.CategoryTheory Category MonoidalCategory

structure IdentityLift (X : MarkedDG) where
  endo : X ⟶ X
  cohomology_id : endo.cohomology = 𝟙 _

namespace IdentityLift
variable {X Y Z W : MarkedDG}

def one (X : MarkedDG) : IdentityLift X := ⟨𝟙 _, id_cohomology _⟩

lemma obj (a : IdentityLift X) : a.endo.obj = id :=
  congrArg CohomologyCat.Hom.obj a.cohomology_id

instance (a : IdentityLift X) : IsIso a.endo :=
  have f : CohomologyCat.QuasiFullyFaithful a.endo.cohomology :=
    a.cohomology_id.symm ▸ CohomologyCat.qff_id _
  ((cohomology_qff_iff _).mp f).isIso (a.obj.symm ▸ Function.bijective_id)

lemma ext {a b : IdentityLift X} (e : a.endo = b.endo) : a = b := by
  cases a; cases b; congr

def Intertwines (f : X ⟶ Y) (a : IdentityLift X) (b : IdentityLift Y) : Prop :=
  a.endo ≫ f = f ≫ b.endo

variable {f : X ⟶ Y} {g : Y ⟶ Z} {a a' : IdentityLift X} {b b' : IdentityLift Y}
  {c : IdentityLift Z}

lemma intertwines_one (f : X ⟶ Y) : Intertwines f (one X) (one Y) :=
  (id_comp _).trans (comp_id _).symm

lemma Intertwines.seq (h : Intertwines f a b) (k : Intertwines g b c) :
    Intertwines (f ≫ g) a c := by
  rw [Intertwines, ← assoc, h, assoc, k, assoc]

lemma Intertwines.left (k : Intertwines g b c) (u : QuasiFullyFaithful g)
    (h : Intertwines (f ≫ g) a c) :
    Intertwines f a b := by
  apply u.cancel
  · intro i; change f.obj (a.endo.obj _) = b.endo.obj _; rw [a.obj, b.obj]; rfl
  rw [assoc, assoc, k, h, assoc]

lemma Intertwines.right (k : Intertwines f a b) (u : DKEquivalence f)
    (h : Intertwines (f ≫ g) a c) :
    Intertwines g b c := by
  apply u.pre_cancel
  · rw [comp_cohomology, comp_cohomology, b.cohomology_id, c.cohomology_id, id_comp, comp_id]
  rw [← assoc, ← k, assoc, h, assoc]

lemma Intertwines.from (h : Intertwines f a b) (u : QuasiFullyFaithful f) (k : Intertwines f a' b) :
    a = a' :=
  ext (u.cancel (by intro; rw [a.obj, a'.obj]) (h.trans k.symm))

lemma Intertwines.target (h : Intertwines f a b) (u : DKEquivalence f) (k : Intertwines f a b') :
    b = b' :=
  ext (u.pre_cancel (by rw [b.cohomology_id, b'.cohomology_id]) (h.symm.trans k))

lemma lift (u : QuasiFullyFaithful f) (b : IdentityLift Y) : ∃ a, Intertwines f a b := by
  obtain ⟨_, d, e⟩ := u.cohomology_lift (h := f ≫ b.endo) (f := 𝟙 _)
    (by rw [comp_cohomology, b.cohomology_id, comp_id, id_comp])
  exact ⟨⟨_, d⟩, e⟩

lemma send (u : DKEquivalence f) (a : IdentityLift X) : ∃ b, Intertwines f a b := by
  obtain ⟨_, d, e⟩ := u.pre_lift (h := a.endo ≫ f) (g := 𝟙 _)
    (by rw [comp_cohomology, a.cohomology_id, comp_id, id_comp])
  exact ⟨⟨_, d⟩, e.symm⟩

lemma compare {f : X ⟶ Y} {g : Z ⟶ W} {u : X ⟶ Z} {v : Y ⟶ W} {d : IdentityLift W}
    (sq : f ≫ v = u ≫ g)
    (hu : Intertwines u a c) (hv : Intertwines v b d) (du : DKEquivalence u)
      (ev : QuasiFullyFaithful v) :
    Intertwines f a b ↔ Intertwines g c d :=
  ⟨fun h => hu.right du (sq ▸ h.seq hv), fun k => hv.left ev (sq.symm ▸ hu.seq k)⟩

lemma Intertwines.one_left (h : Intertwines f a b) (u : QuasiFullyFaithful f) (k : b = one _) :
    a = one _ := h.from u (k.symm ▸ intertwines_one f)

lemma Intertwines.one_right (h : Intertwines f a b) (u : DKEquivalence f) (k : a = one _) :
    b = one _ := h.target u (k.symm ▸ intertwines_one f)

def box (a : IdentityLift X) (b : IdentityLift Y) : IdentityLift (X ⊗ Y) where
  endo := a.endo ⊗ₘ b.endo
  cohomology_id := by rw [tensor_cohomology, a.cohomology_id, b.cohomology_id, id_tensorHom_id]; rfl

lemma Intertwines.box {g : Z ⟶ W} {d : IdentityLift W}
    (h : Intertwines f a b) (k : Intertwines g c d) :
    Intertwines (f ⊗ₘ g) (a.box c) (b.box d) := by
  dsimp [Intertwines, IdentityLift.box]
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, k]

end IdentityLift
end CategoryTheory.DG.MarkedDG

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  OAI.CategoryTheory.DG.MarkedDG.IdentityLift EnhancedSewing PhasedTangle Cylinder
open CylinderReparam
open scoped MonoidalCategory

namespace IsLocal

abbrev NamedFiber {h : PhaseMode} (F : GlobalDiagram h)
    (a : Cylinder.Boundary h Manifold.Collars.planeDisk) :=
  (actual F a.signature).indexed

abbrev IsStack (a b c : DiskEdge) :=
  OrderedStack (Cylinder.both a b) c [false, true] (Cylinder.both OrderedPair.half.l
      OrderedPair.half.r)

variable {G : GlobalDiagram .bare} {t : IsLocal G}

theorem BareStackRigid.one (p : t.BareStackRigid)
    (no_empty : ∀ {X Y : MarkedDG}, IsEmpty X.Obj → ∀ f g : X ⟶ Y, f = g)
    (R : ∀ a, IdentityLift (NamedFiber G a) → Prop)
    (hit : ∀ a, hasField a → ∃ x, R a x)
    (join : ∀ a b c (k : IsStack a b c) x y z, R a x → R b y → R c z →
      Intertwines (t.pair k.op) (x.box y) z)
    (a : DiskEdge) (x : IdentityLift (NamedFiber G a)) (hx : R a x) :
    x = IdentityLift.one _ := by
  choose f pf ef using show
      ∀ b, ∃ y, (hasField b → R b y) ∧ (a = b → HEq x y) from by
    intro b
    by_cases e : a = b
    · subst b; exact ⟨x, fun _ => hx, fun _ => HEq.rfl⟩
    by_cases v : hasField b
    · obtain ⟨y, r⟩ := hit b v
      exact ⟨y, fun _ => r, fun u => (e u).elim⟩
    exact ⟨IdentityLift.one _, fun w => (v w).elim, fun u => (e u).elim⟩
  rw [eq_of_heq (ef a rfl)]
  apply IdentityLift.ext
  refine p (fun b => (f b).endo) (fun b => (f b).cohomology_id) ?_ a
  intro b c e
  by_cases v : hasField b ∧ hasField c
  · have w : hasField (b.seq c e) := hasField_act (OrderedStack.join e .half).op (by rintro (_|_); exact v.1; exact v.2)
    exact join b c _ (OrderedStack.join e .half) _ _ _ (pf b v.1) (pf c v.2) (pf _ w)
  apply no_empty; exact ⟨fun z => v ⟨⟨z.1⟩, ⟨z.2⟩⟩⟩

abbrev IsHalfStack (a : Bool → DiskEdge) (c : DiskEdge) :=
  OrderedStack a c [false, true] (Cylinder.both OrderedPair.half.l OrderedPair.half.r)

lemma band_heq (t : IsLocal G) {a b : Bool → DiskEdge} {c} (e : a = b)
    (k : IsHalfStack a c) (d : IsHalfStack b c) :
    HEq (t.pair k.op) (t.pair d.op) := by
  subst e; rfl

end IsLocal

namespace ForgetPhase
open IsLocal

variable {h : PhaseMode} {F : GlobalDiagram h} {G : GlobalDiagram .bare}

abbrev forgetOnFiber (e : ForgetPhase F G) (a : Cylinder.Boundary h Manifold.Collars.planeDisk) :
    NamedFiber F a ⟶ NamedFiber G a.forget :=
  strict (e.forgetPhase a.signature)

/-- Lifted-ghost relation from a chosen ghost family `z`. -/
inductive ForgetfulAutomorphism (e : ForgetPhase F G) (z : ∀ a, IdentityLift (NamedFiber F a)) :
    (c : DiskEdge) → IdentityLift (NamedFiber G c) → Prop where
  | spark {a : Cylinder.Boundary h Manifold.Collars.planeDisk} {x} (d : hasField a)
      (w : Intertwines (e.forgetOnFiber a) (z a) x) : ForgetfulAutomorphism e z a.forget x

lemma forgetOnFiber_dkEquivalence (e : ForgetPhase F G) (k : e.EquivalenceOnEdges Manifold.Collars.planeDisk)
    (a : Cylinder.Boundary h Manifold.Collars.planeDisk)
    (d : hasField a) :
    DKEquivalence (e.forgetOnFiber a) := k a d

abbrev HalfPlays {a : Bool → DiskEdge} {b : DiskEdge}
    (m : Insertion (fun i => (a i).signature) b.signature) :=
  Realizes (a := a) (b := b) (ramp Manifold.Collars.planeDisk ∘
      Cylinder.both OrderedPair.half.l OrderedPair.half.r) 0 m

abbrev BareHalfStack {a : Bool → Cylinder.Boundary h Manifold.Collars.planeDisk}
    {b : Cylinder.Boundary h Manifold.Collars.planeDisk}
    (m : Insertion (fun i => (a i).signature) b.signature) :=
  HalfPlays (a := fun i => (a i).forget) (b := b.forget) m.forget

theorem forgetOnFiber_pair (e : ForgetPhase F G) (s : IsLocal F) (t : IsLocal G)
    {a : Bool → Cylinder.Boundary h Manifold.Collars.planeDisk}
      {b : Cylinder.Boundary h Manifold.Collars.planeDisk}
    (m : Insertion (fun i => (a i).signature) b.signature)
    (p : BareHalfStack (a := a) (b := b) m)
    (k : IsHalfStack (fun i => (a i).forget) b.forget) :
    s.pair m ≫ e.forgetOnFiber b =
      (e.forgetOnFiber (a false) ⊗ₘ e.forgetOnFiber (a true)) ≫ t.pair k.op := by
  rw [p.unique k.realizes |>.symm]
  have d := (e.insertionMultimap_sq s t m).binary
  rw [s.insertionMultimap_pair, t.insertionMultimap_pair] at d
  exact d

end ForgetPhase

open ForgetPhase

variable {h : PhaseMode} {F : GlobalDiagram h} {G : GlobalDiagram .bare} {t : IsLocal G}

def IsLocal.PreservesStacks (s : IsLocal F) (z : ∀ a, IdentityLift (NamedFiber F a)) : Prop :=
  ∀ (a : Bool → Cylinder.Boundary h Manifold.Collars.planeDisk)
    (b : Cylinder.Boundary h Manifold.Collars.planeDisk),
    IsHalfStack (fun i => (a i).forget) b.forget →
    ∃ m : Insertion (fun i => (a i).signature) b.signature, ∃ D, (h = .bare → D = 0) ∧
      Realizes (a := a) (b := b) (ramp Manifold.Collars.planeDisk ∘
          Cylinder.both OrderedPair.half.l OrderedPair.half.r) D m ∧
      Intertwines (s.pair m) ((z (a false)).box (z (a true))) (z b)

def IsLocal.StackRigid (s : IsLocal F) : Prop :=
  ∀ z, s.PreservesStacks z → ∀ a, z a = IdentityLift.one _

theorem ForgetPhase.stackRigid (e : ForgetPhase F G) (s : IsLocal F) (p : t.BareStackRigid)
    (no_empty : ∀ {X Y : MarkedDG}, IsEmpty X.Obj → ∀ f g : X ⟶ Y, f = g)
    (k : e.EquivalenceOnEdges Manifold.Collars.planeDisk)
    (r : ∀ b : IsLocal.DiskEdge, hasField b → ∃ a : Cylinder.Boundary h Manifold.Collars.planeDisk,
        a.forget = b ∧ hasField a) :
    s.StackRigid := by
  intro z flick a
  by_cases d : hasField a
  swap
  · exact IdentityLift.ext (no_empty ⟨fun x => d ⟨x⟩⟩ _ _)
  obtain ⟨x, h⟩ := IdentityLift.send (e.forgetOnFiber_dkEquivalence k a d) (z a)
  apply h.one_left (e.forgetOnFiber_dkEquivalence k a d).qff
  refine p.one no_empty (e.ForgetfulAutomorphism z) ?_ ?_ _ x (.spark d h)
  · intro b l
    obtain ⟨b', rfl, l'⟩ := r b l
    obtain ⟨_, w⟩ := IdentityLift.send (e.forgetOnFiber_dkEquivalence k b' l') (z b')
    exact ⟨_, .spark l' w⟩
  rintro _ _ _ q _ _ _ (@⟨A, x, d, r⟩) (@⟨B, y, d', r'⟩) (@⟨C, u, d'', r''⟩)

  have eq : Cylinder.both A.forget B.forget = fun i => (Cylinder.both A B i).forget := by
    funext i; cases i <;> rfl
  have q' : IsLocal.IsHalfStack (fun i => (Cylinder.both A B i).forget) C.forget := eq ▸ q
  obtain ⟨m, _, _, play, w⟩ := flick _ _ q'
  have sq := e.forgetOnFiber_pair s t m play.forget q'
  have e' : t.pair q.op = t.pair q'.op := eq_of_heq (t.band_heq eq q q')
  rw [e']
  exact (IdentityLift.compare sq (r.box r') r'' ((e.forgetOnFiber_dkEquivalence k _ d).tensor (e.forgetOnFiber_dkEquivalence k _ d'))
    (e.forgetOnFiber_dkEquivalence k _ d'').qff).mp w

end Geometry.Skein.SpatialAlgebra

end

end OAI
