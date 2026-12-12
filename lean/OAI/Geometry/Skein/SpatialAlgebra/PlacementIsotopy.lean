import OAI.Geometry.ExoticSphere.Holonomy.DiskIsotopies
import OAI.Geometry.ExoticSphere.Holonomy.RoundDisk
import OAI.Geometry.Skein.SpatialAlgebra.DiskTests

/-!
A piecewise smooth path connects disjoint disk placements and transports full faithfulness between
them.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  ExoticSphere.Decomposition EnhancedSewing PhasedTangle
open scoped OAI.CategoryTheory.DG.Multimap

namespace IsotopyComparison
open ExoticSphere.Holonomy ExoticSphere.Holonomy.DiskEmbeddings Cylinder FramedFamily Set Function
  Filter _root_.Topology Manifold.Gluing
open unitInterval

theorem groundWide {n : ℕ} {P : OpenManifold n} {s} {p : P.X → Embedding} (h : SmoothFamily P s p) :
    PlacementFamily P s (plane ∘ p) := by
  intro z hz
  let r (z : P.X × Disk.X) : P.X × (total ExoticSphere.Holonomy.disk.surface).X := (z.1, (1, z.2))
  have w :
      SmoothAt (P.prod Disk.toOpenManifold)
        (P.prod (total ExoticSphere.Holonomy.disk.surface).toOpenManifold) r z :=
    smoothAt_fst.pair ((smoothAt_const (B := _) 1).pair smoothAt_snd)
  have u :=
    SmoothGermWithin.comp (A := P.prod Disk.toOpenManifold)
      (B := P.prod (total ExoticSphere.Holonomy.disk.surface).toOpenManifold)
    (f := r) (x := z) (s := Prod.fst ⁻¹' s) (h (r z) hz) w.smoothGermWithin hz self_mem_nhdsWithin
  exact u.snd.congr (Eventually.of_forall fun _ => (p _).base_eq _ _)

theorem groundPP {p : I → Embedding} (h : SmoothFamilyOn R p) :
    PlacementPiecewiseSmooth (plane ∘ p) := by
  obtain ⟨r, hr⟩ := exists_retract (show Set.Nonempty I from ⟨_, (0 : I).prop⟩)
  have w := groundWide (h r hr)
  rw [PlacementPiecewiseSmooth, plotFilter_iff]
  refine Eventually.of_forall fun _ q h => ?_
  have k : SmoothChangeOn q.P R q.s I (Subtype.val ∘ q.r) :=
    ⟨fun _ _ => Subtype.property _, h.smooth⟩
  have eq (x : q.P.X) : r (Subtype.val (q.r x)) = q.r x := hr _
  simpa only [Function.comp_apply, eq] using w.reparam k

variable {ι : Type} {X Y : Manifold.Collars.OrientedManifold 2}

private theorem muxExt {f g : DisjointPlacements (fun _ : ι => X) Y}
    (e : ∀ i x, (f.e i).f x = (g.e i).f x) : f = g := by
  have ext {a b : Manifold.Collars.OrientedEmbedding X Y} (h : a.f = b.f) : a = b := by cases a; cases b; cases h; rfl
  obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g
  exact DisjointPlacements.mk.injEq .. |>.mpr (funext fun i => ext (funext (e i)))

abbrev Multiplication (X : Manifold.Collars.OrientedManifold 2) :=
  DisjointPlacements (fun _ : ι => X) X

def ConnectedPlacements (X : Manifold.Collars.OrientedManifold 2) : Prop :=
  ∀ (ι : Type) [Finite ι] (f g : Multiplication (ι := ι) X),
    ∃ p : I → Multiplication X, p 0 = f ∧ p 1 = g ∧ DisjointPlacementsPiecewiseSmooth p

theorem connectedPlacementsDisk : ConnectedPlacements Disk := by
  intro ι _ f g
  obtain ⟨p, e, d, a, w⟩ := DiskEmbeddings.smoothFamilyOn
    (fun i => DirectEmbedding.straight ExoticSphere.Holonomy.disk ExoticSphere.Holonomy.disk (f.e i)) (fun i => DirectEmbedding.straight ExoticSphere.Holonomy.disk ExoticSphere.Holonomy.disk (g.e i))
    f.disjointImages g.disjointImages
  let x (t : I) : Multiplication (ι := ι) Disk := ⟨fun i => plane (p i t), a t⟩
  refine ⟨x, muxExt ?_, muxExt ?_, fun i => groundPP (w i)⟩
  · intro i z; dsimp only [x]; rw [e]; rfl
  · intro i z; dsimp only [x]; rw [d]; rfl

private def transportPlacements (a : Manifold.Collars.OrientedEmbedding X Y)
    (b : Manifold.Collars.OrientedEmbedding Y X)
    (f : Multiplication (ι := ι) X) : Multiplication (ι := ι) Y where
  e i := (b.comp (f.e i)).comp a
  disjointImages {i j} h := disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact disjoint_left.mp (f.disjointImages h) ⟨_, rfl⟩ ⟨_, a.inj e⟩)

theorem ConnectedPlacements.retract (h : ConnectedPlacements X)
    (a : Manifold.Collars.OrientedEmbedding X Y) (b : Manifold.Collars.OrientedEmbedding Y X)
    (r : LeftInverse a.f b.f) :
    ConnectedPlacements Y := by
  intro ι _ f g
  have k : LeftInverse (transportPlacements (ι := ι) a b) (transportPlacements b a) := by
    intro m
    apply muxExt
    intro i z
    change a.f (b.f ((m.e i).f (a.f (b.f z)))) = _
    rw [r, r]
  obtain ⟨p, e, d, w⟩ := h ι (transportPlacements b a f) (transportPlacements b a g)
  exact ⟨fun t => transportPlacements a b (p t), (congrArg _ e).trans (k _),
      (congrArg _ d).trans (k _),
    fun i => ((PlacementPiecewiseSmooth.const b).thenP (w i)).thenP (PlacementPiecewiseSmooth.const a)⟩

theorem connectedPlacementsPlate : ConnectedPlacements Manifold.Collars.planeDisk :=
  connectedPlacementsDisk.retract toRoundDisk ofRoundDisk toRoundDisk_ofRoundDisk

end IsotopyComparison

section
open Cylinder

variable {F : GlobalDiagram .bare} {s : IsLocal F}

theorem IsLocal.ExistsFaithfulGrid.fore (h : s.ExistsFaithfulGrid) {n : ℕ} (f : DiskPlacement n)
    (a : Fin n → DiskEdge) : QuasiFullyFaithful (s.insertionMultimap (f.op a)).hom := by
  obtain ⟨g, axis⟩ := h n
  obtain ⟨p, rfl, rfl, w⟩ := IsotopyComparison.connectedPlacementsPlate (Fin n) f g
  exact (s.insertionMultimap_horiz_move a qff_invariant (P := Topology.Prism.interval) w
    (0 : unitInterval) (1 : unitInterval)).mpr (axis.fullyFaithful_row a)

variable {I : Type} [Finite I]

omit [Finite I] in
theorem IsotopyComparison.splitter {J : Type} (e : J ≃ I) :
    InputPartition (fun j (_ : Unit) => e j) :=
  ⟨by
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ h
    cases e.injective h
    rfl, fun i => ⟨⟨e.symm i, ()⟩, e.apply_symm_apply _⟩⟩

theorem IsLocal.ExistsFaithfulGrid.fullyFaithfulPlacements (h : s.ExistsFaithfulGrid)
    (c : CoverGeneratedLocal F) :
    s.FullyFaithfulPlacements := by
  intro I _ f a
  by_cases d : ∀ i, hasField (a i)
  swap
  · intro x
    exact (d fun i => ⟨tensorComponent x i⟩).elim
  let := Fintype.ofFinite I
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let g : DiskPlacement n := ⟨fun j => f.e (e j), fun _ _ k => f.disjointImages (e.injective.ne k)⟩
  have r := IsotopyComparison.splitter e
  let p := DisjointPlacements.single (.refl Manifold.Collars.planeDisk)
  have w := f.boundary_subst g (fun _ => p) r (fun _ _ => rfl) a
  have v : ∀ z k, QuasiFullyFaithful (s.insertionMultimap (g.pushforward
      (fun j => p.boundary (fun _ => a (e j))) z k)).hom :=
    by intro z k; subst z; exact h.fore _ _
  have op := f.pushforward_subst g (fun _ => p) r (fun _ _ => rfl) a _ _ rfl w.symm (fun _ => rfl)
  change QuasiFullyFaithful (s.insertionMultimap (f.pushforward a _ rfl)).hom
  rw [op, s.insertionMultimap_subst]
  refine (qff_invariant.subst _ _ (fun j => ?_)).mpr (v _ _)
  exact c.dk_placement p _ _ _ s (fun _ => d _) (fun x => Set.mem_iUnion.mpr ⟨(), x, rfl⟩)

end
open Cylinder

theorem hasField_total {I : Type} [Finite I] {X : I → Manifold.Collars.OrientedManifold 2}
    {Y : Manifold.Collars.OrientedManifold 2}
    {f : DisjointPlacements X Y} (h : DiskDensity.Total f)
    {u : PhaseMode} (a : ∀ i, Cylinder.Boundary u (X i)) :
    hasField (f.boundary a) ↔ ∀ i, hasField (a i) := by
  refine ⟨?_, hasField_act (f.op a)⟩
  rintro ⟨x⟩
  obtain ⟨y, _⟩ := (DisjointPlacements.act_bijective h a).surjective x
  exact fun i => ⟨y i⟩

def DiskDecomposition.ofTotal {Y : Manifold.Collars.OrientedManifold 2} {n : ℕ}
    {f : DisjointPlacements (fun _ : Fin n => Manifold.Collars.planeDisk) Y}
    (t : DiskDensity.Total f) : DiskDecomposition Y where
  n := n
  mux := f
  total := t
  split b := by
    obtain ⟨a, rfl⟩ := (DisjointPlacements.boundary_bijective t).surjective b
    exact ⟨a, rfl, (hasField_total t a).mp⟩

def DiskDecomposition.disks (n : ℕ) : DiskDecomposition (DiskDensity.Disks n) :=
  .ofTotal (DiskDensity.Disks.total n)

namespace CoverGeneratedLocal
variable {h : PhaseMode} {F : GlobalDiagram h}

theorem flag (c : CoverGeneratedLocal F) (s : IsLocal F)
    {I : Type} [Finite I] {X : I → Manifold.Collars.OrientedManifold 2}
      {Y : Manifold.Collars.OrientedManifold 2}
    (f : DisjointPlacements X Y) (a : ∀ i, Cylinder.Boundary h (X i)) (t : DiskDensity.Total f) :
    DKEquivalence (s.insertionMultimap (f.op a)).hom := by
  by_cases d : hasField (f.boundary a)
  · exact c.horizontal f a s ((hasField_total t a).mp d) (by simp [t.field])
  exact ⟨fun x => (d ⟨(s.insertionMultimap (f.op a)).hom.obj x⟩).elim, fun y => (d ⟨y⟩).elim⟩

theorem moves_dk (c : CoverGeneratedLocal F) (s : IsLocal F)
    {I : Type} [Finite I] (f g : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk)
        Manifold.Collars.planeDisk)
    (a : I → Cylinder.Boundary h Manifold.Collars.planeDisk) (t : DiskDensity.Total g) :
    DKEquivalence (s.insertionMultimap (f.op a)).hom := by
  obtain ⟨p, rfl, rfl, w⟩ := IsotopyComparison.connectedPlacementsPlate I f g
  exact (s.insertionMultimap_horiz_move a dk_invariant (P := Topology.Prism.interval) w
    (0 : unitInterval) (1 : unitInterval)).mpr (c.flag s _ a t)

theorem stream (c : CoverGeneratedLocal F) (s : IsLocal F)
    (f : DisjointPlacements (fun _ : Unit => Manifold.Collars.planeDisk) Manifold.Collars.planeDisk)
      (a : Unit → Cylinder.Boundary h Manifold.Collars.planeDisk) :
    DKEquivalence (s.insertionMultimap (f.op a)).hom :=
  c.moves_dk s f (.single (.refl Manifold.Collars.planeDisk)) a (fun x => ⟨(), x, rfl⟩)

end CoverGeneratedLocal

end

end OAI.Geometry.Skein.SpatialAlgebra
