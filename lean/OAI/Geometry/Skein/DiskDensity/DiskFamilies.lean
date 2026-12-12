import OAI.Geometry.Manifold.Collars.DisjointUnions
import OAI.Geometry.Skein.Cylinder.DisjointPlacements

/-!
Finite disjoint unions of disks give the covering families used for marked inputs.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

variable {n : ℕ} {I : Type} {A : I → Manifold.Collars.OrientedManifold n}
  {B C : Manifold.Collars.OrientedManifold n}

def Total (a : DisjointPlacements A B) := ∀ y : B.X, ∃ i x, (a.e i).f x = y

lemma Total.field {a : DisjointPlacements A B} (ha : Total a) : a.images = univ :=
  eq_univ_of_forall fun y => mem_iUnion.mpr (ha y)

lemma mux_tag (a : DisjointPlacements A B) {i j} {x : (A i).X} {y : (A j).X}
    (h : (a.e i).f x = (a.e j).f y) : i = j := by
  by_contra e
  exact disjoint_left.mp (a.disjointImages e) ⟨x, rfl⟩ ⟨y, h.symm⟩

variable {a : DisjointPlacements A B}

def Total.slices (ha : Total a) : Manifold.Collars.Decomposition (fun i => (A i).X) B.X :=
  ⟨_, Manifold.Collars.Decomposition.union_of _ (mux_tag _) (fun i => (a.e i).inj) ha⟩

def Total.desc (ha : Total a) (b : DisjointPlacements A C) :
    Manifold.Collars.OrientedEmbedding B C where
  f := ha.slices.glue (fun i => (b.e i).f)
  preservesOrientation := ha.slices.positive (fun i => (a.e i).preservesOrientation) (fun i => by
    rw [show ha.slices.glue (fun i => (b.e i).f) ∘ ha.slices.inclusion i = (b.e i).f from
      funext (ha.slices.desc_put (fun i => (b.e i).f) i)]
    exact (b.e i).preservesOrientation)
  inj := by
    intro x y h
    obtain ⟨i, x, rfl⟩ := ha.slices.cover x
    obtain ⟨j, y, rfl⟩ := ha.slices.cover y
    rw [Manifold.Collars.Decomposition.desc_put, Manifold.Collars.Decomposition.desc_put] at h
    obtain rfl := mux_tag b h
    rw [(b.e i).inj h]

lemma Total.desc_on (ha : Total a) (b : DisjointPlacements A C) (i) (x : (A i).X) :
    (ha.desc b).f ((a.e i).f x) = (b.e i).f x :=
  ha.slices.desc_put (fun i => (b.e i).f) _ _

lemma Total.range_desc (ha : Total a) (b : DisjointPlacements A C) :
    range (ha.desc b).f = b.images := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, x, rfl⟩ := ha x
    rw [ha.desc_on]
    exact mem_iUnion.mpr ⟨i, x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ha.desc_on _ _ x⟩

section
variable (A) [Countable I]

def disjointUnion : Manifold.Collars.OrientedManifold n where
  toOpenManifold := Manifold.Collars.DisjointUnion.smooth (fun i => (A i).toOpenManifold)
  orientation := Manifold.Collars.DisjointUnion.orient _ (fun i => (A i).orientation)
  hausdorff := inferInstanceAs (T2Space (Σ i, (A i).X))
  secondCountable := inferInstanceAs (SecondCountableTopology (Σ i, (A i).X))

def summandInclusions : DisjointPlacements A (disjointUnion A) where
  e i := ⟨Manifold.Collars.DisjointUnion.inc (fun j => (A j).toOpenManifold) i,
    Manifold.Collars.DisjointUnion.positive _ (fun j => (A j).orientation) i, by
      change Injective (Sigma.mk (β := fun j => (A j).X) i)
      exact sigma_mk_injective⟩
  disjointImages := by
    intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact ne (congrArg Sigma.fst h.symm)

lemma disjointUnionTotal : Total (summandInclusions A) :=
  fun x => ⟨x.1, x.2, rfl⟩

end

def Disks : ℕ → Manifold.Collars.OrientedManifold 2
  | 1 => Manifold.Collars.planeDisk
  | 0 => disjointUnion (fun _ : Fin 0 => Manifold.Collars.planeDisk)
  | n+2 => disjointUnion (fun _ : Fin (n+2) => Manifold.Collars.planeDisk)

def Disks.round :
    (n : ℕ) → DisjointPlacements (fun _ : Fin n => Manifold.Collars.planeDisk) (Disks n)
  | 1 => ⟨fun _ => .refl Manifold.Collars.planeDisk,fun {_ _} h => (h (Subsingleton.elim ..)).elim⟩
  | 0 => summandInclusions _
  | _+2 => summandInclusions _

lemma Disks.total : (n : ℕ) → Total (Disks.round n)
  | 1 => fun x => ⟨0,x,rfl⟩
  | 0 => disjointUnionTotal _
  | _+2 => disjointUnionTotal _

universe u

def CoversDisks {D : Type u} (X : D → Manifold.Collars.OrientedManifold 2) :=
  ∀ n, ∃ (d : D) (a : DisjointPlacements (fun _ : Fin n => Manifold.Collars.planeDisk) (X d)),
    Total a

lemma Disks.coversDisks : CoversDisks Disks :=
  fun n => ⟨n, Disks.round n, Disks.total n⟩

lemma CoversDisks.exists_embedding_range_eq_images {D : Type u} {X : D → Manifold.Collars.OrientedManifold 2}
    (h : CoversDisks X)
    [Finite I] {Y : Manifold.Collars.OrientedManifold 2} (b : DisjointPlacements
        (fun _ : I => Manifold.Collars.planeDisk) Y) :
    ∃ (d : D) (f : Manifold.Collars.OrientedEmbedding (X d) Y), range f.f = b.images := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨d, a, ha⟩ := h n
  let c : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk) (X d) :=
    ⟨fun i => a.e (e i), fun _ _ ne => a.disjointImages (e.injective.ne ne)⟩
  have hc : Total c := by
    intro x
    obtain ⟨i, x, rfl⟩ := ha x
    obtain ⟨i, rfl⟩ := e.surjective i
    exact ⟨i, x, rfl⟩
  exact ⟨d, hc.desc b, hc.range_desc b⟩

end

end OAI.Geometry.Skein.DiskDensity
