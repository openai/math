import OAI.Geometry.Manifold.CylinderOrientations

/-!
Disjoint decompositions of collared bodies induce decompositions of their boundaries and interiors.
-/

/-! ## Disjoint unions -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {I : Type}

structure Decomposition (X : I → Type) (A : Type) where
  inclusion : (i : I) → X i → A
  union : Bijective (fun p : Σ i, X i => inclusion p.1 p.2)

namespace Decomposition

variable {X Y : I → Type} {A B : Type} (s : Decomposition X A)

def sigma (X : I → Type) : Decomposition X (Σ i, X i) :=
  ⟨Sigma.mk, bijective_id⟩

lemma tag {i j : I} {x : X i} {y : X j} (h : s.inclusion i x = s.inclusion j y) :
    i = j :=
  congrArg Sigma.fst (s.union.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) h)

lemma inj (i) : Injective (s.inclusion i) :=
  fun x y h => sigma_mk_injective (s.union.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨i, y⟩) h)

lemma cover (a : A) : ∃ i x, s.inclusion i x = a := by
  obtain ⟨⟨i, x⟩, h⟩ := s.union.2 a
  exact ⟨i, x, h⟩

def equiv : (Σ i, X i) ≃ A := Equiv.ofBijective _ s.union

def glue (f : (i : I) → X i → B) (a : A) : B :=
  f (s.equiv.symm a).1 (s.equiv.symm a).2

lemma desc_put (f : (i : I) → X i → B) (i) (x) :
    s.glue f (s.inclusion i x) = f i x :=
  congrArg (fun p : Σ i, X i => f p.1 p.2) (s.equiv.symm_apply_apply ⟨i, x⟩)

lemma union_of (p : (i : I) → X i → A)
    (tag : ∀ {i j x y}, p i x = p j y → i = j)
    (inj : ∀ i, Injective (p i)) (cover : ∀ a, ∃ i x, p i x = a) :
    Bijective (fun q : Σ i, X i => p q.1 q.2) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    dsimp at h
    obtain rfl := tag h
    rw [inj i h]
  intro a
  obtain ⟨i, x, h⟩ := cover a
  exact ⟨⟨i, x⟩, h⟩

/-- Transfer disjointness through injective functions. Coverage is a separate hypothesis. -/
lemma transfer (p : (i : I) → Y i → B)
    (f : (i : I) → Y i → X i) (g : B → A)
    (inj : ∀ i, Injective (f i))
    (via : ∀ i y, g (p i y) = s.inclusion i (f i y))
    (cover : ∀ b, ∃ i y, p i y = b) :
    Bijective (fun q : Σ i, Y i => p q.1 q.2) := by
  refine union_of p ?_ ?_ cover
  · intro i j x y h
    exact s.tag ((via i x).symm.trans ((congrArg g h).trans (via j y)))
  intro i x y h
  exact inj i (s.inj i ((via i x).symm.trans ((congrArg g h).trans (via i y))))

def pair (B : Type) : Decomposition (fun i => X i × B) (A × B) where
  inclusion i := Prod.map (s.inclusion i) id
  union := union_of _ (by
    rintro i j ⟨x, u⟩ ⟨y, v⟩ h
    exact s.tag (Prod.mk.inj h).1)
    (fun i => (s.inj i).prodMap injective_id)
    (by
      rintro ⟨a, b⟩
      obtain ⟨i, x, rfl⟩ := s.cover a
      exact ⟨i, (x, b), rfl⟩)

variable (t : Decomposition Y B) {f : (i : I) → X i → Y i} {g : A → B}

lemma injective (hf : ∀ i, Injective (f i))
    (h : ∀ i x, g (s.inclusion i x) = t.inclusion i (f i x)) : Injective g := by
  intro a b e
  obtain ⟨i, x, rfl⟩ := s.cover a
  obtain ⟨j, y, rfl⟩ := s.cover b
  rw [h, h] at e
  obtain rfl := t.tag e
  rw [hf i (t.inj i e)]

lemma surjective (hf : ∀ i, Surjective (f i))
    (h : ∀ i x, g (s.inclusion i x) = t.inclusion i (f i x)) : Surjective g := by
  intro b
  obtain ⟨i, y, rfl⟩ := t.cover b
  obtain ⟨x, rfl⟩ := hf i y
  exact ⟨_, h i x⟩

def IsOpen [∀ i, TopologicalSpace (X i)] [TopologicalSpace A] : Prop :=
  ∀ i, Topology.IsOpenEmbedding (s.inclusion i)

namespace IsOpen
variable {s} [∀ i, TopologicalSpace (X i)] [TopologicalSpace A]

lemma continuous [TopologicalSpace B] (hs : s.IsOpen)
    (h : ∀ i, Continuous (g ∘ s.inclusion i)) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨i, x, rfl⟩ := s.cover a
  exact (hs i).continuousAt_iff.mp (h i).continuousAt

lemma desc_continuous [TopologicalSpace B] (hs : s.IsOpen) {p : (i : I) → X i → B}
    (h : ∀ i, Continuous (p i)) : Continuous (s.glue p) := by
  refine hs.continuous ?_
  intro i
  rw [show s.glue p ∘ s.inclusion i = p i from funext (s.desc_put p i)]
  exact h i

lemma pair (hs : s.IsOpen) (B : Type) [TopologicalSpace B] :
    (s.pair B).IsOpen :=
  fun i => (hs i).prodMap Topology.IsOpenEmbedding.id

lemma sigma (X : I → Type) [∀ i, TopologicalSpace (X i)] :
    (Decomposition.sigma X).IsOpen :=
  fun _ => Topology.IsOpenEmbedding.sigmaMk

lemma openEmbedding [TopologicalSpace B] (hs : s.IsOpen)
    (h : ∀ i, Topology.IsOpenEmbedding (g ∘ s.inclusion i)) (inj : Injective g) :
    Topology.IsOpenEmbedding g := by
  refine isOpenEmbedding_of_map_nhds inj ?_
  intro a
  obtain ⟨i, x, rfl⟩ := s.cover a
  exact map_nhds_of_comp (hs i) _ ((h i).map_nhds_eq _)

lemma openOf (hs : s.IsOpen) (U : Set A)
    (h : ∀ i, _root_.IsOpen (s.inclusion i ⁻¹' U)) : _root_.IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨i, x, rfl⟩ := s.cover a
  rw [← (hs i).map_nhds_eq x]
  exact (h i).mem_nhds ha

lemma closedOf (hs : s.IsOpen) (U : Set A)
    (h : ∀ i, IsClosed (s.inclusion i ⁻¹' U)) : IsClosed U :=
  isOpen_compl_iff.mp (hs.openOf Uᶜ fun i => (h i).isOpen_compl)

end IsOpen

variable {n m : ℕ} {C : I → OpenManifold n} {M : OpenManifold n} {N : OpenManifold m}

lemma localDiffeo (r : Decomposition (fun i => (C i).X) M.X)
    (hr : ∀ i, (C i).atlas.LocalDiffeo M.atlas (r.inclusion i))
    {g : M.X → N.X} (h : ∀ i, (C i).atlas.LocalDiffeo N.atlas (g ∘ r.inclusion i)) :
    M.atlas.LocalDiffeo N.atlas g := by
  intro a
  obtain ⟨i, x, rfl⟩ := r.cover a
  exact SmoothStructure.LocalDiffeoAt.cancel_right (hr i x) (h i x)

lemma positive (r : Decomposition (fun i => (C i).X) M.X)
    {w : (i : I) → Orientation.Field (C i)} {u : Orientation.Field M}
    {P : OpenManifold n} {v : Orientation.Field P}
    (hr : ∀ i, Orientation.PreservesOrientation (w i) u (r.inclusion i))
    {g : M.X → P.X} (h : ∀ i, Orientation.PreservesOrientation (w i) v (g ∘ r.inclusion i)) :
    Orientation.PreservesOrientation u v g := by
  apply Orientation.positive_of
  intro a
  obtain ⟨i, x, rfl⟩ := r.cover a
  exact ((hr i).pointwise x).of_comp_right ((h i).pointwise x)

end Decomposition

end

end OAI.Geometry.Manifold.Collars

/-!
## Disjoint unions of chambers

`CollaredDecomposition` is the positive, full-collar notion. All three spaces (whole,
boundary, interior) occur canonically as disjoint unions.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {I : Type} {n : ℕ}
set_option genInjectivity false

structure CollaredDecomposition (C : I → CollaredPiece n) (M : CollaredPiece n) where
  whole : Decomposition (fun i => (C i).X) M.X
  boundaryMap (i : I) : (C i).orientedBoundary.X → M.orientedBoundary.X
  componentInteriorMap (i : I) : (C i).inside.X → M.inside.X
  localDiffeo (i : I) : (C i).bd.atlas.LocalDiffeo M.bd.atlas (boundaryMap i)
  pos (i : I) : Orientation.PreservesOrientation (C i).cell.orientation M.cell.orientation (componentInteriorMap i)
  collar (i y d) :
    whole.inclusion i ((C i).collar y d) = M.collar (boundaryMap i y) d
  interior_eq (i z) : whole.inclusion i ((C i).interiorInclusion z) = M.interiorInclusion (componentInteriorMap i z)

namespace CollaredDecomposition

variable {C : I → CollaredPiece n} {M : CollaredPiece n} (s : CollaredDecomposition C M)

abbrev point := s.whole.inclusion

lemma boundaryMap_comm (i y) :
    M.body.collar.boundary (s.boundaryMap i y) = s.point i ((C i).body.collar.boundary y) :=
  (s.collar i y 0).symm

def edge : Decomposition (fun i => (C i).bd.X) M.bd.X where
  inclusion := s.boundaryMap
  union := s.whole.transfer _ (fun i => (C i).body.collar.boundary) M.body.collar.boundary
    (fun i => (C i).body.collar.isClosedEmbedding_boundary.injective) s.boundaryMap_comm (by
      intro y
      obtain ⟨i, x, h⟩ := s.whole.cover (M.body.collar.boundary y)
      rcases (C i).body.inner_or_boundary x with ⟨z,rfl⟩|⟨p,rfl⟩
      · exact (M.body.inner_not_boundary (s.componentInteriorMap i z) ⟨y, h.symm.trans (s.interior_eq i z)⟩).elim
      exact ⟨i, p, M.body.collar.isClosedEmbedding_boundary.injective ((s.boundaryMap_comm i p).trans h)⟩)

def core : Decomposition (fun i => (C i).inside.X) M.inside.X where
  inclusion := s.componentInteriorMap
  union := s.whole.transfer _ (fun i => (C i).interiorInclusion) M.interiorInclusion
    (fun i => (C i).body.inner.open_emb.injective) (fun i z => (s.interior_eq i z).symm) (by
      intro z
      obtain ⟨i, x, h⟩ := s.whole.cover (M.interiorInclusion z)
      rcases (C i).body.inner_or_boundary x with ⟨p,rfl⟩|⟨y,rfl⟩
      · exact ⟨i, p, M.body.inner.open_emb.injective ((s.interior_eq i p).symm.trans h)⟩
      exact (M.body.inner_not_boundary z ⟨_, (s.boundaryMap_comm i y).trans h⟩).elim)

lemma edge_open : s.edge.IsOpen :=
  fun i => SmoothStructure.LocalDiffeo.isOpenEmbedding (s.localDiffeo i) (s.edge.inj i)

lemma core_open : s.core.IsOpen :=
  fun i => SmoothStructure.LocalDiffeo.isOpenEmbedding (s.pos i).regular (s.core.inj i)

lemma point_embedding (i) : Topology.IsOpenEmbedding (s.point i) := by
  have se : Topology.IsOpenEmbedding (s.point i ∘ (C i).interiorInclusion) := by
    rw [show s.point i ∘ (C i).interiorInclusion = M.interiorInclusion ∘ s.componentInteriorMap i from
      funext (s.interior_eq i)]
    exact M.body.inner.open_emb.comp (s.core_open i)
  have ce : Topology.IsOpenEmbedding (s.point i ∘ (C i).body.collar.map) := by
    rw [show s.point i ∘ (C i).body.collar.map =
          M.body.collar.map ∘ Prod.map (s.boundaryMap i) id from
      funext fun p => s.collar i p.1 p.2]
    exact M.body.collar.emb.comp ((s.edge_open i).prodMap Topology.IsOpenEmbedding.id)
  refine isOpenEmbedding_of_map_nhds (s.whole.inj i) ?_
  intro x
  rcases (C i).body.inner_or_boundary x with ⟨z,rfl⟩ | ⟨y,rfl⟩
  · exact map_nhds_of_comp (C i).body.inner.open_emb z (se.map_nhds_eq z)
  exact map_nhds_of_comp (C i).body.collar.emb (y, 0) (ce.map_nhds_eq _)

lemma whole_open : s.whole.IsOpen := s.point_embedding

lemma map_innerCollar (i y d) :
    s.componentInteriorMap i ((C i).body.innerCollar (y, d)) = M.body.innerCollar (s.boundaryMap i y, d) :=
  M.body.inner.open_emb.injective
    ((s.interior_eq i _).symm.trans
      ((congrArg (s.point i) ((C i).body.map_innerCollar (y, d))).trans
        ((s.collar i y (toHalf d)).trans
          (M.body.map_innerCollar (s.boundaryMap i y, d)).symm)))

lemma boundaryMap_positive (i) :
    Orientation.PreservesOrientation (C i).orientedBoundary.orientation
      M.orientedBoundary.orientation (s.boundaryMap i) :=
  Orientation.positive_of fun y => Orientation.positiveAt_boundary (C i).cell.toRegionOver
    M.cell.toRegionOver
    (t := ⟨1/2, by norm_num⟩) (s.localDiffeo i y) ((s.pos i).pointwise _)
      (Eventually.of_forall fun p => s.map_innerCollar i p.1 p.2)

lemma point_meets (i x y d) :
    s.point i x = M.collar y d ↔
      ∃ z, x = (C i).collar z d ∧ y = s.boundaryMap i z := by
  obtain ⟨j, b, rfl⟩ := s.edge.cover y
  constructor
  · intro h
    have k : s.point i x = s.point j ((C j).collar b d) :=
      h.trans (s.collar j b d).symm
    obtain rfl := s.whole.tag k
    exact ⟨b, s.whole.inj i k, rfl⟩
  rintro ⟨z, rfl, e⟩
  rw [e]
  exact s.collar i z d

def level (i) : CollarEmbedding (C i) M where
  f := s.point i
  embedding := s.point_embedding i
  inside := ⟨s.componentInteriorMap i, s.pos i, s.core.inj i⟩
  boundaryEmbedding := ⟨s.boundaryMap i, s.boundaryMap_positive i, s.edge.inj i⟩
  interior := funext (s.interior_eq i)
  meets := ⟨⟨1/2,by norm_num⟩, show (0:ℝ)<1/2 by norm_num,
    fun x y d _ => s.point_meets i x y d⟩

end CollaredDecomposition

end

end OAI.Geometry.Manifold.Collars

/-! Also smooth coproducts with orientations. -/

namespace OAI.Geometry.Manifold.Collars.DisjointUnion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {I : Type} {n : ℕ}

section Smooth
variable (A : I → OpenManifold n)

abbrev inc (i : I) (x : (A i).X) : Σ j, (A j).X := ⟨i, x⟩

def summandPatch (i : I) : Patch (Σ j, (A j).X) n :=
  ⟨A i, (inc A i), Topology.IsOpenEmbedding.sigmaMk (σ := fun j => (A j).X) (i := i)⟩

def mixed : PatchAtlas (Σ j, (A j).X) n I where
  patch := summandPatch A
  onto x := ⟨x.1, x.2, rfl⟩
  agrees := by
    intro i j x y e
    obtain rfl : i = j := congrArg Sigma.fst e
    exact (summandPatch A i).compatible_self _ _ e

def smooth : OpenManifold n :=
  ⟨(Σ j, (A j).X), (mixed A).atlas⟩

lemma localDiffeo (i) : (A i).atlas.LocalDiffeo (smooth A).atlas (inc A i) :=
  (mixed A).localDiffeo i

variable (u : (i : I) → Orientation.Field (A i))

lemma orientable :
    ∃ v : Orientation.Field (smooth A), ∀ i, Orientation.PreservesOrientation (u i) v (inc A i) :=
  Orientation.descendOrientation _ (localDiffeo A) u (fun y => ⟨y.1, y.2, rfl⟩) (by
    intro i j x y e
    obtain rfl : i = j := congrArg Sigma.fst e
    obtain rfl := sigma_mk_injective e
    rfl)

def orient : Orientation.Field (smooth A) := (orientable A u).choose

lemma positive (i) : Orientation.PreservesOrientation (u i) (orient A u) (inc A i) :=
  (orientable A u).choose_spec i

end Smooth

variable (C : I → CollaredPiece n)

abbrev edge := smooth (fun i => (C i).bd)

abbrev core := smooth (fun i => (C i).body.inner.domain)

abbrev X := Σ i, (C i).X

abbrev wholeS := Decomposition.sigma (fun i => (C i).X)

abbrev edgeS := Decomposition.sigma (fun i => (C i).bd.X)

abbrev coreS := Decomposition.sigma (fun i => (C i).inside.X)

def atD (p : (edge C).X × Half) : X C :=
  ⟨p.1.1, (C p.1.1).collar p.1.2 p.2⟩

lemma atD_embedding : Topology.IsOpenEmbedding (atD C) := by
  let s := (edgeS C).pair (↥Half)
  have hs : s.IsOpen := (Decomposition.IsOpen.sigma _).pair _
  let t := wholeS C
  have ht : t.IsOpen := Decomposition.IsOpen.sigma _
  exact hs.openEmbedding (fun i => (ht i).comp (C i).body.collar.emb)
    (s.injective t (fun i => (C i).body.collar.emb.injective) (fun _ _ => rfl))

lemma put_band (U : Set Half) (i : I) (x : (C i).X) :
    (wholeS C).inclusion i x ∈ atD C '' {q | q.2 ∈ U} ↔
      x ∈ (C i).body.collar.map '' {q | q.2 ∈ U} := by
  constructor
  · rintro ⟨⟨⟨j, y⟩, d⟩, hd, e⟩
    obtain rfl : j = i := congrArg Sigma.fst e
    exact ⟨(y, d), hd, (wholeS C).inj _ e⟩
  rintro ⟨⟨y, d⟩, hd, rfl⟩
  exact ⟨(⟨i, y⟩, d), hd, rfl⟩

lemma mem_boundary_iff (i : I) (x : (C i).X) :
    (wholeS C).inclusion i x ∈ range (atD C ∘ zeroSection) ↔
      x ∈ range (C i).body.collar.boundary := by
  constructor
  · rintro ⟨⟨j, y⟩, e⟩
    obtain rfl : j = i := congrArg Sigma.fst e
    exact ⟨y, (wholeS C).inj _ e⟩
  rintro ⟨y, rfl⟩
  exact ⟨⟨i, y⟩, rfl⟩

private lemma closed_congr {Z : Type} [TopologicalSpace Z] {S T : Set Z}
    (hs : IsClosed S) (e : ∀ z, z ∈ S ↔ z ∈ T) : IsClosed T :=
  Set.ext e ▸ hs

def strap : Collar (edge C).X (X C) where
  map := atD C
  emb := atD_embedding C
  closed := (show (wholeS C).IsOpen from Decomposition.IsOpen.sigma _).closedOf _
    (fun i => closed_congr (C i).body.collar.closed (fun x => (mem_boundary_iff C i x).symm))

lemma proper : ClosedSubcollars (atD C) := by
  intro d
  exact (show (wholeS C).IsOpen from Decomposition.IsOpen.sigma _).closedOf _
    (fun i => closed_congr ((C i).cell.proper d)
      (fun x => (put_band C {u | u.val ≤ d.val} i x).symm))

def inner : Patch (X C) (n+1) where
  domain := core C
  f z := ⟨z.1, (C z.1).interiorInclusion z.2⟩
  open_emb :=
    let hs : (coreS C).IsOpen := Decomposition.IsOpen.sigma _
    let ht : (wholeS C).IsOpen := Decomposition.IsOpen.sigma _
    hs.openEmbedding (fun i => (ht i).comp (C i).body.inner.open_emb)
      ((coreS C).injective (wholeS C) (fun i => (C i).body.inner.open_emb.injective)
        (fun _ _ => rfl))

lemma interior_iff_not_boundary (x : X C) :
    x ∈ range (inner C).f ↔ x ∉ range (strap C).boundary := by
  obtain ⟨i, x, rfl⟩ := (wholeS C).cover x
  change _ ↔ (wholeS C).inclusion i x ∉ range (atD C ∘ zeroSection)
  rw [mem_boundary_iff, ← (C i).body.mem_inner_iff]
  constructor
  · rintro ⟨⟨j, z⟩, h⟩
    obtain rfl : j = i := congrArg Sigma.fst h
    exact ⟨z, (wholeS C).inj _ h⟩
  rintro ⟨z, rfl⟩
  exact ⟨⟨i, z⟩, rfl⟩

lemma enters (h) : ((edge C).atlas.prod unitIntervalAtlas).LocalDiffeo (inner C).domain.atlas
    ((inner C).pull (strap C).inside h) := by
  let s := (edgeS C).pair (↥OpenUnit)
  let k := (inner C).pull (strap C).inside h
  refine s.localDiffeo (C := fun i => (C i).bd.prod openUnitInterval)
    (M := (edge C).prod openUnitInterval) (N := (inner C).domain)
    (fun i => SmoothStructure.LocalDiffeo.prod (localDiffeo (fun j => (C j).bd) i) unitIntervalAtlas.id_local) (g := k) ?_
  intro i
  have e : k ∘ s.inclusion i = (coreS C).inclusion i ∘ (C i).body.innerCollar := by
    funext p
    apply (inner C).open_emb.injective
    exact ((inner C).map_pull h (s.inclusion i p)).trans
      (congrArg ((wholeS C).inclusion i) ((C i).body.map_innerCollar p).symm)
  rw [e]
  exact SmoothStructure.LocalDiffeo.comp (C i).body.innerCollar_local
    (localDiffeo (fun j => (C j).body.inner.domain) i)

def body : CollaredManifold (X C) (edge C) where
  collar := strap C
  inner := inner C
  mem_inner_iff := interior_iff_not_boundary C
  collar_local := enters C _

def collaredPiece [Countable I] : CollaredPiece n where
  bd := edge C
  cell := {
    X := X C
    manifold := body C
    proper := proper C
    orientation := orient (fun i => (C i).body.inner.domain) (fun i => (C i).cell.orientation)
  }

def collaredDecomposition [Countable I] : CollaredDecomposition C (collaredPiece C) where
  whole := wholeS C
  boundaryMap := (edgeS C).inclusion
  componentInteriorMap := (coreS C).inclusion
  localDiffeo := localDiffeo (fun i => (C i).bd)
  pos := positive (fun i => (C i).body.inner.domain) (fun i => (C i).cell.orientation)
  collar _ _ _ := rfl
  interior_eq _ _ := rfl

variable [Finite I] (R : I → CompactPiece n)

def compactPiece : CompactPiece n :=
  let M := collaredPiece (fun i => (R i).toCollaredPiece)
  { bd := M.bd
    cell := {
      toRegionOver := M.cell.toRegionOver
      compact := inferInstanceAs (CompactSpace (Σ i, (R i).X))
      orientation := M.cell.orientation
    }
    compact_edge := inferInstanceAs (CompactSpace (Σ i, (R i).bd.X))
  }

def decomposeCompactPieces :
    CollaredDecomposition (fun i => (R i).toCollaredPiece) (compactPiece R).toCollaredPiece :=
  collaredDecomposition _

end

end OAI.Geometry.Manifold.Collars.DisjointUnion
