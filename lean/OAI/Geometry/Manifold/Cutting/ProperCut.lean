import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
A proper cut presents a collared region as two rounded corners. Their closed embeddings cover the
region and meet along the cut.
-/

/-! ## Collared regions for cutting and pasting -/

namespace OAI.Geometry.Manifold.Cutting

open Gluing
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold
open scoped ContDiff
noncomputable section

/-- A positive-dimensional collared region *over a fixed boundary* `K`. -/
structure RegionOver {n : ℕ} (K : OpenManifold n) where
  X : Type
  [top : TopologicalSpace X]
  [hausdorff : T2Space X]
  [secondCountable : SecondCountableTopology X]
  manifold : CollaredManifold X K

attribute [instance] RegionOver.top RegionOver.hausdorff RegionOver.secondCountable
variable {n : ℕ} {K : OpenManifold n}

namespace RegionOver
instance inner_hausdorff (B : RegionOver K) : T2Space B.manifold.inner.domain.X :=
  B.manifold.inner.open_emb.isEmbedding.t2Space
instance inner_secondCountable (B : RegionOver K) : SecondCountableTopology B.manifold.inner.domain.X :=
  B.manifold.inner.open_emb.isEmbedding.isInducing.secondCountableTopology

lemma boundary_hausdorff (B : RegionOver K) : T2Space K.X :=
  B.manifold.collar.isClosedEmbedding_boundary.isEmbedding.t2Space
lemma boundary_secondCountable (B : RegionOver K) : SecondCountableTopology K.X :=
  B.manifold.collar.isClosedEmbedding_boundary.isEmbedding.isInducing.secondCountableTopology
end RegionOver

/-- An `(n+1)`-dimensional collared region. `boundary=∅` allowed. -/
structure Region (n : ℕ) where
  boundary : OpenManifold n
  overBoundary : RegionOver boundary

namespace Region
abbrev X (R : Region n) := R.overBoundary.X
abbrev manifold (R : Region n) : CollaredManifold R.X R.boundary := R.overBoundary.manifold
instance boundary_hausdorff (R : Region n) : T2Space R.boundary.X := R.overBoundary.boundary_hausdorff
instance boundary_secondCountable (R : Region n) : SecondCountableTopology R.boundary.X := R.overBoundary.boundary_secondCountable

/-- Closed manifold as region with empty boundary. No rounding. -/
def ofClosed {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] (A : SmoothStructure X (n+1)) :
    Region n := ⟨OpenManifold.empty n,{X, manifold := CollaredManifold.ofBoundaryless A}⟩
end Region

structure CollaredEquiv {K L : OpenManifold n} (M : RegionOver K) (N : RegionOver L) where
  homeomorph : M.X ≃ₜ N.X
  boundaryMap : K.atlas.Diffeo L.atlas
  preservesGerm : M.manifold.PreservesCollarGerm N.manifold boundaryMap homeomorph

namespace CollaredEquiv
variable {A B D : OpenManifold n} {M : RegionOver A} {N : RegionOver B} {P : RegionOver D}
def refl (M : RegionOver A) : CollaredEquiv M M := ⟨Homeomorph.refl _, Diffeomorph.refl .., (CollaredManifold.PreservesCollar.refl _).preservesGerm⟩
def symm (f : CollaredEquiv M N) : CollaredEquiv N M := ⟨f.homeomorph.symm,f.boundaryMap.symm,f.preservesGerm.symm⟩
def trans (f : CollaredEquiv M N) (g : CollaredEquiv N P) : CollaredEquiv M P where
  homeomorph := f.homeomorph.trans g.homeomorph
  boundaryMap := f.boundaryMap.trans g.boundaryMap
  preservesGerm := by
    refine ⟨?_,f.preservesGerm.innerDiffeo.trans g.preservesGerm.innerDiffeo,?_⟩
    · filter_upwards [f.preservesGerm.map_collar_germ,g.preservesGerm.map_collar_germ] with t u v x
      change g.homeomorph (f.homeomorph _) = P.manifold.collar.map (g.boundaryMap (f.boundaryMap x),t)
      rw [u,v]
    intro x
    change P.manifold.inner.f (g.preservesGerm.innerDiffeo (f.preservesGerm.innerDiffeo x)) = g.homeomorph (f.homeomorph _)
    rw [g.preservesGerm.map_innerDiffeo, f.preservesGerm.map_innerDiffeo]

lemma map_boundary (f : CollaredEquiv M N) (x) : f.homeomorph (M.manifold.collar.boundary x) = N.manifold.collar.boundary (f.boundaryMap x) := f.preservesGerm.map_boundary x
end CollaredEquiv

/-- A region W displayed as a cornered region with specified red and blue faces and their shared
boundary, after genuine bend-rounding to a region and allowing a diffeomorphism that
preserves boundary collar germs onto W. -/
structure RoundedCorner (W : Region (n+1)) {K : OpenManifold n} (red blue : RegionOver K) [CompactSpace K.X] where
  M : Type
  [top : TopologicalSpace M]
  [hausdorff : T2Space M]
  [secondCountable : SecondCountableTopology M]
  corner : Corner M red.manifold blue.manifold
  boundary : OpenManifold (n+1)
  gluing : CollarGluing red.manifold.collar blue.manifold.collar boundary.X
  smooth : gluing.Smooth boundary.atlas
  rounding : Rounding.CornerMap
  roundedEquiv : CollaredEquiv {X:= M, manifold := gluing.roundCorner rounding corner boundary.atlas smooth} W.overBoundary

attribute [instance] RoundedCorner.top RoundedCorner.hausdorff RoundedCorner.secondCountable

structure ProperCut {n : ℕ} (A B W : Region (n+1)) {K : OpenManifold n} [CompactSpace K.X]
    (red blueA blueB : RegionOver K) where
  left : RoundedCorner A red blueA
  right : RoundedCorner B red blueB
  M : Type
  [topM : TopologicalSpace M]
  [hausdorff : T2Space M]
  [secondCountable : SecondCountableTopology M]
  Z : Type
  [topZ : TopologicalSpace Z]
  gluing : CornerGluing left.corner.toCornerCollars right.corner.toCornerCollars M Z
  gluedEquiv : CollaredEquiv {X:=M, manifold:=gluing.gluedManifold} W.overBoundary

attribute [instance] ProperCut.topM ProperCut.topZ ProperCut.hausdorff ProperCut.secondCountable

structure ClosedCut {K : OpenManifold n} (A B : RegionOver K) (X : OpenManifold (n+1)) where
  gluing : CollarGluing A.manifold.collar B.manifold.collar X.X
  smooth : gluing.Smooth X.atlas

end

end OAI.Geometry.Manifold.Cutting

/-! ## `ProperCut` gives an actual bicollar and proper binary decomposition of W -/

namespace OAI.Geometry.Manifold.Cutting

open Gluing
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {K L : OpenManifold n}

lemma CollaredEquiv.mem_boundary_iff {M : RegionOver K} {N : RegionOver L} (e : CollaredEquiv M N) (x : M.X) :
    e.homeomorph x ∈ range N.manifold.collar.boundary ↔ x ∈ range M.manifold.collar.boundary := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨e.boundaryMap.symm w,e.homeomorph.injective (by rw [e.map_boundary,Diffeomorph.apply_symm_apply,h])⟩
  rintro ⟨x,rfl⟩
  exact ⟨_, (e.map_boundary x).symm⟩

namespace ProperCut
variable {A B W : Region (n+1)} {R L P : RegionOver K} [CompactSpace K.X]
  (f : ProperCut A B W R L P)

/-- Inclusion of the two cornered inputs. -/
abbrev i : f.left.M → W.X := f.gluedEquiv.homeomorph ∘ f.gluing.i
abbrev j : f.right.M → W.X := f.gluedEquiv.homeomorph ∘ f.gluing.j

def sides : CollarGluing f.left.corner.red f.right.corner.red W.X where
  i := f.i
  j := f.j
  pushout := by
    refine ⟨f.gluedEquiv.homeomorph.isClosedEmbedding.comp f.gluing.pushout.closed_left,
      f.gluedEquiv.homeomorph.isClosedEmbedding.comp f.gluing.pushout.closed_right,?_,?_⟩
    · intro u v; exact f.gluedEquiv.homeomorph.injective.eq_iff.trans (f.gluing.pushout.eq_iff u v)
    intro x
    obtain ⟨x,rfl⟩ := f.gluedEquiv.homeomorph.surjective x
    rcases f.gluing.pushout.onto x with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact Or.inl ⟨_,rfl⟩
    exact Or.inr ⟨_,rfl⟩

def seamGluing : CollarGluing f.left.corner.red f.right.corner.red f.M := ⟨_,_,f.gluing.pushout⟩
def boundaryGluing : CollarGluing L.manifold.collar P.manifold.collar f.Z := ⟨_,_,f.gluing.boundaryPushout⟩

abbrev collar := f.sides.tube
lemma isOpenEmbedding_collar : IsOpenEmbedding f.collar := CollarGluing.isOpenEmbedding_tube _
lemma collar_eq (x : R.X) (t) : f.collar (x,t) = f.gluedEquiv.homeomorph (f.seamGluing.tube (x,t)) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact (f.sides.tube_pos ..).trans (congrArg f.gluedEquiv.homeomorph (f.seamGluing.tube_pos x t).symm)
  exact (f.sides.tube_neg ..).trans (congrArg f.gluedEquiv.homeomorph (f.seamGluing.tube_neg x t).symm)

lemma collar_mem_boundary (x : R.X) (t) : f.collar (x,t) ∈ range W.manifold.collar.boundary ↔ x ∈ range R.manifold.collar.boundary := by
  rw [f.collar_eq, show f.gluedEquiv.homeomorph _ ∈ range W.manifold.collar.boundary ↔ _ from f.gluedEquiv.mem_boundary_iff _]
  change f.seamGluing.tube (x,t) ∈ (range f.gluing.boundary.boundary) ↔ _
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [f.seamGluing.tube_pos]
    change f.gluing.j _ ∈ range (f.gluing.collarMap ∘ zeroSection) ↔ _
    exact (Set.ext_iff.mp f.gluing.preimage_right_boundary (f.right.corner.red.map _)).trans (f.right.corner.mem_blue_iff _ t)
  rw [f.seamGluing.tube_neg]
  change f.gluing.i _ ∈ range (f.gluing.collarMap ∘ zeroSection) ↔ _
  exact (Set.ext_iff.mp f.gluing.preimage_left_boundary _).trans (f.left.corner.mem_blue_iff _ t)

/-- Over the corner joint this is an extra transverse product coordinate on the W boundary. -/
abbrev boundaryCollar (z : K.X × Band) := f.gluedEquiv.boundaryMap (f.boundaryGluing.tube z)

lemma smooth_boundaryGluing : f.boundaryGluing.Smooth f.gluing.boundaryManifold.atlas := CollarGluing.smooth_gluedAtlas _

lemma collar_product_germ : ∀ᶠ t : Half in 𝓝 0,
    ∀ x u, W.manifold.collar.map (f.boundaryCollar (x,u),t) = f.collar (R.manifold.collar.map (x,t),u) := by
  filter_upwards [f.gluedEquiv.preservesGerm.map_collar_germ] with t ht x u
  change W.manifold.collar.map (f.gluedEquiv.boundaryMap (f.boundaryGluing.tube (x,u)),t) = f.sides.tube _
  rw [← ht (f.boundaryGluing.tube (x,u))]
  exact (congrArg f.gluedEquiv.homeomorph (f.gluing.overlap x u t)).trans (f.collar_eq _ _).symm

-- Smooth in W inner.
def collarInterior (z : R.manifold.inner.domain.X × Band) : W.manifold.inner.domain.X :=
  f.gluedEquiv.preservesGerm.innerDiffeo (f.gluing.seamPatch.f z)
lemma collarInterior_local : (R.manifold.inner.domain.atlas.prod bandAtlas).LocalDiffeo W.manifold.inner.domain.atlas f.collarInterior :=
  SmoothStructure.LocalDiffeo.comp f.gluing.seamAtlas.local_middle f.gluedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
lemma map_collarInterior (x u) : W.manifold.inner.f (f.collarInterior (x,u)) = f.collar (R.manifold.inner.f x,u) := by
  exact (f.gluedEquiv.preservesGerm.map_innerDiffeo _).trans (f.collar_eq _ u).symm

-- Inclusions of the A,B regions.
def embedLeft : A.X → W.X := f.i ∘ f.left.roundedEquiv.homeomorph.symm
def embedRight : B.X → W.X := f.j ∘ f.right.roundedEquiv.homeomorph.symm
lemma closed_left : IsClosedEmbedding f.embedLeft := f.sides.pushout.closed_left.comp f.left.roundedEquiv.homeomorph.symm.isClosedEmbedding
lemma closed_right : IsClosedEmbedding f.embedRight := f.sides.pushout.closed_right.comp f.right.roundedEquiv.homeomorph.symm.isClosedEmbedding
lemma cover (x : W.X) : x ∈ range f.embedLeft ∨ x ∈ range f.embedRight := by
  rcases f.sides.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact Or.inl ⟨f.left.roundedEquiv.homeomorph x,by change f.i _ = _; rw [Homeomorph.symm_apply_apply]; rfl⟩
  exact Or.inr ⟨f.right.roundedEquiv.homeomorph x,by change f.j _ = _; rw [Homeomorph.symm_apply_apply]; rfl⟩

lemma intersection : range f.embedLeft ∩ range f.embedRight = range (fun x : R.X => f.collar (x,0)) := by
  ext y; constructor
  · rintro ⟨⟨x,rfl⟩,⟨z,h⟩⟩
    obtain ⟨w,s,-⟩ := (f.sides.pushout.eq_iff (f.left.roundedEquiv.homeomorph.symm x) _).1 h.symm
    exact ⟨w,(f.sides.tube_zero w).trans (congrArg f.i s)⟩
  rintro ⟨t,rfl⟩
  refine ⟨⟨f.left.roundedEquiv.homeomorph (f.left.corner.red.boundary t),?_⟩,⟨f.right.roundedEquiv.homeomorph (f.right.corner.red.boundary t),?_⟩⟩
  · dsimp only [embedLeft, Function.comp_apply]; rw [Homeomorph.symm_apply_apply]; exact (f.sides.tube_zero t).symm
  dsimp only [embedRight, Function.comp_apply]; rw [Homeomorph.symm_apply_apply]; exact (f.sides.tube_pos t 0).symm

-- Inclusions smooth/local at interiors.
def innerLeft : A.manifold.inner.domain.X → W.manifold.inner.domain.X := f.gluedEquiv.preservesGerm.innerDiffeo ∘
  f.gluing.leftPatch.f ∘ f.left.roundedEquiv.preservesGerm.symm.innerDiffeo
lemma local_innerLeft : A.manifold.inner.domain.atlas.LocalDiffeo W.manifold.inner.domain.atlas f.innerLeft :=
 SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp f.left.roundedEquiv.preservesGerm.symm.innerDiffeo.isLocalDiffeomorph
   f.gluing.seamAtlas.local_left) f.gluedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
lemma map_innerLeft (x) : W.manifold.inner.f (f.innerLeft x) = f.embedLeft (A.manifold.inner.f x) := by
 change W.manifold.inner.f (f.gluedEquiv.preservesGerm.innerDiffeo _) = _
 rw [f.gluedEquiv.preservesGerm.map_innerDiffeo]
 exact congrArg (f.gluedEquiv.homeomorph ∘ f.gluing.i) (f.left.roundedEquiv.preservesGerm.symm.map_innerDiffeo x)

def innerRight : B.manifold.inner.domain.X → W.manifold.inner.domain.X := f.gluedEquiv.preservesGerm.innerDiffeo ∘
  f.gluing.rightPatch.f ∘ f.right.roundedEquiv.preservesGerm.symm.innerDiffeo
lemma local_innerRight : B.manifold.inner.domain.atlas.LocalDiffeo W.manifold.inner.domain.atlas f.innerRight :=
 SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp f.right.roundedEquiv.preservesGerm.symm.innerDiffeo.isLocalDiffeomorph
   f.gluing.seamAtlas.local_right) f.gluedEquiv.preservesGerm.innerDiffeo.isLocalDiffeomorph
lemma map_innerRight (x) : W.manifold.inner.f (f.innerRight x) = f.embedRight (B.manifold.inner.f x) := by
 change W.manifold.inner.f (f.gluedEquiv.preservesGerm.innerDiffeo _) = _
 rw [f.gluedEquiv.preservesGerm.map_innerDiffeo]
 exact congrArg (f.gluedEquiv.homeomorph ∘ f.gluing.j) (f.right.roundedEquiv.preservesGerm.symm.map_innerDiffeo x)

end ProperCut
end

end OAI.Geometry.Manifold.Cutting

namespace OAI.Geometry.Manifold.Cutting

noncomputable section

open Set Filter Function TopologicalSpace _root_.Topology _root_.Manifold
open scoped ContDiff
open Gluing

namespace ProperCut
variable {n : ℕ} {K : OpenManifold n} {R L P : RegionOver K} [CompactSpace K.X]
variable {A B W : Region (n+1)} (f : ProperCut A B W R L P)

abbrev leftSeam (x : R.X) : A.X := f.left.roundedEquiv.homeomorph (f.left.corner.red.boundary x)
abbrev rightSeam (x : R.X) : B.X := f.right.roundedEquiv.homeomorph (f.right.corner.red.boundary x)
lemma embedLeft_apply (a : f.left.M) : f.embedLeft (f.left.roundedEquiv.homeomorph a)=f.i a := by
 dsimp [embedLeft]; rw [Homeomorph.symm_apply_apply]
lemma embedRight_apply (a : f.right.M) : f.embedRight (f.right.roundedEquiv.homeomorph a)=f.j a := by
 dsimp [embedRight]; rw [Homeomorph.symm_apply_apply]
abbrev seam := range (fun x : R.X => f.collar (x,0))
lemma embedLeft_seam (x:R.X) : f.embedLeft (leftSeam f x)=f.collar (x,0) :=
 (f.embedLeft_apply _).trans (f.sides.tube_zero x).symm
lemma embedRight_seam (x:R.X) : f.embedRight (rightSeam f x)=f.collar (x,0) :=
 (f.embedRight_apply _).trans (f.sides.tube_pos x 0).symm
@[simp]
lemma left_mem_seam (a) : f.embedLeft a ∈ seam f ↔ a∈ range (leftSeam f):= by
 constructor
 · rintro ⟨x,q⟩; exact ⟨x,f.closed_left.injective ((embedLeft_seam f x).trans q)⟩
 rintro ⟨x,rfl⟩; exact ⟨x,(embedLeft_seam f x).symm⟩
@[simp]
lemma right_mem_seam (a) : f.embedRight a ∈ seam f ↔ a∈ range (rightSeam f):= by
 constructor
 · rintro ⟨x,q⟩; exact ⟨x,f.closed_right.injective ((embedRight_seam f x).trans q)⟩
 rintro ⟨x,rfl⟩; exact ⟨x,(embedRight_seam f x).symm⟩
lemma left_mem_boundary (a : A.X) : a∈range A.manifold.collar.boundary ↔ f.embedLeft a∈ range W.manifold.collar.boundary ∨ f.embedLeft a∈ seam f := by
 obtain ⟨a,rfl⟩:=f.left.roundedEquiv.homeomorph.surjective a
 have v : f.embedLeft (f.left.roundedEquiv.homeomorph a)∈ range W.manifold.collar.boundary ↔ a∈ range f.left.corner.blue.boundary := by
   rw [f.embedLeft_apply a]
   change f.gluedEquiv.homeomorph (f.gluing.i a) ∈ range W.manifold.collar.boundary ↔ _
   rw [f.gluedEquiv.mem_boundary_iff]
   exact (Set.ext_iff.mp f.gluing.preimage_left_boundary a)
 have q : f.left.roundedEquiv.homeomorph a ∈ range (leftSeam f) ↔ a∈range f.left.corner.red.boundary :=
   ⟨fun ⟨x,h⟩=> ⟨x,f.left.roundedEquiv.homeomorph.injective h⟩,fun ⟨x,h⟩=>⟨x,congrArg f.left.roundedEquiv.homeomorph h⟩⟩
 rw [v,left_mem_seam,q,f.left.roundedEquiv.mem_boundary_iff]
 rw [show (range ((f.left.gluing.roundCorner f.left.rounding f.left.corner f.left.boundary.atlas f.left.smooth).collar.boundary)) =
             f.left.corner.toCornerCollars.faces from f.left.gluing.range_boundary_rounding f.left.rounding f.left.corner]
 exact or_comm
lemma right_mem_boundary (a : B.X) : a∈range B.manifold.collar.boundary ↔ f.embedRight a∈ range W.manifold.collar.boundary ∨ f.embedRight a∈ seam f := by
 obtain ⟨a,rfl⟩:=f.right.roundedEquiv.homeomorph.surjective a
 have v : f.embedRight (f.right.roundedEquiv.homeomorph a)∈ range W.manifold.collar.boundary ↔ a∈ range f.right.corner.blue.boundary := by
   rw [f.embedRight_apply a]
   change f.gluedEquiv.homeomorph (f.gluing.j a) ∈ range W.manifold.collar.boundary ↔ _
   rw [f.gluedEquiv.mem_boundary_iff]
   exact (Set.ext_iff.mp f.gluing.preimage_right_boundary a)
 have q : f.right.roundedEquiv.homeomorph a ∈ range (rightSeam f) ↔ a∈range f.right.corner.red.boundary :=
   ⟨fun ⟨x,h⟩=> ⟨x,f.right.roundedEquiv.homeomorph.injective h⟩,fun ⟨x,h⟩=>⟨x,congrArg f.right.roundedEquiv.homeomorph h⟩⟩
 rw [v,right_mem_seam,q,f.right.roundedEquiv.mem_boundary_iff]
 rw [show (range ((f.right.gluing.roundCorner f.right.rounding f.right.corner f.right.boundary.atlas f.right.smooth).collar.boundary)) =
             f.right.corner.toCornerCollars.faces from f.right.gluing.range_boundary_rounding f.right.rounding f.right.corner]
 exact or_comm
@[simp]
lemma left_mem_inner (a : A.X) : a∈ range A.manifold.inner.f ↔ f.embedLeft a ∈ range W.manifold.inner.f ∧ f.embedLeft a ∉ range f.embedRight := by
 rw [A.manifold.mem_inner_iff,W.manifold.mem_inner_iff, left_mem_boundary f,not_or,seam,← f.intersection]

 simp [mem_inter_iff]

@[simp]
lemma right_mem_inner (a : B.X) : a∈ range B.manifold.inner.f ↔ f.embedRight a ∈ range W.manifold.inner.f ∧ f.embedRight a ∉ range f.embedLeft := by
 rw [B.manifold.mem_inner_iff,W.manifold.mem_inner_iff, right_mem_boundary f,not_or,seam,← f.intersection]; simp

end ProperCut

end

end OAI.Geometry.Manifold.Cutting
