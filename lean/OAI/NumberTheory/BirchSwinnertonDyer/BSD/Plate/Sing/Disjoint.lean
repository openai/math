module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGProducts
public import Mathlib.Topology.Connected.PathConnected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Disjoint unions. The cohomology assertions work more generally
for partitions by path-saturated subspaces.
-/

open Topology

variable {ι X : Type} {M : Type} [AddCommGroup M] {n : ℤ}

namespace Shape

/-- Patch cochains by a rule depending on the initial vertex. -/
theorem patch {S : Shape X} (a : ι → S.raw M)
    (ha : ∀ i, (S.raw M).Deg n (a i)) (p : X → ι) :
    ∃ b : S.raw M, (S.raw M).Deg n b ∧
      ∀ k (c : S.Cube k), b c.gen = a (p (c 0)) c.gen := by
  let f : S.ch →+ M := chainLift fun k c => a (p (c 0)) c.gen
  refine ⟨DG.dual.cut n f,DG.dual.cut_deg ..,fun k c => ?_⟩
  have e : f c.gen = a (p (c 0)) c.gen := by
    unfold f
    rw [chainLift_gen]
    intro h
    simp [c.gen_zero h]
  rw [DG.dual.cut_apply,← (ha _).dual_part c.gen]
  rw [c.part_gen]
  split
  · exact e
  · simp

end Shape

variable [TopologicalSpace X] {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]

/-- A partition into path-saturated subsets. -/
structure PathPartition (f : ∀ i, Y i → X) : Prop where
  emb : ∀ i, IsEmbedding (f i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))
  cover : ⋃ i, Set.range (f i) = Set.univ
  sat : ∀ i x y, x ∈ Set.range (f i) → Joined x y → y ∈ Set.range (f i)

theorem mem_clopen_of_joined {U : Set X} (h : IsClopen U) {x y : X}
    (hx : x ∈ U) (j : Joined x y) : y ∈ U := by
  obtain ⟨p⟩ := j
  exact (isPreconnected_range p.continuous).subset_isClopen h
    ⟨x,⟨_,p.source⟩,hx⟩ ⟨_,p.target⟩

namespace PathPartition

theorem of_open {f : ∀ i, Y i → X} (op : ∀ i, IsOpenEmbedding (f i))
    (dis : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j)))
    (cov : ⋃ i, Set.range (f i) = Set.univ) : PathPartition f := by
  refine ⟨fun i => (op i).isEmbedding, dis, cov, fun i _ _ => mem_clopen_of_joined ?_⟩
  have closed : IsClosed (Set.range (f i)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (show x ∈ _ from cov ▸ Set.mem_univ x)
    have ne : j ≠ i := by rintro rfl; exact hx hj
    exact ⟨_,(dis ne).subset_compl_right,
      (op j).isOpen_range,hj⟩
  exact ⟨closed,(op i).isOpen_range⟩

variable {f : ∀ i, Y i → X} (h : PathPartition f)
include h

theorem continuous (i) : Continuous (f i) := (h.emb i).continuous

theorem cover' (x : X) : ∃ i, x ∈ Set.range (f i) :=
  Set.mem_iUnion.mp (by rw [h.cover]; trivial)

private abbrev r (i) : (Raw X M).Hom (Raw (Y i) M) :=
  Shape.rPull (space_map (h.continuous i)) M

private theorem r_ext (a b : Raw X M) (e : ∀ i, h.r i a = h.r i b) : a = b := by
  refine Shape.raw_ext fun k c => ?_
  obtain ⟨i,hi⟩ := h.cover' (c 0)
  have hc : Set.range c ⊆ Set.range (f i) := by
    rintro _ ⟨z,rfl⟩
    let p : Path (0 : Box k) z := {
      toFun := fun t j => t * z j
      continuous_toFun := by
        apply continuous_pi; intro
        exact continuous_induced_rng.mpr (continuous_subtype_val.mul continuous_const)
      source' := by ext; simp
      target' := by ext; simp
    }
    exact h.sat i _ _ hi ⟨p.map c.good⟩
  obtain ⟨d,rfl⟩ := (Shape.space_reflects (h.emb i).isInducing).lift
    (space_map (h.continuous i)) c hc
  rw [← Shape.mapCh_gen]
  exact DFunLike.congr_fun (e i) _

private theorem r_lift (a : ∀ i, Raw (Y i) M) (ha : ∀ i, (Raw (Y i) M).Deg n (a i)) :
    ∃ b, ∀ i, h.r i b = a i := by
  choose p hp using h.cover'
  have epi i z : p (f i z) = i := by
    by_contra ne
    exact Set.disjoint_left.mp (h.disjoint ne) (hp _) ⟨_,rfl⟩
  choose a' ha' using fun i =>
    Shape.rPull_surjective (space_map (h.continuous i)) M (h.emb i).injective (a i)
  obtain ⟨b,_,hb⟩ := Shape.patch (fun i => (Raw X M).part n (a' i))
    (fun i => DG.deg_part ..) p
  refine ⟨b, fun i => ?_⟩
  rw [← (ha i).eq, ← ha' i,DG.Hom.part_apply₀]
  refine Shape.raw_ext fun k c => ?_
  rw [Shape.rPull_apply,Shape.rPull_apply,Shape.mapCh_gen,hb]
  have : p (c.map (space_map (h.continuous i)) 0) = i := epi _ _
  rw [this]

/-- Cohomology detected on pieces. -/
theorem b_ext (x y : Betti X M)
    (e : ∀ i, bPull (h.continuous i) M x = bPull (h.continuous i) M y) : x = y := by
  rw [← sub_eq_zero]
  refine DG.part_ext fun k => ?_
  obtain ⟨a,ha,da,ea⟩ := exists_bQ_cl_deg ((Betti X M).deg_part k (x-y))
  have bd i : (Raw (Y i) M).Boundary (h.r i a) := by
    have h' := congrArg (bPull (h.continuous i) M) ea
    rw [bPull_bQ,DG.Hom.H_cl,← DG.Hom.part_apply₀,map_sub,e,sub_self,map_zero,
      ← map_zero (bQ _ _)] at h'
    exact (DG.cl_eq_zero _).mp ((bQ_bijective ..).injective h')
  choose b hb using bd
  obtain ⟨c,hc⟩ := h.r_lift (fun i => (Raw (Y i) M).part (k-1) (b i)) (fun _ => DG.deg_part ..)
  have bd' : (Raw X M).Boundary a := by
    refine ⟨c,h.r_ext _ _ fun i => ?_⟩
    rw [← DG.Hom.d_apply₀,hc,DG.d_part,hb,sub_add_cancel,DG.Hom.part_apply₀,da.eq]
  rw [← ea, (DG.cl_eq_zero _).mpr bd',map_zero,map_zero]

theorem b_lift (x : ∀ i, Betti (Y i) M)
    (hx : DG.Joint _ x) :
    ∃ y, ∀ i, bPull (h.continuous i) M y = x i := by
  refine hx.of_deg (fun x => ∃ y, ∀ i, bPull (h.continuous i) M y = x i) ?_ ?_
  · intro k x hh
    choose a ha da ea using fun i => exists_bQ_cl_deg (hh i)
    obtain ⟨b,hb⟩ := h.r_lift a da
    have cb : (Raw X M).Cycle b := h.r_ext _ _ fun i => by
      rw [← DG.Hom.d_apply₀,hb,map_zero,(ha i).eq]
    refine ⟨bQ X M ((Raw X M).cl b cb), fun i => ?_⟩
    rw [bPull_bQ,DG.Hom.H_cl,← ea i]
    exact congrArg _ (DG.cl_congr (hb i))
  · rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨y+z, fun i => by rw [map_add,hy,hz]; rfl⟩

theorem b_bijective :
    Function.Bijective (DG.prodAll.lift (fun i => bPull (h.continuous i) M)) := by
  refine ⟨fun _ _ e => h.b_ext _ _ (DFunLike.congr_fun e), fun x => ?_⟩
  obtain ⟨y,hy⟩ := h.b_lift x x.property
  exact ⟨y,DG.prodAll.ext hy⟩

theorem b_bijective_finite [Finite ι] :
    Function.Bijective (fun x i => bPull (h.continuous i) M x) := by
  refine ⟨fun _ _ e => h.b_ext _ _ (congrFun e), fun x => ?_⟩
  obtain ⟨y,hy⟩ := h.b_lift x (DG.joint_finite x)
  exact ⟨y,funext hy⟩

end PathPartition

/-- Detection componentwise. -/
theorem b_ext_pathComponent (a b : Betti X M)
    (h : ∀ x : X, bRes (pathComponent x) M a = bRes (pathComponent x) M b) :
    a = b := by
  let I := Set.range (pathComponent (X := X))
  let f (i : I) := Subtype.val (p := fun x => x ∈ (i : Set X))
  have r i : Set.range (f i) = (i : Set X) := Subtype.range_val
  have pp : PathPartition f := by
    refine ⟨fun _ => IsEmbedding.subtypeVal, ?_, ?_, ?_⟩
    · intro i j ne
      rw [r,r]
      refine Set.disjoint_left.mpr fun z zi zj => ne ?_
      rcases i with ⟨_,x,rfl⟩
      rcases j with ⟨_,y,rfl⟩
      have xy : Joined x y := Joined.trans zi (Joined.symm zj)
      exact Subtype.ext (Set.ext fun w => ⟨fun h => xy.symm.trans h, fun h => xy.trans h⟩)
    · rw [Set.eq_univ_iff_forall]
      intro x
      refine Set.mem_iUnion.mpr ⟨⟨_,x,rfl⟩, ?_⟩
      rw [r]; exact mem_pathComponent_self x
    · intro i x y
      rw [r]
      rcases i with ⟨_,z,rfl⟩
      exact fun h j => Joined.trans h j
  refine pp.b_ext a b ?_
  rintro ⟨_,x,rfl⟩
  exact h x

theorem bPull_ext {f : ∀ i, Y i → X} (hf : ∀ i, IsInducing (f i))
    (cov : ∀ x, ∃ i, pathComponent x ⊆ Set.range (f i))
    (a b : Betti X M)
    (e : ∀ i, bPull (hf i).continuous M a = bPull (hf i).continuous M b) :
    a = b := by
  refine b_ext_pathComponent a b fun x => ?_
  obtain ⟨i,hi⟩ := cov x
  choose g hg using fun y : pathComponent x => hi y.property
  have cg : Continuous g := (hf i).continuous_iff.mpr (by
    rw [show f i ∘ g = Subtype.val from funext hg]; exact continuous_subtype_val)
  have h := congrArg (bPull cg M) (e i)
  rw [bPull_bPull,bPull_bPull,bPull_congr ((hf i).continuous.comp cg)
    continuous_subtype_val M hg] at h
  exact h

theorem bPull_ext_clopen {f : ∀ i, Y i → X} (hf : ∀ i, IsEmbedding (f i))
    (clop : ∀ i, IsClopen (Set.range (f i))) (cov : ⋃ i, Set.range (f i) = Set.univ)
    (a b : Betti X M)
    (e : ∀ i, bPull (hf i).continuous M a = bPull (hf i).continuous M b) :
    a = b := by
  refine bPull_ext (fun i => (hf i).isInducing) (fun x => ?_) a b e
  have hx : x ∈ ⋃ i, Set.range (f i) := by rw [cov]; trivial
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i,fun _ j => mem_clopen_of_joined (clop i) hi j⟩

theorem bRes_ext_clopen (U : ι → Set X) (clop : ∀ i, IsClopen (U i)) (cov : ⋃ i, U i = Set.univ)
    (a b : Betti X M)
    (e : ∀ i, bRes (U i) M a = bRes (U i) M b) :
    a = b :=
  bPull_ext_clopen (fun _ => IsEmbedding.subtypeVal) (fun i => by simpa using clop i)
    (by simpa using cov) a b e

theorem PathPartition.of_open_sets (U : ι → Set X)
    (op : ∀ i, IsOpen (U i))
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (cov : ⋃ i, U i = Set.univ) :
    PathPartition (fun i => (Subtype.val : (U i) → X)) :=
  .of_open (fun i => (op i).isOpenEmbedding_subtypeVal)
    (by simpa using dis) (by simpa using cov)

theorem bRes_bijective_disjoint [Finite ι] (U : ι → Set X)
    (op : ∀ i, IsOpen (U i))
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (cov : ⋃ i, U i = Set.univ) (M : Type) [AddCommGroup M] :
    Function.Bijective (fun a i => bRes (U i) M a) :=
  (PathPartition.of_open_sets U op dis cov).b_bijective_finite

section
variable (f : ∀ i, Y i → X) (op : ∀ i, IsOpenEmbedding (f i))
variable (cov : ⋃ i, Set.range (f i) = Set.univ)
include cov

theorem pull_ext (a b : Co X M)
    (e : ∀ i, pull (op i).continuous M a = pull (op i).continuous M b) :
    a = b := by
  rw [← sub_eq_zero, ← forall_zeroNear]
  intro x
  have : x ∈ ⋃ i, Set.range (f i) := by rw [cov]; trivial
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp this
  obtain ⟨y,rfl⟩ := hi
  rw [← zeroNear_pull (op i),map_sub,e,sub_self]
  exact .zero

theorem pull_bijective_disjoint
    (dis : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    Function.Bijective (DG.prodAll.lift (fun i => pull (op i).continuous M)) := by
  refine ⟨fun _ _ e => pull_ext f op cov _ _ (DFunLike.congr_fun e), fun x => ?_⟩
  obtain ⟨a,rfl⟩ := DG.prodAll.map_surjective (fun i => q_surjective (Y i) M) x
  have pp := PathPartition.of_open op dis cov
  have hx : ∃ b, ∀ i, pp.r i b = a i := by
    refine (DG.prodAll.joint a).of_deg (fun z => ∃ b, ∀ i, pp.r i b = z i)
      (fun _ => pp.r_lift) ?_
    rintro _ _ ⟨b,hb⟩ ⟨c,hc⟩
    exact ⟨b+c, fun i => by rw [map_add,hb,hc]; rfl⟩
  obtain ⟨b,hb⟩ := hx
  refine ⟨q X M b, DG.prodAll.ext fun i => ?_⟩
  rw [DG.prodAll.lift_apply,pull_q,DG.prodAll.map_apply,← hb i]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
