import OAI.Geometry.Manifold.RadialOrientation
import OAI.Geometry.Skein.DiskDensity.Contraction
import OAI.Geometry.Skein.DiskDensity.DiskFamilies

/-!
Local disk charts and regular height cuts give refinements of admissible layouts.
-/

/-! Positive local disks with controlled boundaries. -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open Metric Manifold.TangentOrientation

variable {n : ℕ}

lemma positive_chart [NeZero n] (Y : Manifold.Collars.OrientedManifold n) (y : Y.X) :
    ∃ f : Skein.Euclidean n → Y.X, f 0 = y ∧ Manifold.Orientation.PreservesOrientationAt
      (Manifold.Collars.euclidean n).orientation Y.orientation f (0 : Skein.Euclidean n) := by
  let o : Orientation ℝ Y.atlas.E (Fin n) := Y.orientation.field y
  let b := o.someBasis ((Fintype.card_fin n).trans Y.atlas.dim.symm)
  let c := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L := (b.equiv c (.refl _)).toContinuousLinearEquiv
  have m : b.map L.toLinearEquiv = c := by
    ext1 i
    rw [Module.Basis.map_apply]
    exact b.equiv_apply i c (.refl _)
  obtain ⟨f, h, z, hf⟩ :=
    realize_d y (TangleCategory.Euclidean n).atlas.dim 0 L.toContinuousLinearMap
  have g : LocalDiffeoAt Y.toOpenManifold (TangleCategory.Euclidean n) f y :=
    h.localDiffeoAt (hf.symm ▸ L.bijective)
  have t :
      Manifold.Orientation.PreservesOrientationAt Y.orientation
        (Manifold.Collars.euclidean n).orientation f y := by
    refine ⟨g, ?_⟩
    have d : AtlasOrientation.derivativeEquiv g = L :=
      DFunLike.ext _ _ fun v => DFunLike.congr_fun hf v
    erw [AtlasOrientation.PreservesAt, d]
    change map L n o = c.orientation
    rw [← show b.orientation = o from o.someBasis_orientation _,
        Manifold.Orientation.RightFirst.shift_basis, m]
  rw [← z]
  exact ⟨g.inv, g.left.self_of_nhds, t.of_comp_right
    (((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ g.left.symm)⟩

lemma eu_scale_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean n).orientation
      (Manifold.Collars.euclidean n).orientation (fun x : Skein.Euclidean n => r • x) := by
  let L := r • ContinuousLinearMap.id ℝ (Skein.Euclidean n)
  have d : 0 < L.det := by
    change 0 < LinearMap.det (r • LinearMap.id (M := Skein.Euclidean n))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity
  have g := Manifold.Orientation.positive_axis_signed (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    L rfl d.ne'
  rw [Manifold.Orientation.withSign, ite_eq_left d] at g
  exact g

lemma openDisk_scale_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Manifold.Orientation.PreservesOrientation (Manifold.Collars.openDisk n).orientation
      (Manifold.Collars.euclidean n).orientation
      (fun x => r • (show Skein.Euclidean n from x.val)) :=
  (Manifold.Orientation.positive_pullOrientation (A := (Manifold.Collars.openDisk n).toOpenManifold)
    (SmoothStructure.localDiffeoAt_inclusion (A := (Manifold.Collars.euclidean n).atlas) _) (Manifold.Collars.euclidean n).orientation).comp (eu_scale_pos n hr)

lemma local_disk [NeZero n] {Y : Manifold.Collars.OrientedManifold n} {y : Y.X}
    {U S : Set Y.X} (hu : U ∈ 𝓝 y) (hs : S.Countable) :
    ∃ a : Manifold.Collars.OrientedEmbedding (Manifold.Collars.openDisk n) Y, y ∈ range a.f ∧
      ∃ K, IsCompact K ∧ range a.f ⊆ K ∧ K ⊆ U ∧ S ∩ K ⊆ range a.f := by
  obtain ⟨f, rfl, h⟩ := positive_chart Y y
  have g :
      LocalDiffeoAt (TangleCategory.Euclidean n) Y.toOpenManifold f (0 : Skein.Euclidean n) :=
        h.regular
  obtain ⟨d, hd, k⟩ := nhds_basis_closedBall (x := (0 : Skein.Euclidean n)) |>.mem_iff.mp
    (g.left.and (h.eventually.and (g.continuous.tendsto.eventually hu)))
  let inv : Y.X → Skein.Euclidean n := g.inv
  obtain ⟨r, ⟨hr, hr'⟩, miss⟩ :=
    ((hs.image (fun z => dist (inv z) 0)).dense_compl ℝ).inter_open_nonempty
    (Ioo 0 d) isOpen_Ioo (nonempty_Ioo.mpr hd)
  let i (x : (Manifold.Collars.openDisk n).X) : Skein.Euclidean n :=
    r • (show Skein.Euclidean n from x.val)
  have range_i : range i = ball 0 r := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      let z : Skein.Euclidean n := x.val
      change r • z ∈ ball (0 : Skein.Euclidean n) r
      have hx : z ∈ ball (0 : Skein.Euclidean n) 1 := x.prop
      rw [mem_ball, dist_zero_right] at hx
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hx hr).trans_eq (mul_one _)

    · intro z hz
      have : r⁻¹ • z ∈ ball (0 : Skein.Euclidean n) 1 := by
        rw [mem_ball, dist_zero_right] at *
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
        exact hz
      exact ⟨⟨_, this⟩, smul_inv_smul₀ hr.ne' z⟩
  have le := closedBall_subset_closedBall (x := (0 : Skein.Euclidean n)) hr'.le
  have put x := k (le (ball_subset_closedBall (range_i.subset ⟨x, rfl⟩)))
  let a : Manifold.Collars.OrientedEmbedding (Manifold.Collars.openDisk n) Y := {
    f := f ∘ i
    preservesOrientation := Manifold.Orientation.positive_of fun x => ((openDisk_scale_pos n hr).pointwise x).comp (put x).2.1
    inj := fun x z e => by
      have j : i x = i z := ((put x).1.symm.trans (congrArg inv e)).trans (put z).1
      apply Subtype.ext
      simpa only [i, inv_smul_smul₀ hr.ne'] using congrArg (r⁻¹ • ·) j
  }
  refine ⟨a, ?_⟩
  change _ ∈ range (f ∘ i) ∧ ∃ K, IsCompact K ∧ range (f ∘ i) ⊆ K ∧
    K ⊆ U ∧ S ∩ K ⊆ range (f ∘ i)
  rw [range_comp, range_i]
  refine ⟨⟨0, mem_ball_self hr, rfl⟩, f '' closedBall 0 r,
    (isCompact_closedBall ..).image_of_continuousOn ?_,
    image_mono ball_subset_closedBall, image_subset_iff.mpr (fun _ hz => (k (le hz)).2.2), ?_⟩
  · exact fun _ hz => (LocalDiffeoAt.continuous (k (le hz)).2.1.regular).continuousWithinAt

  · rintro _ ⟨hs, z, hz, rfl⟩
    have e : inv (f z) = z := (k (le hz)).1
    exact ⟨z, (mem_closedBall.mp hz).lt_of_ne (fun he => miss
      ⟨_,hs,show dist (inv (f z)) 0 = r by rw [e,he]⟩),rfl⟩

variable {Y : Manifold.Collars.OrientedManifold 2} {U S : Set Y.X}

structure Patch (U S : Set Y.X) where
  I : Type
  fin : Finite I
  disks : DisjointPlacements (fun _ : I => Manifold.Collars.planeDisk) Y
  K : Set Y.X
  cp : IsCompact K
  sub : disks.images ⊆ K
  in_u : K ⊆ U
  clean : S ∩ K ⊆ disks.images

attribute [local instance] Patch.fin

namespace Patch

abbrev region (p : DiskDensity.Patch U S) := p.disks.images

lemma open_region (p : DiskDensity.Patch U S) : IsOpen p.region :=
  isOpen_iUnion fun i => (p.disks.e i).embedding.isOpen_range

def empty (U S : Set Y.X) : DiskDensity.Patch U S where
  I := Empty
  fin := inferInstance
  disks := ⟨Empty.elim, fun {i} => Empty.elim i⟩
  K := ∅
  cp := isCompact_empty
  sub := iUnion_subset (fun i => Empty.elim i)
  in_u := empty_subset _
  clean := fun _ hx => hx.2.elim

lemma add (hu : IsOpen U) (hs : S.Countable)
    (p : DiskDensity.Patch U S) {y : Y.X} (hy : y ∈ U) (ys : y ∈ S) :
    ∃ q : DiskDensity.Patch U S, p.region ⊆ q.region ∧ y ∈ q.region := by
  by_cases yk : y ∈ p.K
  · exact ⟨p, Subset.rfl, p.clean ⟨ys, yk⟩⟩
  obtain ⟨a, hay, K, hk, ak, ku, c⟩ := local_disk
    ((hu.sdiff p.cp.isClosed).mem_nhds (show y ∈ U \ p.K from ⟨hy, yk⟩)) hs

  have dis (i) : Disjoint (range (p.disks.e i).f) (range a.f) :=
    disjoint_left.mpr fun _ hi ha => (ku (ak ha)).2 (p.sub (mem_iUnion.mpr ⟨i, hi⟩))
  let b : DisjointPlacements (fun _ : Option p.I => Manifold.Collars.planeDisk) Y := {
    e := fun | some i => p.disks.e i | none => a
    disjointImages := by
      rintro (_|i) (_|j) ne
      · exact (ne rfl).elim
      · exact (dis j).symm
      · exact dis i
      · exact p.disks.disjointImages fun h => ne (congrArg some h)
  }
  have old : p.region ⊆ b.images :=
    iUnion_subset fun i => subset_iUnion (fun i => range (b.e i).f) (some i)
  have new : range a.f ⊆ b.images := subset_iUnion (fun i => range (b.e i).f) none
  refine ⟨⟨_, inferInstance, b, _, p.cp.union hk, ?_,
    union_subset p.in_u (fun _ hx => (ku hx).1), ?_⟩, old, new hay⟩
  · refine iUnion_subset ?_
    rintro (_|i) _ hx
    · exact .inr (ak hx)
    · exact .inl (p.sub (mem_iUnion.mpr ⟨i, hx⟩))
  · rintro _ ⟨hs,h|h⟩
    · exact old (p.clean ⟨hs, h⟩)
    · exact new (c ⟨hs, h⟩)

lemma enlarge (hu : IsOpen U) (hs : S.Countable)
    (p : DiskDensity.Patch U S) {T : Set Y.X} (ht : T.Finite) (tu : T ⊆ U) (ts : T ⊆ S) :
    ∃ q : DiskDensity.Patch U S, p.region ⊆ q.region ∧ T ⊆ q.region := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨p,Subset.rfl,empty_subset _⟩
  | @insert y T _ _ ih =>
    obtain ⟨q, i, j⟩ := ih ((subset_insert ..).trans tu) ((subset_insert ..).trans ts)
    obtain ⟨r, k, l⟩ := add hu hs q (tu (mem_insert ..)) (ts (mem_insert ..))
    exact ⟨r, i.trans k, insert_subset l (j.trans k)⟩

lemma exists_embedding_range_eq_region (p : DiskDensity.Patch U S) {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
    (h : CoversDisks X) :
    ∃ (d : D) (a : Manifold.Collars.OrientedEmbedding (X d) Y), range a.f = p.region :=
  h.exists_embedding_range_eq_images p.disks

end Patch

end

end OAI.Geometry.Skein.DiskDensity

/-! A local refinement problem. -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary hue Y} {p : P} {t : ℝ} {K U : Set ℝ}
  {s : Slots hue ι} {a : Layout P X Y}

variable {α : Type*} [Finite ι] {x y z : ℝ}

structure Subdivision (s : Slots hue ι) (e : P → Cylinder.Boundary hue Y)
    (X : D → Manifold.Collars.OrientedManifold 2) (α : Type*) where
  C : SlotContractions s
  f : DiskDensity.PlacementFamily s P e
  sliceFiniteIterates : SliceFiniteIterates C f
  original : α → Layout P X Y
  ok : ∀ i, Admits (original i) f
  p : P

namespace Subdivision

abbrev refinement := Topology.Prism.unit.point

variable (S : Subdivision s e X α)

abbrev N := (atTop : Filter ℕ) ×ˢ 𝓝 S.p

abbrev placementFamily (n : ℕ) := S.f.iterate S.C n

/-- Cleared and transverse. -/
def Safe (t ε : ℝ) (v : ℕ × P) :=
  Transverse ((S.placementFamily v.1).frame v.2) t ∧ AvoidsSlots (S.placementFamily v.1) v.2
    (strip t ε)

abbrev Straight (t ε : ℝ) (v : ℕ × P) :=
  DiskDensity.Straight ((S.placementFamily v.1).frame v.2) (strip t ε)

def Cut (t : ℝ) :=
  ∀ᶠ ε in widths, ∀ᶠ v in S.N, S.Safe t ε v

def Under (r : SlotTile Topology.Prism.unit X Y) (s : SlotTile P X Y) (p : P) :=
  r.body refinement ⊆ s.body p ∧ r.image refinement ⊆ s.image p

def Fits (r : SlotTile Topology.Prism.unit X Y) (v : ℕ × P) :=
  ∀ z ∈ (S.placementFamily v.1).contents v.2, z.2 ∈ r.body refinement → z.1 ∈ r.image refinement

structure Usable (r : SlotTile Topology.Prism.unit X Y) : Prop where
  under : ∀ i, ∃ s ∈ (S.original i).rows, ∀ᶠ p in 𝓝 S.p, Under r s p
  fits : ∀ᶠ v in S.N, S.Fits r v

variable (l : List (SlotTile Topology.Prism.unit X Y))

abbrev Ends (t : ℝ) := ∃ r ∈ l, r.hi refinement = t

abbrev Starts (t : ℝ) := ∃ r ∈ l, r.lo refinement = t

abbrev Gap (t : ℝ) := ∀ r ∈ l, t ∉ r.core refinement

structure Plan (x y : ℝ) where
  rows : List (SlotTile Topology.Prism.unit X Y)
  sorted : rows.Pairwise SlotTile.Before
  use_rows : ∀ r ∈ rows, S.Usable r
  within : ∀ r ∈ rows, x ≤ r.lo refinement ∧ r.hi refinement ≤ y
  gaps : ∀ᶠ ε in widths, ∀ᶠ v in S.N, ∀ t ∈ Icc x y, Gap rows t →
    S.Safe t ε v ∧
    (¬ S.Straight t ε v → (x < t → Ends rows t) ∧ (t < y → Starts rows t))

def Good (x y : ℝ) := Nonempty (S.Plan x y)

variable {S}

lemma Good.trans (xy : x ≤ y) (yz : y ≤ z)
    (h : S.Good x y) (k : S.Good y z) : S.Good x z := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := k
  refine ⟨⟨a.rows ++ b.rows, List.pairwise_append.mpr
    ⟨a.sorted, b.sorted, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro r hr s hs p
    rw [Topology.Prism.unit_eq p refinement]
    exact (a.within r hr).2.trans (b.within s hs).1
  · exact fun r hr => (List.mem_append.mp hr).elim (a.use_rows r) (b.use_rows r)
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact ⟨(a.within r h).1, (a.within r h).2.trans yz⟩
    · exact ⟨xy.trans (b.within r h).1, (b.within r h).2⟩
  filter_upwards [a.gaps, b.gaps] with ε ha hb
  filter_upwards [ha, hb] with v ha hb t ht g
  have left (ty : t ≤ y) := ha t ⟨ht.1, ty⟩
    (fun r hr => g r (List.mem_append.mpr (.inl hr)))
  have right (yt : y ≤ t) := hb t ⟨yt, ht.2⟩
    (fun r hr => g r (List.mem_append.mpr (.inr hr)))
  refine ⟨(le_total t y).elim (fun h => (left h).1) (fun h => (right h).1),
    fun hn => ⟨fun xt => ?_, fun tz => ?_⟩⟩

  · simp only [Ends, List.mem_append, or_and_right, exists_or]
    exact (le_or_gt t y).elim (fun h => .inl (((left h).2 hn).1 xt))
      (fun h => .inr (((right h.le).2 hn).1 h))
  · simp only [Starts, List.mem_append, or_and_right, exists_or]
    exact (lt_or_ge t y).elim (fun h => .inl (((left h.le).2 hn).2 h))
      (fun h => .inr (((right h).2 hn).2 tz))

lemma good_one {r : SlotTile Topology.Prism.unit X Y} (hr : S.Usable r)
    (lo : r.lo refinement = x) (hi : r.hi refinement = y) (cx : S.Cut x) (cy : S.Cut y) :
    S.Good x y := by
  subst x y
  refine ⟨⟨[r], by simp, by simpa, by simp, ?_⟩⟩
  filter_upwards [cx, cy] with ε hx hy
  filter_upwards [hx, hy] with v hx hy t ht g
  rcases ht.1.eq_or_lt with rfl|xt
  · exact ⟨hx, fun _ => ⟨fun h => (lt_irrefl _ h).elim, fun _ => ⟨r, by simp, rfl⟩⟩⟩
  rcases ht.2.eq_or_lt with rfl|ty
  · exact ⟨hy, fun _ => ⟨fun _ => ⟨r, by simp, rfl⟩, fun h => (lt_irrefl _ h).elim⟩⟩
  exact (g r (by simp) ⟨xt, ty⟩).elim

lemma good_empty
    (h : ∀ᶠ ε in widths, ∀ᶠ v in S.N, ∀ t ∈ Icc x y, S.Safe t ε v ∧ S.Straight t ε v) :
    S.Good x y :=
  ⟨⟨[],by simp,by simp,by simp,
    h.mono fun _ h => h.mono fun _ h t ht _ =>
      ⟨(h t ht).1, fun hn => (hn (h t ht).2).elim⟩⟩⟩

variable (S)

lemma straight_safe {v : ℕ × P} {ε : ℝ} (he : 0 < ε) {f : DiskDensity.PlacementFamily s P e}
    (h : Closer f (S.placementFamily v.1))
    (c : AvoidsSlots f v.2 (strip t ε)) (st : DiskDensity.Straight (f.frame v.2) (strip t ε)) :
    S.Safe t ε v ∧ S.Straight t ε v :=
  let g := h.straight c st
  ⟨⟨g.transverse (strip_self he) (fun _ => PlacementFamily.regularAt ..), h.avoidsSlots c⟩, g⟩

lemma ends :
    ∀ᶠ ε in widths, ∀ᶠ v in S.N, ∀ t ∉ Ioo (-1) 1, S.Safe t ε v ∧ S.Straight t ε v := by
  obtain ⟨d, _, hd, k⟩ := (S.placementFamily 1).collars
  obtain ⟨A, ha, ia, fa⟩ := S.f.bound_slotRegion S.C
  obtain ⟨δ, hδ, m⟩ := (ha.image continuous_snd).exists_thickening_subset_open
    isOpen_Ioo (image_subset_iff.mpr ia)
  filter_upwards [widths_pos, widths_small (sub_pos.mpr hd), widths_small hδ] with ε he ed eδ
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1)] with v hv t ht
  refine S.straight_safe he (S.f.closer_iterate S.C hv) (fun z hz hz' => ht (m ?_)) ?_
  · refine Metric.mem_thickening_iff.mpr ⟨z.2, ⟨z, fa _ hz, rfl⟩, ?_⟩
    rw [dist_comm]
    exact (Metric.mem_ball.mp hz').trans eδ
  · rcases le_or_gt t (-1) with l|l
    · refine (k _).1.mono fun r hr => ?_
      rw [show strip t ε = Ioo (t-ε) (t+ε) from Real.ball_eq_Ioo ..] at hr
      exact hr.2.le.trans (by linarith)
    · have u : 1 ≤ t := le_of_not_gt (fun h => ht ⟨l, h⟩)
      refine (k _).2.mono fun r hr => ?_
      rw [show strip t ε = Ioo (t-ε) (t+ε) from Real.ball_eq_Ioo ..] at hr
      exact le_trans (by linarith) hr.1.le

lemma cut_end (ht : t ∉ Ioo (-1) 1) : S.Cut t :=
  S.ends.mono fun _ h => h.mono fun _ h => (h t ht).1

omit [Finite ι] in
lemma pin (h : l.Pairwise SlotTile.Before) :
    ∃ a : Layout Topology.Prism.unit X Y, a.rows = l ∧
      ∀ t, Ends l t → Starts l t → t ∈ a.pins := by
  have fin : {t | Ends l t ∧ Starts l t}.Finite :=
    (l.finite_toSet.image (fun r : SlotTile Topology.Prism.unit X Y => r.hi refinement)).subset fun _ ht => ht.1
  refine ⟨⟨l, h, fin.toFinset, ?_, ?_⟩, rfl, fun _ i j => fin.mem_toFinset.mpr ⟨i, j⟩⟩
  · intro t ht
    obtain ⟨r, hr, g⟩ := (fin.mem_toFinset.mp ht).1
    exact ⟨r, hr, fun p => Topology.Prism.unit_eq refinement p ▸ g⟩
  · intro t ht
    obtain ⟨r, hr, g⟩ := (fin.mem_toFinset.mp ht).2
    exact ⟨r, hr, fun p => Topology.Prism.unit_eq refinement p ▸ g⟩

abbrev down (Q : Topology.Prism) := Topology.Prism.const Q refinement

lemma uniform_refine [Finite α] {b : Layout Topology.Prism.unit X Y}
    (h : ∀ r ∈ b.rows, S.Usable r) :
    ∃ U ∈ 𝓝 S.p, ∀ {Q : Topology.Prism} (u : Q ⟶ P), (∀ p, u p ∈ U) →
      ∀ i, b.pull (down Q) ≤ (S.original i).pull u := by
  let T := {r | r ∈ b.rows}
  let : Finite T := b.rows.finite_toSet
  choose w hw k using fun r : T => (h r.1 r.2).under
  have g : ∀ᶠ p in 𝓝 S.p, ∀ r : T, ∀ i, Under r.1 (w r i) p :=
    eventually_all.mpr fun r => eventually_all.mpr (k r)
  refine ⟨_, g, ?_⟩
  intro Q u m i r hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  exact ⟨_, List.mem_map.mpr ⟨_, hw ⟨r, hr⟩ i, rfl⟩, fun p => m p ⟨r, hr⟩ i⟩

lemma finalize [Finite α] (h : S.Good (-1) 1) :
    ∃ U ∈ 𝓝 S.p, ∀ {Q : Topology.Prism} (u : Q ⟶ P), (∀ p, u p ∈ U) →
      ∃ b : Layout Q X Y, Eventual S.C b (S.f.pull u) ∧
        ∀ i, b ≤ (S.original i).pull u := by
  obtain ⟨⟨l, sorted, h, _, gaps⟩⟩ := h
  obtain ⟨b, rfl, pins⟩ := pin l sorted
  obtain ⟨U, hu, refine_old⟩ := S.uniform_refine h
  obtain ⟨ε, he, g, j⟩ := widths_exists (gaps.and S.ends)
  have rules : ∀ᶠ v in S.N, ∀ t, Gap b.rows t →
      S.Safe t ε v ∧ (t ∉ b.pins → S.Straight t ε v) := by
    filter_upwards [g, j] with v d r t gap
    by_cases ht : t ∈ Ioo (-1) 1
    · obtain ⟨a, w⟩ := d t (Ioo_subset_Icc_self ht) gap
      exact ⟨a, fun hn => not_not.mp fun ns =>
        hn (pins t ((w ns).1 ht.1) ((w ns).2 ht.2))⟩
    · exact ⟨(r t ht).1, fun _ => (r t ht).2⟩

  have fits : ∀ᶠ v in S.N, ∀ r ∈ b.rows, S.Fits r v :=
    (eventually_all_finite b.rows.finite_toSet).mpr fun r hr => (h r hr).fits
  obtain ⟨n, k⟩ := (rules.and fits).curry.exists
  refine ⟨_, inter_mem hu k, fun {Q} u m => ⟨_, ?_, refine_old u (fun p => (m p).1)⟩⟩
  apply (Eventual.iterate n).mp
  rw [← PlacementFamily.pull_iterate]
  apply Admits.eventual
  have gaprule (p : Q) (t) (ht : (b.pull (down Q)).Gap p t) :=
    (m p).2.1 t ((b.gap_pull _ p).mp ht)
  have snug : UniformSeparation (b.pull (down Q)) ((S.placementFamily n).pull u) :=
    (widths_small he).mono fun _ h p t gap =>
      ((gaprule p t gap).1.2.mono (strip_mono h.le))
  refine ⟨⟨?_, snug.avoids, fun p t gap => (gaprule p t gap).1.1, ?_⟩, snug⟩
  · intro r hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact fun p z ht hz => (m p).2.2 r hr z hz ht
  · filter_upwards [widths_small he] with δ hd p t gap miss
    exact ((gaprule p t gap).2 miss).mono (strip_mono hd.le)

/-- Good on short segments near t that fit in H. -/
def Short (t : ℝ) (H : Set ℝ) :=
  ∃ U ∈ 𝓝 t, ∀ x y : ℝ, -1 ≤ x → y ≤ 1 → x < y →
    S.Cut x → S.Cut y → Icc x y ⊆ U → Icc x y ⊆ H → S.Good x y

lemma short_both (ct : S.Cut t)
    (l : S.Short t (Iic t)) (r : S.Short t (Ici t)) :
    S.Short t univ := by
  obtain ⟨U, hu, left⟩ := l
  obtain ⟨V, hv, right⟩ := r
  refine ⟨_, inter_mem hu hv, fun x y lx yr xy cx cy i _ => ?_⟩
  obtain ⟨iu, iv⟩ := subset_inter_iff.mp i
  rcases le_or_gt y t with h|ty
  · exact left x y lx yr xy cx cy iu (fun _ hz => hz.2.trans h)
  rcases le_or_gt t x with h|xt
  · exact right x y lx yr xy cx cy iv (fun _ hz => h.trans hz.1)
  exact Good.trans xt.le ty.le
    (left x t lx (ty.le.trans yr) xt cx ct
      ((Icc_subset_Icc le_rfl ty.le).trans iu) (fun _ hz => hz.2))
    (right t y (lx.trans xt.le) yr ty ct cy
      ((Icc_subset_Icc xt.le le_rfl).trans iv) (fun _ hz => hz.1))

lemma join (dense : Dense {t | S.Cut t}) (near : ∀ t, S.Short t univ) :
    S.Good (-1) 1 := by
  let A := {x | -1 ≤ x ∧ x ≤ 1 ∧ S.Cut x ∧ (x = -1 ∨ S.Good (-1) x)}
  let t := sSup A
  have ne : A.Nonempty := ⟨_, le_rfl, by norm_num, S.cut_end (by simp), .inl rfl⟩
  have bound : 1 ∈ upperBounds A := fun _ hx => hx.2.1
  have tr : t ≤ 1 := csSup_le ne bound
  have le {x} (hx : x ∈ A) : x ≤ t := le_csSup ⟨_, bound⟩ hx
  obtain ⟨U, hu, h⟩ := near t
  obtain ⟨l, r, ⟨lt, rt⟩, i⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨x, hx, lx⟩ := exists_lt_of_lt_csSup ne lt
  have grow {y} (xy : x < y) (yr : y < r) (y1 : y ≤ 1) (cy : S.Cut y) :
      S.Good (-1) y := by
    have step := h x y hx.1 y1 xy hx.2.2.1 cy (fun _ hz =>
      i ⟨lx.trans_le hz.1, hz.2.trans_lt yr⟩) (subset_univ _)
    rcases hx.2.2.2 with rfl|prev
    · exact step
    · exact prev.trans hx.1 xy.le step

  have e : t = 1 := by
    by_contra n
    obtain ⟨y, cy, ty, g⟩ := dense.exists_between (lt_min rt (tr.lt_of_ne n))
    obtain ⟨yr, y1⟩ := lt_min_iff.mp g
    have xy := (le hx).trans_lt ty
    exact ty.not_ge (le ⟨hx.1.trans xy.le, y1.le, cy, .inr (grow xy yr y1.le cy)⟩)
  rcases hx.2.1.eq_or_lt with rfl|xy
  · exact hx.2.2.2.resolve_left (by norm_num)
  exact grow xy (e ▸ rt) le_rfl (S.cut_end (by simp))

end Subdivision

end

end OAI.Geometry.Skein.DiskDensity

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open _root_.CategoryTheory TransverseSlice

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {X : D → Manifold.Collars.OrientedManifold 2}
  {e : P → Cylinder.Boundary hue Y} {p : P} {t : ℝ} {K U : Set ℝ}
  {s : Slots hue ι} {a : Layout P X Y}

variable {α : Type*} [Finite ι] {x y z : ℝ}

namespace Subdivision

variable (S : Subdivision s e X α)

abbrev tip := S.f.tip S.C S.p

lemma near_tip {B : Set Y.X} (hb : IsOpen B)
    (h : ∀ i, (S.tip i).2 = t → (S.tip i).1 ∈ B) :
    ∀ᶠ ε in widths, ∀ᶠ v in S.N,
      ∀ z ∈ (S.placementFamily v.1).slotRegion v.2, z.2 ∈ strip t ε → z.1 ∈ B := by
  suffices k : ∀ᶠ ε in widths, ∀ i, ∀ᶠ z in 𝓝 (S.tip i), z.2 ∈ strip t ε → z.1 ∈ B from
    k.mono fun _ g => S.f.iterate_shrinks S.C g
  refine eventually_all.mpr fun i => ?_
  by_cases he : (S.tip i).2 = t
  · exact .of_forall fun ε => (((continuous_fst.tendsto (S.tip i)).eventually
      (hb.mem_nhds (h i he)))).mono fun _ k _ => k
  filter_upwards [widths_small (dist_pos.mpr he)] with ε e
  filter_upwards [((continuous_snd.dist continuous_const).tendsto (S.tip i)).eventually
    (lt_mem_nhds e)] with z hz ht using (not_lt_of_ge (Metric.mem_ball.mp ht).le hz).elim

lemma cut_of (tips : ∀ i, (S.tip i).2 ≠ t)
    (tr : ∀ n, Transverse ((S.placementFamily n).frame S.p) t) :
    S.Cut t := by
  filter_upwards [widths_pos, S.near_tip isOpen_empty tips] with ε he h
  obtain ⟨n, k⟩ := h.curry.exists
  have safe : ∀ᶠ p in 𝓝 S.p, S.Safe t ε (n, p) := by
    filter_upwards [k,
      ((continuous_id.prodMk continuous_const).tendsto S.p).eventually
        ((S.placementFamily n).transverse_near (z := (S.p, t)) (tr n))] with p c g
    exact ⟨g, c⟩
  filter_upwards [prod_mem_prod (eventually_ge_atTop n) safe] with v hv
  have j := S.f.closer_iterate S.C hv.1
  exact ⟨hv.2.1.congr (j.same hv.2.2 t (strip_self he)), j.avoidsSlots hv.2.2⟩

lemma dense : Dense {t | S.Cut t} := by
  have ht := (Set.finite_range (fun i => (S.tip i).2)).countable
  have hc := countable_iUnion (fun n => (S.sliceFiniteIterates n S.p).critical.countable)
  apply ((ht.union hc).dense_compl ℝ).mono
  intro t h
  exact S.cut_of
    (fun i e => h (.inl ⟨i, e⟩))
    (fun n => not_not.mp fun g => h (.inr (mem_iUnion.mpr ⟨n, g⟩)))

lemma cut_pin (i : α) (ht : t ∈ (S.original i).pins) : S.Cut t :=
  (S.ok i).2.mono fun _ c => .of_forall fun v =>
    ⟨((S.ok i).iterate S.C v.1).1.transverse _ _ ((S.original i).gap_pin ht _),
      (S.f.closer S.C v.1).avoidsSlots (c _ _ ((S.original i).gap_pin ht _))⟩

lemma open_gap (i : α) (gap : (S.original i).Gap S.p t) (miss : t ∉ (S.original i).pins) :
    S.Short t univ := by
  obtain ⟨d, hd, c, st⟩ := widths_exists ((S.ok i).2.and (S.ok i).1.straight)
  have δ : 0 < d / 4 := by positivity
  have near := Metric.ball_mem_nhds t δ
  have g := (S.original i).persist gap
    (inter_mem near ((S.original i).pins.finite_toSet.isClosed.isOpen_compl.mem_nhds miss))
  refine ⟨_, near, fun x y _ _ _ _ _ sub _ => good_empty ?_⟩
  filter_upwards [widths_pos, widths_small δ] with ε he e
  filter_upwards [tendsto_snd.eventually g] with v gv z hz
  obtain ⟨w, ⟨hw, miss⟩, gap⟩ := gv

  have inc : strip z ε ⊆ strip w d := by
    have u : t ∈ strip w (d / 4) := by
      rw [Metric.mem_ball, dist_comm]; exact hw
    intro v hv
    exact strip_add (ε := d / 2) (by linarith) u
      (strip_add (by linarith) (sub hz) hv)
  exact S.straight_safe he (S.f.closer S.C v.1)
    ((c _ _ gap).mono inc) ((st _ _ gap miss).mono inc)

abbrev tips (t : ℝ) := {y | (y,t) ∈ range S.tip}

abbrev level (t : ℝ) (n : ℕ) :=
  {y | (y,t) ∈ TangleCategory.support ((S.placementFamily n).frame S.p)}

lemma finite_tips : (S.tips t).Finite :=
  ((Set.finite_range S.tip).image Prod.fst).subset fun _ hy => ⟨_, hy, rfl⟩

lemma finite_level (n : ℕ) : (S.level t n).Finite :=
  (S.sliceFiniteIterates n S.p).level t

lemma exists_diskCover_near_level (stock : CoversDisks X) {U : Set Y.X} (hu : IsOpen U)
    (all : ∀ y, (y, t) ∈ S.f.contents S.p → y ∈ U) :
    ∃ V ∈ 𝓝 t, ∃ (d : D) (a : Manifold.Collars.OrientedEmbedding (X d) Y),
      (∃ K, IsCompact K ∧ range a.f ⊆ K ∧ K ⊆ U) ∧
      ∀ᶠ v in S.N, ∀ z ∈ (S.placementFamily v.1).contents v.2, z.2 ∈ V → z.1 ∈ range a.f := by
  have ct := (S.finite_tips (t := t)).countable.union
    (countable_iUnion fun n => (S.finite_level (t := t) n).countable)
  have tu : S.tips t ⊆ U := by
    rintro y ⟨i, e⟩
    exact all y (.inr (e ▸ S.f.tip_slotRegion S.C S.p i))
  obtain ⟨p, _, cover⟩ := Patch.enlarge hu ct (.empty ..) S.finite_tips tu subset_union_left

  obtain ⟨ε, he, f⟩ := widths_exists (S.near_tip (t := t) p.open_region
    (fun i e => cover ⟨i, Prod.ext rfl e⟩))
  obtain ⟨n, fields⟩ := f.curry.exists
  obtain ⟨q, pq, slice⟩ := p.enlarge hu ct (S.finite_level n)
    (fun y hy => all y ((S.f.closer S.C n).contents _ (.inl hy)))
    (fun y hy => .inr (mem_iUnion.mpr ⟨n, hy⟩))
  obtain ⟨W, hw, V, hv, k⟩ := mem_nhds_prod_iff.mp
    ((S.placementFamily n).for_support (z := (S.p, t)) (G := fun _ y => y ∈ q.region)
      (fun y hy => (continuous_snd.tendsto _).eventually (q.open_region.mem_nhds (slice hy))))
  obtain ⟨d, a, e⟩ := q.exists_embedding_range_eq_region stock
  refine ⟨_, inter_mem hv (Metric.ball_mem_nhds t he), d, a, ?_⟩
  rw [e]
  refine ⟨⟨_, q.cp, q.sub, q.in_u⟩, ?_⟩
  filter_upwards [prod_mem_prod (eventually_ge_atTop n) (inter_mem hw fields)]
    with v h z hz ht
  rcases (S.f.closer_iterate S.C h.1).contents _ hz with hw|hf
  · exact @k (v.2, z.2) ⟨h.2.1, ht.1⟩ _ hw
  · exact pq (h.2.2 z hf ht.2)

variable {H : Set ℝ}

lemma parent (side : S.Cut t → H ⊆ Iic t ∨ H ⊆ Ici t)
    (i : α) (closed : (S.original i).Gap S.p t → t ∈ (S.original i).pins) :
    ∃ r ∈ (S.original i).rows,
      ∀ᶠ z in 𝓝 (S.p, t), z.2 ∈ H → z.2 ∈ r.body z.1 := by
  by_cases gap : (S.original i).Gap S.p t
  · have pin := closed gap
    rcases side (S.cut_pin i pin) with l|r
    · obtain ⟨s, hs, e⟩ := (S.original i).hi_pin _ pin
      refine ⟨s, hs, ?_⟩
      have lt : s.lo S.p < t := (s.lt _).trans_eq (e _)
      filter_upwards [
        (isOpen_lt (s.ct_lo.comp continuous_fst) continuous_snd).mem_nhds
          (show (S.p, t) ∈ _ from lt)] with z hz h
      exact ⟨le_of_lt hz, (e z.1).symm ▸ l h⟩
    · obtain ⟨s, hs, e⟩ := (S.original i).lo_pin _ pin
      refine ⟨s, hs, ?_⟩
      have lt : t < s.hi S.p := (e S.p) ▸ s.lt _
      filter_upwards [
        (isOpen_lt continuous_snd (s.ct_hi.comp continuous_fst)).mem_nhds
          (show (S.p, t) ∈ _ from lt)] with z hz h
      exact ⟨(e z.1).symm ▸ r h, le_of_lt hz⟩
  · obtain ⟨r, hr, ht⟩ := (S.original i).slotTile gap

    exact ⟨r, hr, (r.core_open.eventually_mem ht).mono
      (fun z hz _ => Ioo_subset_Icc_self hz)⟩

variable [Finite α]

lemma short_side (stock : CoversDisks X)
    (closed : ∀ i, (S.original i).Gap S.p t → t ∈ (S.original i).pins)
    (ht : t ∈ H) (side : S.Cut t → H ⊆ Iic t ∨ H ⊆ Ici t) :
    S.Short t H := by
  choose r hr h using fun i => S.parent side i (closed i)
  let U := ⋂ i, (r i).image S.p
  have hu : IsOpen U :=
    isOpen_iInter_of_finite fun i => (r i).image_open.preimage
      ((continuous_const (y := S.p)).prodMk continuous_id)
  have all (y) (hy : (y, t) ∈ S.f.contents S.p) : y ∈ U :=
    mem_iInter.mpr fun i => (S.ok i).1.packs _ (hr i) _ _
      ((h i).self_of_nhds ht) hy
  obtain ⟨V, hv, d, a, ⟨K, hk, sub, ku⟩, fit⟩ := S.exists_diskCover_near_level stock hu all
  obtain ⟨W, hw, T, hT, k⟩ := mem_nhds_prod_iff.mp (eventually_all.mpr h)
  refine ⟨_, inter_mem hv hT, fun x y lx yr xy cx cy seg segH => ?_⟩
  let s : SlotTile Topology.Prism.unit X Y :=
    ⟨d, .mk (.stationary _ a)
      (CouponArray.PlacementFamily.stationary _ (LittleDisks.LittleDisk.interval lx yr xy))⟩
  have lo : s.lo refinement = x := LittleDisks.LittleDisk.lo_interval lx yr xy
  have hi : s.hi refinement = y := LittleDisks.LittleDisk.hi_interval lx yr xy
  have body : s.body refinement = Icc x y := by rw [SlotTile.body, lo, hi]

  refine good_one ⟨fun i => ⟨r i, hr i, ?_⟩, ?_⟩ lo hi cx cy
  · have j : ∀ᶠ p in 𝓝 S.p, ∀ z ∈ K, z ∈ (r i).image p :=
      hk.eventually_forall_of_forall_eventually fun z hz =>
        (r i).image_open.mem_nhds (mem_iInter.mp (ku hz) i)
    filter_upwards [hw, j] with p hp pk
    exact ⟨fun _ ht =>
      let h := body.subset ht
      @k (p, _) ⟨hp, (seg h).2⟩ i (segH h),
      fun z hz => pk z (sub hz)⟩
  · exact fit.mono fun _ f z hz ht => f z hz (seg (body.subset ht)).1

lemma short (stock : CoversDisks X) (t : ℝ) : S.Short t univ := by
  by_cases closed : ∀ i, (S.original i).Gap S.p t → t ∈ (S.original i).pins
  · by_cases ct : S.Cut t
    · exact S.short_both ct
        (S.short_side stock closed (le_refl t) (fun _ => .inl Subset.rfl))
        (S.short_side stock closed (le_refl t) (fun _ => .inr Subset.rfl))
    · exact S.short_side stock closed trivial (fun h => (ct h).elim)
  · push Not at closed
    obtain ⟨i, g, n⟩ := closed
    exact S.open_gap i g n

end Subdivision

theorem local_refine (stock : CoversDisks X) {C : SlotContractions s}
    {f : DiskDensity.PlacementFamily s P e} (fine : SliceFiniteIterates C f) [Finite α]
    (a : α → Layout P X Y) (ha : ∀ i, Eventual C (a i) f)
    (p : P) :
    ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (u : Q ⟶ P), (∀ p, u p ∈ U) →
      ∃ b : Layout Q X Y, Eventual C b (f.pull u) ∧ ∀ i, b ≤ (a i).pull u := by
  obtain ⟨n, hn⟩ := (eventually_all.mpr ha).exists
  let S : Subdivision s e X α := ⟨C, _, fine.iterate n, a, hn, p⟩
  obtain ⟨U, hu, g⟩ := S.finalize (S.join S.dense (S.short stock))

  refine ⟨U, hu, ?_⟩
  intro Q u h
  obtain ⟨b, k, r⟩ := g u h
  refine ⟨b, (Eventual.iterate n).mp ?_, r⟩
  rw [← PlacementFamily.pull_iterate]
  exact k

end

end OAI.Geometry.Skein.DiskDensity
