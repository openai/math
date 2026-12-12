import OAI.Geometry.ExoticSphere.Disk.LocalRelations

/-!
We localize the colored strands meeting a chart and realize the corresponding switch and twist
relations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.EnhancedSewing

namespace Complement

variable (X : Manifold.Collars.OrientedManifold 3) (K : Set X.X) {w v : Frame X.toOpenManifold}

def away (w : Frame X.toOpenManifold) : Set X.X :=
  {x | ∃ f, OrientedLoop X.orientation w f ∧ x ∈ range f ∧ Disjoint (range f) K}

lemma sub : away X K w ⊆ TangleCategory.support w := by
  rintro _ ⟨_, c, ⟨_, rfl⟩, -⟩
  exact c.mem _

lemma separate : Disjoint (away X K w) K := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, _, m, d⟩
  exact Set.disjoint_left.mp d m

lemma same_sub (e : EqOn w v Kᶜ) : away X K w ⊆ away X K v := by
  rintro _ ⟨f, c, a, d⟩
  exact ⟨f, c.frame (e.mono (Set.disjoint_left.mp d)), a, d⟩

lemma same (e : EqOn w v Kᶜ) :
    restrictFrame w (away X K w) = restrictFrame v (away X K v) := by
  rw [(same_sub X K e).antisymm (same_sub X K e.symm)]
  funext x; unfold restrictFrame
  by_cases m : x ∈ away X K v
  · rw [piecewiseFrame_in _ _ _ m, piecewiseFrame_in _ _ _ m]
    exact e (Set.disjoint_left.mp (separate X K) m)
  rw [piecewiseFrame_out _ _ _ m, piecewiseFrame_out _ _ _ m]

lemma component_closed (t : CompactFraming X.toOpenManifold w) (s : Set X.X)
    (sub : s ⊆ TangleCategory.support w)
    (sat : ∀ x ∈ s, connectedComponentIn (TangleCategory.support w) x ⊆ s) :
    IsClosed s := by
  apply isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr _)
  intro x n
  by_cases m : x ∈ TangleCategory.support w
  · filter_upwards [t.closedCurve.curveSet.component_germ m] with y e i
    have b := (show y ∈ TangleCategory.support w ↔ y ∈ connectedComponentIn (TangleCategory.support w) x from e.to_iff).mp (sub i)
    exact n (sat _ i ((connectedComponentIn_eq b) ▸ mem_connectedComponentIn m))
  exact mem_of_superset (t.compact.isClosed.isOpen_compl.mem_nhds m) (compl_subset_compl.mpr sub)

lemma wedge (t : CompactFraming X.toOpenManifold w) :
    ClopenInSupport w (away X K w) := by
  have sat (x) (a : x ∈ away X K w) : connectedComponentIn (TangleCategory.support w) x ⊆ away X K w := by
    obtain ⟨f, c, m, d⟩ := a
    rw [← c.component t m]
    exact fun _ i => ⟨f, c, i, d⟩
  constructor
  · rw [inter_eq_self_of_subset_right (sub X K)]
    exact component_closed X t _ (sub X K) sat
  · exact component_closed X t _ sdiff_subset (fun _ a _ i =>
      ⟨connectedComponentIn_subset _ _ i, fun b =>
        a.2 (sat _ b ((connectedComponentIn_eq i) ▸ mem_connectedComponentIn a.1))⟩)

def exteriorLink (m : ColoredLink X.toOpenManifold) : ColoredLink X.toOpenManifold :=
  ⟨_, _, m.compactFramingBlue.restrictFrame (Complement.wedge X K m.compactFramingBlue),
      m.compactFramingRed.restrictFrame (Complement.wedge X K m.compactFramingRed), by
    rw [restrictFrame_supp, restrictFrame_supp]
    exact m.disjointSupports.mono inter_subset_left inter_subset_left⟩

lemma exteriorLink_support (m : ColoredLink X.toOpenManifold) :
    (exteriorLink X K m).s = away X K m.blue ∪ away X K m.red := by
  simp only [exteriorLink, ColoredLink.s, restrictFrame_supp,
    inter_eq_self_of_subset_right (sub X K)]

lemma split (m : ColoredLink X.toOpenManifold) :
    ∃ l d, m = ColoredLink.union l (exteriorLink X K m) d := by
  refine ⟨⟨_, _, m.compactFramingBlue.restrictFrame
        (Complement.wedge X K m.compactFramingBlue).compl,
    m.compactFramingRed.restrictFrame (Complement.wedge X K m.compactFramingRed).compl, by
      rw [restrictFrame_supp, restrictFrame_supp]; exact m.disjointSupports.mono inter_subset_left inter_subset_left⟩, ?_, ?_⟩
  · rw [exteriorLink_support]; simp only [ColoredLink.s, restrictFrame_supp]
    exact ((disjoint_compl_left.mono_left inter_subset_right).union_right
        (m.disjointSupports.mono inter_subset_left (sub X K))).union_left
      ((m.disjointSupports.symm.mono inter_subset_left (sub X K)).union_right
        (disjoint_compl_left.mono_left inter_subset_right))
  · apply ColoredLink.ext <;> simp only [ColoredLink.union, exteriorLink] <;> rw [add_comm, restrictFrame_sum]

lemma exists_disjointPlacement {m n : ColoredLink X.toOpenManifold}
    (k : IsClosed K) (eb : EqOn m.blue n.blue Kᶜ) (er : EqOn m.red n.red Kᶜ) :
    ∃ (M : Manifold.Collars.CollaredPiece 2) (H : DisjointPlacement M.inside X),
      K ⊆ range H.f.f ∧
      H.complement = exteriorLink X K m ∧ H.complement = exteriorLink X K n ∧
      ∃ l r, m = H.extend l ∧ n = H.extend r := by
  have e : exteriorLink X K n = exteriorLink X K m :=
    ColoredLink.ext (same X K eb.symm) (same X K er.symm)
  obtain ⟨l, d, el⟩ := split X K m
  obtain ⟨r, c, er⟩ := e ▸ split X K n
  have g : Disjoint K (exteriorLink X K m).s := by
    rw [exteriorLink_support]
    exact (separate X K).symm.union_right (separate X K).symm
  obtain ⟨M, F, S, T⟩ :=
    exists_chamber_containing X (((compact_motley l).union (compact_motley r)).isClosed.union k)
    (compact_motley (exteriorLink X K m)).isClosed ((d.union_left c).union_left g)
  obtain ⟨⟨s, u⟩, j⟩ := (show (l.s ⊆ range F.f ∧ r.s ⊆ range F.f) ∧ K ⊆ range F.f by
    simpa only [union_subset_iff] using S)
  obtain ⟨a, rfl⟩ := pull_motley F s
  obtain ⟨b, rfl⟩ := pull_motley F u
  exact ⟨M, ⟨F, exteriorLink X K m, T⟩, j, rfl, e.symm, a, b, el, er⟩

end Complement

/-- Every component hits the set. -/
def Hits {X : Type} [TopologicalSpace X] (s K : Set X) : Prop :=
  ∀ x ∈ s, (connectedComponentIn s x ∩ K).Nonempty

namespace Complement

lemma meets_components {Y X : Manifold.Collars.OrientedManifold 3} (H : DisjointPlacement Y X)
    (K : Set Y.X) (m : ColoredLink Y.toOpenManifold)
    (e : H.complement = exteriorLink X (H.f.f '' K) (H.extend m)) (b : Color) :
    WritheRelations.Hits (TangleCategory.support (b.pick m)) K := by
  intro x a
  obtain ⟨g, c, u⟩ := (b.tidy m).orientedLoop Y.orientation a
  rw [← c.component (b.tidy m) u]
  by_contra n
  have d : Disjoint (range g) K := Set.disjoint_left.mpr fun _ l r => n ⟨_, l, r⟩
  have w : H.f.f x ∈ away X (H.f.f '' K) (b.pick (H.extend m)) :=
    ⟨_, b.pick_circuit H c,
      by rw [range_comp]; exact mem_image_of_mem _ u,
      by rw [range_comp]; exact disjoint_image_of_injective H.f.inj d⟩
  apply Set.disjoint_left.mp H.range_disjoint (mem_range_self x)
  rw [e, exteriorLink_support]; cases b
  · exact .inl w
  · exact .inr w

end Complement

variable {X : Type} [TopologicalSpace X] {s K : Set X}

lemma Hits.connected (h : WritheRelations.Hits s K) (c : IsConnected (s ∩ K)) : IsConnected s := by
  obtain ⟨x, a⟩ := c.nonempty
  have e : s = connectedComponentIn s x := by
    refine Subset.antisymm (fun y n => ?_) (connectedComponentIn_subset ..)
    obtain ⟨z, l, r⟩ := h y n
    have t : z ∈ connectedComponentIn s x :=
      c.2.subset_connectedComponentIn a inter_subset_left
        ⟨connectedComponentIn_subset _ _ l, r⟩
    rw [connectedComponentIn_eq t, ← connectedComponentIn_eq l]
    exact mem_connectedComponentIn n
  rw [e]; exact isConnected_connectedComponentIn_iff.mpr a.1

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.EnhancedSewing
open Skein.PhasedTangle (Inner)

variable {M : Manifold.Collars.CollaredPiece 2} {m n : ColoredLink (Inner M)}

namespace DegreeLaws

variable (C : DegreeLaws) (b : Color)
include C

lemma twistDegree_one {f w} (t : CompactFraming (Inner M) w)
    (c : OrientedLoop M.inside.orientation w f)
    (s : TangleCategory.support w = range f) :
    ∃ v u, Reframing M.inside.orientation f w v 1 ∧
      RealizedDegree M (b.pure t) (b.pure (w := v) u) (b.contribution 1) := by
  cases b
  · obtain ⟨v, u, r, a, p⟩ := C.blueDegree M.inside t c s
    exact ⟨v,u,r,RealizedDegree.first a p⟩
  · obtain ⟨v, u, r, p⟩ := C.redDegree M.inside t c s
    exact ⟨v, u, r, (RealizedDegree.relatedWrithe p).symm⟩

lemma twistDegree {f} (c : OrientedLoop M.inside.orientation (b.pick m) f) :
    ∃ n, Reframing M.inside.orientation f (b.pick m) (b.pick n) 1 ∧
      b.other m = b.other n ∧ RealizedDegree M m n (b.contribution 1) := by
  obtain ⟨N, H, g, w, t, rfl, rfl, d, s⟩ := b.excise c
  obtain ⟨v, u, r, p⟩ := C.twistDegree_one (M := N) b t d s
  refine ⟨_, b.pick_regrade _ ?_, ?_, p.extend H⟩
  · rwa [b.pure_pick, b.pure_pick]
  · rw [b.extend_other, b.extend_other]

lemma regrade_nat {f} {j : ℕ} (r : Reframing M.inside.orientation f (b.pick m) (b.pick n) j)
    (e : b.other m = b.other n) : RealizedDegree M m n (b.contribution j) := by
  induction j generalizing m with
  | zero =>
    rw [Nat.cast_zero, b.contribution_zero]
    exact (RealizedDegree.move (b.emptySlots r e)).symm
  | succ j ih =>
    obtain ⟨l, s, g, p⟩ := C.twistDegree b r.axis
    rw [Nat.cast_succ, add_comm, b.contribution_add]
    refine p.trans (ih ?_ (g.symm.trans e))
    convert s.symm.trans r using 1
    omega

lemma regrade {f k} (r : Reframing M.inside.orientation f (b.pick m) (b.pick n) k)
    (e : b.other m = b.other n) : RealizedDegree M m n (b.contribution k) := by
  cases k with
  | ofNat _ => exact C.regrade_nat b r e
  | negSucc j => exact (C.regrade_nat (j:=j+1) b r.symm e.symm).symm.cast (b.contribution_neg _).symm

lemma degree_of_path {w v k} (r : Reframed M.inside.orientation w v k)
    (a : b.pick m = w) (g : b.pick n = v) (e : b.other m = b.other n) :
    RealizedDegree M m n (b.contribution k) := by
  induction r generalizing n with
  | empty => rw [b.ext (a.trans g.symm) e,b.contribution_zero]; exact .refl _
  | add r s ih =>
    subst_vars
    obtain ⟨l, z, d⟩ := b.patch n s.before s.like.supp.subset
    subst_vars
    rw [b.contribution_add]
    exact (ih rfl (e.trans d.symm)).trans (C.regrade b s d)

lemma blue {v k} (r : Reframed M.inside.orientation m.blue v k) :
    ∃ n, n.blue = v ∧ m.red = n.red ∧ RealizedDegree M m n k := by
  obtain ⟨n, e, g⟩ := Color.blue.patch m r.after r.like.supp.symm.subset
  exact ⟨n, e, g.symm, C.degree_of_path .blue r rfl e g.symm⟩

lemma red (e : m.blue = n.blue) (s : SameOrientation m.red n.red) :
    RealizedDegree M m n 0 :=
  let ⟨_, r, _⟩ :=
    Reframed.exists_relative_twist M.inside.orientation m.compactFramingRed n.compactFramingRed s
  C.degree_of_path .red r rfl rfl e

lemma both {k} (r : Reframed M.inside.orientation m.blue n.blue k)
    (s : SameOrientation m.red n.red) : RealizedDegree M m n k := by
  obtain ⟨l, e, g, p⟩ := C.blue r
  exact (p.trans (C.red e (g ▸ s))).cast (add_zero _)

lemma equivalentFrame (h : EquivalentFrame M.inside.orientation m n) : RealizedDegree M m n 0 := by
  induction h with
  | relatedWrithe p => exact .relatedWrithe p
  | move p => exact .move p
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | red e s => exact C.red e s
  | @retouch m n a b e f s u v _ ih =>
    obtain ⟨k, r, -⟩ :=
      Reframed.exists_relative_twist M.inside.orientation m.compactFramingBlue a.compactFramingBlue
        s
    have p : RealizedDegree M n b k := C.both (by rwa [← e, ← f]) v
    exact (((C.both r u).trans ih).trans p.symm).cast (by omega)

end DegreeLaws
end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.EnhancedSewing
open Skein.PhasedTangle (Inner)

variable {X Y : Manifold.Collars.OrientedManifold 3}

lemma pod_lift (F : Manifold.Collars.OrientedEmbedding Y X) (p : CubeEmbedding X.orientation)
    (s : p.area ⊆ range F.f) :
    ∃ q : CubeEmbedding Y.orientation, F.f ∘ q.f =ᶠ[𝓝ˢ cube.block] p.f := by
  have r : ∀ x ∈ cube.block, p.f x ∈ range F.f := fun x m => s (mem_image_of_mem _ m)
  obtain ⟨y, _⟩ := r 0 (by
    have d : 0 ∈ sides.cl := by constructor <;> norm_num [sides]
    exact ⟨⟨d, d⟩, d⟩)
  have : Nonempty Y.X := ⟨y⟩
  have e := leftInverse_invFun F.inj
  refine ⟨⟨invFun F.f ∘ p.f, fun x m => (p.positive _ m).comp ?_,
    (show InjOn (invFun F.f) (range F.f) from
      LeftInvOn.injOn (f₁' := F.f) (fun _ i => invFun_eq i)).comp p.inj r⟩, ?_⟩
  · obtain ⟨z, h⟩ := r x m
    rw [← h]
    exact (F.preservesOrientation.pointwise z).of_comp_right (by rw [e.id]; exact (Manifold.Orientation.PreservesOrientation.identity _).pointwise _)
  · refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
    filter_upwards [(p.imm m).smoothAt.continuous.preimage_mem_nhds
      (F.embedding.isOpen_range.mem_nhds (r _ m))] with _ i using invFun_eq i

structure AlignedCharts (H : DisjointPlacement Y X) (p : CubeEmbedding X.orientation)
    (q : CubeEmbedding Y.orientation)
    (m : ColoredLink Y.toOpenManifold) : Prop where
  eq : H.f.f ∘ q.f =ᶠ[𝓝ˢ cube.block] p.f
  hits (b : Color) : WritheRelations.Hits (TangleCategory.support (b.pick m)) q.area

lemma exists_local_switch_model (p : CubeEmbedding X.orientation)
    {m n : ColoredLink X.toOpenManifold} (r : LocalSwitch p m n) :
    ∃ (M : Manifold.Collars.CollaredPiece 2) (H : DisjointPlacement M.inside X)
      (q : CubeEmbedding M.inside.orientation)
      (u v : ColoredLink (Inner M)), m = H.extend u ∧ n = H.extend v ∧
      AlignedCharts H p q u ∧ AlignedCharts H p q v := by
  have c : IsClosed p.area :=
    (cube.compact.image_of_continuousOn
      (fun _ i => (p.imm i).smoothAt.continuous.continuousWithinAt)).isClosed
  have i : p.areaᶜ ⊆ (p.f '' cube.center)ᶜ := compl_subset_compl.mpr (image_mono cube.sub)
  obtain ⟨M, H, s, k, l, u, v, rfl, rfl⟩ :=
    Complement.exists_disjointPlacement X _ (m := m) (n := n) c
    (fun _ _ => congrFun r.blue_eq _)
    (fun _ a => (r.outside.filter_mono (nhds_le_nhdsSet (i a))).eq_of_nhds)
  obtain ⟨q, e⟩ := pod_lift H.f p s
  have a : H.f.f '' q.area = p.area := by
    rw [RegionEmbedding.area, RegionEmbedding.area, ← image_comp]
    apply EqOn.image_eq
    exact fun _ h => (e.filter_mono (nhds_le_nhdsSet h)).eq_of_nhds
  exact ⟨M, H, q, u, v, rfl, rfl, ⟨e, Complement.meets_components _ _ _ (a.symm ▸ k)⟩,
    ⟨e, Complement.meets_components _ _ _ (a.symm ▸ l)⟩⟩

namespace AlignedCharts

variable {H : DisjointPlacement Y X} {p : CubeEmbedding X.orientation}
  {q : CubeEmbedding Y.orientation}
    {m n : ColoredLink Y.toOpenManifold} (g : AlignedCharts H p q m)
include g

lemma local_switch (r : LocalSwitch p (H.extend m) (H.extend n)) : LocalSwitch q m n := by
  constructor
  · exact (Color.blue.pick_back H m).symm.trans
      ((congrArg _ r.blue_eq).trans (Color.blue.pick_back H n))
  · have i : MapsTo H.f.f (q.f '' cube.center)ᶜ (p.f '' cube.center)ᶜ := by
      rintro y a ⟨x, b, e⟩
      exact a ⟨x, b, H.f.inj
        (((g.eq.filter_mono (nhds_le_nhdsSet (cube.sub b))).eq_of_nhds).trans e)⟩
    change Color.red.pick m =ᶠ[_] Color.red.pick n
    rw [← Color.red.pick_back H m, ← Color.red.pick_back H n]
    refine eventually_nhdsSet_iff_forall.mpr fun x a => ?_
    filter_upwards [((placeHere H.f x).continuous.tendsto.mono_right
          (nhds_le_nhdsSet (i a))).eventually
      r.outside] with _ e
    exact pullFrame_mono e

lemma trace (b : Color) :
    ∀ᶠ x in 𝓝ˢ cube.block,
      q.f x ∈ TangleCategory.support (b.pick m) ↔ p.f x ∈ TangleCategory.support (b.pick (H.extend m)) := by
  filter_upwards [g.eq] with x e
  rw [← e, Function.comp_apply, b.pick_at]
  exact (carry_mem ..).symm

lemma planar_red_support {l r} (c : PlanarRedSupport p (H.extend m) l r) :
    PlanarRedSupport q m l r := by
  constructor
  · filter_upwards [c.plane, g.trace .red] with _ h k using h ∘ k.mp
  · filter_upwards [c.ends, (g.trace .red).filter_mono (nhdsSet_mono sdiff_subset)]
      with _ h k using k.trans h

lemma red_height {f z} (c : RedHeight p (H.extend m) f z) : RedHeight q m f z :=
  ⟨c.smoothAt, c.left, c.right, c.inner, by
    filter_upwards [c.shape, g.trace .red] with _ h k using k.trans h⟩

lemma no_blue (d : Disjoint p.area (TangleCategory.support (H.extend m).blue)) : m.blue = 0 := by
  funext x
  by_contra n
  obtain ⟨_, a, ⟨y, b, rfl⟩⟩ := g.hits .blue x n
  exact Set.disjoint_left.mp d (mem_image_of_mem _ b)
    (((g.trace .blue).filter_mono (nhds_le_nhdsSet b)).self_of_nhds.mp
      (connectedComponentIn_subset _ _ a))

end AlignedCharts

lemma graph_connected {p : CubeEmbedding X.orientation} {s : Set X.X} {f z : ℝ → ℝ}
    (h : WritheRelations.Hits s p.area)
    (cf : Continuous f) (cz : Continuous z)
    (mf : MapsTo f sides.cl sides.op) (mz : MapsTo z sides.cl sides.op)
    (g : ∀ᶠ x : Solid in 𝓝ˢ cube.block,
      p.f x ∈ s ↔ x.1.2 = f x.1.1 ∧ x.2 = z x.1.1) :
    IsConnected s := by
  let i (x : ℝ) : Solid := ((x, f x), z x)

  have mi : MapsTo i sides.cl cube.block :=
    fun _ x => ⟨⟨x, Ioo_subset_Icc_self (mf x)⟩, Ioo_subset_Icc_self (mz x)⟩
  have ci : Continuous i := (continuous_id.prodMk cf).prodMk cz
  apply h.connected
  have e : s ∩ p.area = (p.f ∘ i) '' sides.cl := by
    ext
    constructor
    · rintro ⟨a, x, y, rfl⟩
      obtain ⟨b, c⟩ := (g.filter_mono (nhds_le_nhdsSet y)).self_of_nhds.mp a
      exact ⟨_, y.1.1, congrArg p.f (Prod.ext (Prod.ext rfl b.symm) c.symm)⟩
    · rintro ⟨x, m, rfl⟩
      exact ⟨(g.filter_mono (nhds_le_nhdsSet (mi m))).self_of_nhds.mpr ⟨rfl, rfl⟩,
        _, mi m, rfl⟩
  rw [e]
  exact (isConnected_Icc sides.lt.le).image _ (fun _ x =>
    (p.imm (mi x)).smoothAt.continuous.comp ci.continuousAt |>.continuousWithinAt)

namespace DegreeLaws

variable (C : DegreeLaws) {M : Manifold.Collars.CollaredPiece 2} {m n : ColoredLink (Inner M)}
include C

lemma planar_red (k : PlanarRed M.inside.orientation m n) :
    RealizedDegree M m n 0 := by
  obtain ⟨p, r, d, l, b, u, v, a, t, j, h⟩ := k
  obtain ⟨N, H, q, x, y, rfl, rfl, f, g⟩ := exists_local_switch_model p r
  exact (C.equivalentFrame (M := N) (C.planar _ q x y (f.local_switch r) u v a t
    (f.planar_red_support j) (g.planar_red_support h) (f.no_blue d) (f.hits .red) (g.hits .red))).extend H

lemma flip (k : Switch M.inside.orientation m n) :
    RealizedDegree M m n 0 := by
  obtain ⟨p, r, b, f, z, w, i, u, v, l⟩ := k
  obtain ⟨N, H, q, x, y, rfl, rfl, g, h⟩ := exists_local_switch_model p r
  have a : ∀ᶠ t : Solid in 𝓝ˢ cube.block,
      q.f t ∈ TangleCategory.support x.blue ↔ t.1.2 = 0 ∧ t.2 = 0 := by
    filter_upwards [b, g.trace .blue] with _ e d using d.trans e
  have s : Switch N.inside.orientation x y :=
    ⟨q, g.local_switch r, a, _, _, _, i, g.red_height u, h.red_height v, l⟩
  have cf : Continuous f :=
    continuous_iff_continuousAt.mpr (fun _ => (i.smoothAt _).continuous)
  have zero : MapsTo (fun _ => 0) sides.cl sides.op := by
    intro _ _; constructor <;> norm_num [sides]
  exact (C.equivalentFrame (M := N) (C.switch _ _ _ s
    (graph_connected (g.hits .red) cf (continuous_iff_continuousAt.mpr (fun _ => (u.smoothAt _).continuous))
      i.inner u.inner (g.red_height u).shape)
    (graph_connected (h.hits .red) cf (continuous_iff_continuousAt.mpr (fun _ => (v.smoothAt _).continuous))
      i.inner v.inner (h.red_height v).shape)
    (graph_connected (g.hits .blue) continuous_const continuous_const zero zero a)
    )).extend H

lemma equivalent_of_connected (d : RedConnected M.inside.orientation m n) :
    RealizedDegree M m n 0 := by
  induction d with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel _ _ r =>
    cases r with
    | run h => obtain ⟨p,e,f,k,_⟩ := h; exact .move ⟨p,e,f,k⟩
    | reframe e h => exact C.red e h
    | planar k => exact C.planar_red k
    | switch k => exact C.flip k

lemma equivalent_of_offset (S : RedCorrectionInvariant) (e : m.blue = n.blue)
    (v : cohomologyClass _ m.red = cohomologyClass _ n.red) :
    RealizedDegree M m n 0 :=
  C.equivalent_of_connected (S.red _ e v)

end DegreeLaws
end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere
