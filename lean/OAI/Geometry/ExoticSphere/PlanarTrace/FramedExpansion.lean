import OAI.Geometry.ExoticSphere.Diagram.CorrectionLinks
import OAI.Geometry.ExoticSphere.PlanarTrace.FrameAdjustment
import OAI.Geometry.ExoticSphere.PlanarTrace.SplitFrame

/-!
Expanding a framed strand at sufficiently small radius gives the local diagram and tubular coverage
needed for planar replacement.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Filter _root_.Topology
open Function hiding support
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart
attribute [local instance] TubularCover.finite

def normalDisk (r : ℝ) : Set (Skein.Euclidean 2) :=
  (fun x => r • radial x) '' barrel

def horizontalLane (t : ℝ) (k : Fin 2) : Solid := ((t, strandY k), 0)

lemma horizontalLane_bore {t k} : horizontalLane t k ∈ bore ↔ |t| < 1 :=
  and_iff_left ((Boundary.norm_tip _).trans_lt (doubleBoundary.abs_y k))

lemma normalDisk_offset (r k) : r • offset k ∈ normalDisk r :=
  ⟨horizontalLane 0 k, bore_subset (horizontalLane_bore.mpr (by simp)), rfl⟩

lemma normalDisk_wide {j : CurveShape} {P : Set (j.dom.X × Skein.Euclidean 2)}
    (n : P ∈ 𝓝ˢ (j.span ×ˢ {0})) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), j.span ×ˢ normalDisk r ⊆ P := by
  suffices ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ j.span ×ˢ barrel, (p.1, r • radial p.2) ∈ P from
    (this.filter_mono nhdsWithin_le_nhds).mono fun r h => by
      rintro ⟨t, _⟩ ⟨m, x, hx, rfl⟩
      exact h (t, x) ⟨m, hx⟩
  refine eventually_uniform_on (j.compact.prod compact_barrel) (fun p m => ?_)
  have c : Tendsto (fun x => (x.2.1, x.1 • radial x.2.2))
      (𝓝 ((0 : ℝ), p)) (𝓝 (p.1, (0 : ℝ) • radial p.2)) :=
    continuousAt_snd.fst.prodMk_nhds
      (continuousAt_fst.smul ((smoothAt_radial _).continuous.tendsto.comp continuousAt_snd.snd))
  rw [zero_smul] at c
  exact c (mem_nhdsSet_iff_forall.mp n _ ⟨m.1, rfl⟩)

variable {w : BarrelFrame}

namespace TubularCover
variable (S : TubularCover w)

abbrev domain (i : S.ι) (r : ℝ) := (S.shape i).span ×ˢ normalDisk r

def lane (r : ℝ) (i : S.ι) (k : Fin 2) (t) := S.tubularChart i (t, r • offset k)

lemma lane_height (r i k t) : (S.lane r i k t).2 = 0 := by
  simp [lane, (S.tubular i).height, offset, zip2_fst]

lemma points_vertical {q : Solid → Skein.Euclidean 2} (i : S.ι) (t v)
    (z : q ∘ S.tubularChart i =ᶠ[𝓝 (t, v)] Prod.snd)
    (s : SmoothAt ambientSpace (TangleCategory.Euclidean 2) q (S.tubularChart i (t, v))) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) q (S.tubularChart i (t, v)) Diagram.vertical =
      firstUnit := by
  have c : Tendsto (fun r : ℝ => (t, v + r • firstUnit)) (𝓝 0) (𝓝 (t, v)) := by
    simpa using (show ContinuousAt (fun r : ℝ => (t, v + r • firstUnit)) 0 by fun_prop).tendsto
  refine vertical_d_plane s ?_
  filter_upwards [c.eventually z] with r h
  have e : q (S.tubularChart i (t, v)) = v := z.eq_of_nhds
  simp only [comp_apply, (S.tubular i).up] at h
  simpa only [comp_apply, e, translateHeight] using h

end TubularCover

variable {M : OpenManifold 3} {o : Orientation.Field M}

def MeetsChart (c : Chart o) (v : Frame M) : Prop :=
  ∀ x ∈ support v, (connectedComponentIn (support v) x ∩ c.area).Nonempty

structure FramedChart (S : TubularCover w) (c : Chart o) (m : ColoredLink M)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X) : Prop extends TubularNeighborhood m g K where
  shape : support (c.read m.red) =ᶠ[𝓝ˢ barrel] support w
  reads : S.HasNormalCoords (g ∘ c.f)
  meetsChart : MeetsChart c m.red
  red : m.blue = 0

structure TubularChartAt (S : TubularCover w) (c : Chart o) (g : M.X → Skein.Euclidean 2)
    (K : Set M.X)
    (i : S.ι) (p : (S.shape i).dom.X × Skein.Euclidean 2) : Prop where
  pos : Manifold.Orientation.PreservesOrientationAt (tubular (S.shape i).dir) spaceOrientation (S.tubularChart i) p
  inside : c.f (S.tubularChart i p) ∈ interior K
  reads : (g ∘ c.f) ∘ S.tubularChart i =ᶠ[𝓝 p] Prod.snd
  valid : S.tubularChart i p ∈ barrel ↔ p.1 ∈ (S.shape i).span
  core : S.tubularChart i p ∈ bore ↔ p.1 ∈ (S.shape i).span \ (S.shape i).ends

structure Expansion (S : TubularCover w) (c : Chart o) (m : ColoredLink M)
    (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) : Prop
    extends FramedChart S c m g K, RegularRadius m g K r where
  tubularChartAt (i) : ∀ p ∈ S.domain i r, TubularChartAt S c g K i p
  inj (i) : InjOn (S.tubularChart i) (S.domain i r)
  sep : Pairwise fun i j =>
    Disjoint (S.tubularChart i '' S.domain i r) (S.tubularChart j '' S.domain j r)
  covers : ∀ x ∈ barrel, OnOffsetLevel c g K r x →
    ∃ i k, ∃ t ∈ (S.shape i).span, S.lane r i k t = x

variable {S : TubularCover w} {c : Chart o} {m : ColoredLink M} {g : M.X → Skein.Euclidean 2}
  {K : Set M.X} {r : ℝ} {x : Solid}

namespace FramedChart
variable (h : FramedChart S c m g K)
include h

lemma support (i : x ∈ barrel) :
    c.f x ∈ TangleCategory.support m.red ↔ x ∈ TangleCategory.support w :=
  (c.regular i).supp_iff.symm.trans
    (iff_of_eq ((h.shape.filter_mono (nhds_le_nhdsSet i)).eq_of_nhds))

lemma trimmedSupport_eq : trimmedSupport (c.read m.red) = trimmedSupport w := by
  ext x
  exact and_congr_right fun i => (c.regular i).supp_iff.trans (h.support i)

lemma near (i) {a} (n : a ∈ (S.shape i).span) :
    ∀ᶠ p in 𝓝 (a, 0), TubularChartAt S c g K i p := by
  have b := S.tubular i
  have t := b.tube _ n
  have l : S.tubularChart i (a, 0) ∈ trimmedSupport w :=
    b.at_zero n ▸ b.toStrandGerm.mem n
  have k : ∀ᶠ p in 𝓝 (a, 0), c.f (S.tubularChart i p) ∈ interior K :=
    t.smoothAt.continuous.eventually ((c.regular l.1).continuous.eventually
      (isOpen_interior.eventually_mem (h.inside ((h.support l.1).mpr l.2))))
  filter_upwards [k, t.positive.eventually, (h.reads i _ n).eventually_nhds, b.trim S.cut n]
    with p m u r v using ⟨u, m, r, v.1, v.2⟩

lemma covered_near_support :
    ∀ x ∈ trimmedSupport (c.read m.red), ∀ᶠ y in 𝓝 x,
      ∃ i p, TubularChartAt S c g K i p ∧ S.tubularChart i p = y := by
  rw [h.trimmedSupport_eq]
  intro x m
  obtain ⟨i, t, n, rfl⟩ := S.cover m
  rw [← (S.tubular i).at_zero n]
  exact ((S.tubular i).tube _ n).localDiffeoAt.lift
    ((h.near i n).mono fun p k => ⟨i, p, k, rfl⟩)

lemma expand [T2Space M.X] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Expansion S c m g K r := by
  obtain ⟨P, d, j, u⟩ := S.exists_disjoint_neighborhoods
  have sub : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, S.domain i r ⊆ P i :=
    eventually_all.mpr fun i => normalDisk_wide (d i)
  have pass : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i,
      S.domain i r ⊆ {p | TubularChartAt S c g K i p} := by
    refine eventually_all.mpr fun i => normalDisk_wide (mem_nhdsSet_iff_forall.mpr ?_)
    rintro ⟨a, _⟩ ⟨n, rfl⟩
    exact h.near i n
  filter_upwards [sub, pass, h.toTubularNeighborhood.regularRadius,
      charge_near h.toTubularNeighborhood h.covered_near_support]
    with r l t s z
  refine ⟨h, s.pos, s.clear, fun i _ h => t i h, fun i => (j i).mono (l i),
    fun i k n => (u n).mono (image_mono (l i)) (image_mono (l k)), ?_⟩
  intro x m a
  obtain ⟨i, ⟨p, v⟩, k, rfl⟩ := z x m a
  obtain ⟨_, e, de⟩ := a
  obtain rfl : v = r • offset e := k.reads.eq_of_nhds.symm.trans de
  exact ⟨i, e, p, k.valid.mp m, rfl⟩

lemma evaluation_zero : WritheCount c m 0 := by
  left
  rw [combinedFrame, h.red, zero_add]
  refine cross_zero ?_ ?_ ?_ _
  · intro x i k
    have e := h.shape.filter_mono (nhds_le_nhdsSet i.1)
    obtain ⟨v, l⟩ := S.cut.straightAtEnds x i (Eq.mp e.eq_of_nhds k)
    refine ⟨v, ?_⟩
    filter_upwards [e, l] with y a b using (iff_of_eq a).trans b
  · intro x i k
    have l := (c.regular i).supp_iff.mp k
    erw [frameFunction_at h.definingMap (c.regular i) l]
    obtain ⟨j, t, n, e⟩ := S.cover ⟨i, (h.support i).mp l⟩
    obtain rfl := ((S.tubular j).at_zero n).trans e
    have s := (c.regular i).smoothAt.comp_smoothMap (h.definingMap _ l).smoothAt
    erw [S.points_vertical j t 0 (h.reads j _ n) s]
    exact one_pos
  · intro x i k
    obtain ⟨j, t, n, e⟩ :=
      S.cover (h.trimmedSupport_eq.subset (⟨i, k⟩ : x ∈ trimmedSupport (c.read m.red)))
    obtain rfl := ((S.tubular j).at_zero n).trans e
    rw [(S.tubular j).height]; rfl

lemma hits {xs : S.ι → M.X}
    (a : ∀ i, xs i ∈ (c.f ∘ S.core i) '' (S.shape i).span) :
    Hits m xs := by
  intro y m
  obtain ⟨_, k, x, n, rfl⟩ := h.meetsChart y m
  obtain ⟨i, t, l, rfl⟩ := S.cover ⟨n, (h.support n).mp (connectedComponentIn_subset _ y k)⟩
  have d := (S.tubular i).toStrandGerm
  have u := (S.shape i).connected.2.image (c.f ∘ S.core i)
    (fun _ b => ((d.reg _ b).smoothAt.comp_smoothMap (c.regular (d.mem b).1).smoothAt).continuous.continuousWithinAt)
  refine ⟨i, ?_⟩
  rw [connectedComponentIn_eq k]
  refine u.subset_connectedComponentIn ⟨t, l, rfl⟩ ?_ (a i)
  rintro _ ⟨t, n, rfl⟩
  exact (h.support (d.mem n).1).mpr (d.mem n).2

end FramedChart

namespace Expansion

variable (e : Expansion S c m g K r)
include e

lemma traces (p : x ∈ trimmedSupport (c.read (parallelFrame m g K r))) :
    ∃ i k, ∃ t ∈ (S.shape i).span, S.lane r i k t = x :=
  e.covers x p.1 ((reference_red e.toRegularRadius e.red (c.regular p.1)).mp p.2)

lemma tubularChartAt_lane {i} (k) {t} (n : t ∈ (S.shape i).span) :
    TubularChartAt S c g K i (t, r • offset k) :=
  e.tubularChartAt i _ ⟨n, normalDisk_offset ..⟩

lemma lane_mem {i} (k) {t} (n : t ∈ (S.shape i).span) :
    S.lane r i k t ∈ trimmedSupport (c.read (parallelFrame m g K r)) :=
  have d := e.tubularChartAt_lane k n
  have b := d.valid.mpr n
  ⟨b, (reference_red e.toRegularRadius e.red (c.regular b)).mpr
    ⟨interior_subset d.inside, k, d.reads.eq_of_nhds⟩⟩

lemma lane_cont (i k) : ContinuousOn (S.lane r i k) (S.shape i).span := by
  intro x m
  apply ContinuousAt.continuousWithinAt
  exact (LocalDiffeoAt.continuous (e.tubularChartAt_lane k m).pos.regular).tendsto.comp
    (tendsto_id.prodMk_nhds tendsto_const_nhds)

lemma separates {i p} (a : p ∈ S.domain i r) {j q} (b : q ∈ S.domain j r)
    (h : S.tubularChart i p = S.tubularChart j q) : i = j :=
  by_contradiction fun n => disjoint_left.mp (e.sep n) ⟨p, a, h⟩ ⟨q, b, rfl⟩

lemma flat : Flat (c.read (parallelFrame m g K r)) := by
  intro x n h
  obtain ⟨i, k, t, a, rfl⟩ := e.traces ⟨n, h⟩
  exact S.lane_height ..

lemma verticalFraming : PositiveVertical (c.read (parallelFrame m g K r)) := by
  intro x n h
  have u := (reference_red e.toRegularRadius e.red (c.regular n)).mp h
  rw [u.frame e.toRegularRadius (c.regular n), smul_apply]
  obtain ⟨i, k, t, a, b⟩ := e.traces ⟨n, h⟩
  obtain rfl : S.tubularChart i (t, r • offset k) = x := b
  have s := (c.regular n).smoothAt.comp_smoothMap (e.smoothAt _ u.1)
  erw [S.points_vertical i _ _ (e.tubularChartAt_lane k a).reads s]
  simp [firstUnit, zip2_fst, e.pos]

end Expansion

end PlanarTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Filter _root_.Topology
open Function hiding support
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart

variable {M : OpenManifold 3} {o : Orientation.Field M} {m n : ColoredLink M} {c : Chart o}
  {g g' : M.X → Skein.Euclidean 2} {K L : Set M.X}

structure LocalReplacement (c : Chart o) (m n : ColoredLink M)
    (g g' : M.X → Skein.Euclidean 2) (K L : Set M.X) : Prop where
  left : TubularNeighborhood m g K
  right : TubularNeighborhood n g' L
  out : Outside c.slot m n
  share : ∀ x ∈ c.slotᶜ, x ∈ support m.red → g =ᶠ[𝓝 x] g'

lemma LocalReplacement.agree [T2Space M.X] (p : LocalReplacement c m n g g' K L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), EqOn (parallelFrame m g K r) (parallelFrame n g' L r) c.slotᶜ := by
  refine (p.left.ref_agree p.right c.open_slot.isClosed_compl p.out.1
    (fun x i => ?_) p.share).mono fun r h x i =>
      (h.filter_mono (nhds_le_nhdsSet i)).eq_of_nhds
  change m.red x ≠ 0 ↔ _
  rw [(p.out.2.filter_mono (nhds_le_nhdsSet i)).eq_of_nhds]
  rfl

lemma orientation_id (v : Frame M) : SameOrientation v v :=
  ⟨rfl, fun _ _ _ => .rfl⟩

lemma MatchingColorings.localReplacement [T2Space M.X] (d : MatchingColorings c m.red n.red g g')
    (e : m.blue = n.blue)
    {w} (t : CompactFraming M w) (u : support m.blue = support w) :
    ∃ m' n' K L, LocalReplacement c m' n' g g' K L ∧
      m'.blue = w ∧ n'.blue = w ∧
      SameOrientation m.red m'.red ∧ SameOrientation n.red n'.red := by
  obtain ⟨a, b, l⟩ := d.left.frameOfFunction_compatible m.compactFramingRed
  obtain ⟨a', b', r⟩ := d.right.frameOfFunction_compatible n.compactFramingRed
  let s : ColoredLink M := ⟨w, _, t, a, u ▸ b.supp ▸ m.disjointSupports⟩
  let s' : ColoredLink M := ⟨w, _, t, a', u ▸ e ▸ b'.supp ▸ n.disjointSupports⟩
  obtain ⟨K, _, k⟩ := tubularNeighborhood (m := s) l univ_mem
  obtain ⟨L, _, j⟩ := tubularNeighborhood (m := s') r univ_mem
  exact ⟨s, s', K, L, ⟨k, j, ⟨.rfl, d.same⟩,
    fun x m i => d.share x m (b.supp.symm.subset i)⟩,
    rfl, rfl, b, b'⟩

lemma support_read_congr {v w : Frame M} (e : support v = support w) :
    support (c.read v) =ᶠ[𝓝ˢ barrel] support (c.read w) := by
  refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
  filter_upwards [(c.regular m).near] with y i
  exact propext (i.supp_iff.trans (show c.f y ∈ support v ↔ _ by rw [e]; exact i.supp_iff.symm))

lemma planar_localReplacement [T2Space M.X] [SecondCountableTopology M.X]
    (S : TubularCover (c.read m.red)) (T : TubularCover (c.read n.red))
    (e : m.red =ᶠ[𝓝ˢ c.slotᶜ] n.red)
    (b : m.blue = 0) (b' : n.blue = 0)
    (a : MeetsChart c m.red) (a' : MeetsChart c n.red) :
    ∃ m' n' g g' K L, LocalReplacement c m' n' g g' K L ∧
      SameOrientation m.red m'.red ∧ SameOrientation n.red n'.red ∧
      FramedChart S c m' g K ∧ FramedChart T c n' g' L := by
  obtain ⟨g, g', d, l, r⟩ := S.pair T m.compactFramingRed e
  obtain ⟨m', n', K, L, p, u, v, h, k⟩ :=
    d.localReplacement (b.trans b'.symm) m.compactFramingBlue rfl
  refine ⟨m', n', g, g', K, L, p, h, k,
    ⟨p.left, support_read_congr h.supp.symm, l, ?_, u.trans b⟩,
    ⟨p.right, support_read_congr k.supp.symm, r, ?_, v.trans b⟩⟩
  · rw [MeetsChart, ← h.supp]; exact a
  rw [MeetsChart, ← k.supp]; exact a'

variable {p : CubeEmbedding o} {l r : Set ℝ}

lemma catch_red (z : LocalSwitch p m n)
    (i : ∀ x ∈ cube.center, p.f x ∈ support m.red → p.f x ∈ c.slot)
    (j : ∀ x ∈ cube.center, p.f x ∈ support n.red → p.f x ∈ c.slot) :
    m.red =ᶠ[𝓝ˢ c.slotᶜ] n.red := by
  refine eventually_nhdsSet_iff_forall.mpr fun x a => ?_
  by_cases h : x ∈ p.f '' cube.center
  · obtain ⟨y, mx, rfl⟩ := h
    filter_upwards [(m.compactFramingRed.frameRegularity _).off (mt (i _ mx) a),
      (n.compactFramingRed.frameRegularity _).off (mt (j _ mx) a)]
      with v b d
    exact (not_not.mp b).trans (not_not.mp d).symm
  exact z.outside.filter_mono (nhds_le_nhdsSet h)

lemma lateral (x : Solid) :
    |x.1.2| ≤ ‖normalCoords x‖ ∧ |x.2| ≤ ‖normalCoords x‖ :=
  ⟨by simpa [normalCoords,zip2_fst] using PiLp.norm_apply_le (normalCoords x) 0,
   by simpa [normalCoords,zip2_snd] using PiLp.norm_apply_le (normalCoords x) 1⟩

lemma barrel_cube : barrel ⊆ cube.block :=
  fun x m => ⟨⟨abs_le.mp m.1, abs_le.mp ((lateral x).1.trans m.2)⟩,
    abs_le.mp ((lateral x).2.trans m.2)⟩

def restrictChart (p : CubeEmbedding o) : Chart o :=
  ⟨p.f, fun _ m => p.positive _ (barrel_cube m), p.inj.mono barrel_cube⟩

lemma redFrame_plane (h : PlanarRedSupport p m l r) {x : Solid}
    (i : x ∈ cube.block) (k : p.f x ∈ support m.red) :
    x.2 = 0 :=
  (h.plane.filter_mono (nhds_le_nhdsSet i)).self_of_nhds k

lemma redFrame_in (h : PlanarRedSupport p m l r) (x : Solid)
    (i : x ∈ cube.center) (k : p.f x ∈ support m.red) :
    x ∈ bore := by
  refine ⟨abs_lt.mpr i.1.1, ?_⟩
  rw [normalCoords, redFrame_plane h (cube.sub i) k, Boundary.norm_tip]
  exact abs_lt.mpr i.1.2

lemma redFrame_catch (h : PlanarRedSupport p m l r) (x : Solid)
    (i : x ∈ cube.center) (k : p.f x ∈ support m.red) :
    p.f x ∈ (restrictChart p).slot :=
  ⟨x, redFrame_in h x i k, rfl⟩

lemma redFrame_meetsChart (h : PlanarRedSupport p m l r)
    (awake : ∀ x ∈ support m.red, (connectedComponentIn (support m.red) x ∩ p.area).Nonempty) :
    MeetsChart (restrictChart p) m.red := by
  intro x i
  obtain ⟨_, k, y, a, rfl⟩ := awake x i
  refine ⟨_, k, y, ⟨abs_le.mpr a.1.1, ?_⟩, rfl⟩
  rw [normalCoords, redFrame_plane h a (connectedComponentIn_subset _ x k), Boundary.norm_tip]
  exact abs_le.mpr a.1.2

lemma redFrame_tubularCover (h : PlanarRedSupport p m l r)
    (lf : l.Finite) (rf : r.Finite) (lb : l ⊆ sides.op) (rb : r ⊆ sides.op) :
    Nonempty (TubularCover ((restrictChart p).read m.red)) := by
  refine tubularCover_exists ⟨fun x i => ((restrictChart p).regular i).pull
      (m.compactFramingRed.frameRegularity _), ?_⟩
    (fun x i k => redFrame_plane h (barrel_cube i)
      (((restrictChart p).regular i).supp_iff.mp k))
  intro x n k
  have z : p.f x ∈ support m.red := (((restrictChart p).regular n.1).supp_iff.mp k)
  have v : x ∈ cube.block \ cube.center :=
    ⟨barrel_cube n.1, fun i => n.2 (redFrame_in h x i z)⟩
  have t := h.ends.filter_mono (nhds_le_nhdsSet v)
  obtain ⟨a, b⟩ := t.self_of_nhds.mp z
  let r0 := if axisCoord x < 0 then l else r
  change x.1.2 ∈ r0 at a
  have both : r0.Finite ∧ r0 ⊆ sides.op := by unfold r0; split; exact ⟨lf,lb⟩; exact ⟨rf,rb⟩
  have y := abs_lt.mpr (both.2 a)
  have wheel : ‖normalCoords x‖ < 1 := by rw [normalCoords,b,Boundary.norm_tip]; exact y
  have side := n.1.1.eq_or_lt.resolve_right (fun i => n.2 ⟨i, wheel⟩)
  obtain ⟨s, w⟩ : ∃ s, sign s = axisCoord x := by
    rcases (abs_eq zero_le_one).mp side with e | e
    · exact ⟨true, e.symm⟩
    exact ⟨false, e.symm⟩
  let B : Endpoint := ⟨s, x.1.2, y⟩
  have eq : B.point = x := Prod.ext (Prod.ext w rfl) b.symm
  refine ⟨B, eq, ⟨?_⟩⟩
  rw [eq]
  have g : ∀ᶠ u in 𝓝 x, (if axisCoord u < 0 then l else r) = r0 := by
    unfold r0
    rcases (abs_eq zero_le_one).mp side with e | e
    · have i : 0 < axisCoord x := e.symm ▸ one_pos
      filter_upwards [continuous_axisCoord.continuousAt.eventually (eventually_gt_nhds i)] with _ j
      rw [ite_eq_right i.not_gt, ite_eq_right j.not_gt]
    · have i : axisCoord x < 0 := e.symm ▸ neg_neg_of_pos one_pos
      filter_upwards [continuous_axisCoord.continuousAt.eventually (eventually_lt_nhds i)] with _ j
      rw [ite_eq_left i, ite_eq_left j]
  have f : ∀ᶠ u : ℝ in 𝓝 x.1.2, u ∈ r0 ↔ x.1.2 = u := by
    filter_upwards
      [(show (r0 \ {x.1.2}).Finite from both.1.sdiff).isClosed.isOpen_compl.eventually_mem
      (show x.1.2 ∉ r0 \ {x.1.2} from fun n => n.2 rfl)] with u i
    exact ⟨fun k => by_contradiction fun n => i ⟨k, Ne.symm n⟩, fun e => e ▸ a⟩
  filter_upwards [t, g, continuous_fst.snd.continuousAt.eventually f,
    ((restrictChart p).regular n.1).near] with u i j k d
  change p.f u ∈ support m.red ↔ (u.1.2 ∈ if axisCoord u < 0 then l else r) ∧ u.2 = 0 at i
  change u.1.2 ∈ r0 ↔ x.1.2 = u.1.2 at k
  erw [j, k] at i
  refine d.supp_iff.trans (i.trans ?_)
  exact ⟨fun n => Prod.ext (Prod.ext rfl n.1) n.2.symm,
    fun n => ⟨show (B.line (axisCoord u)).1.2 = u.1.2 from
      congrArg (fun v : Solid => v.1.2) n, congrArg Prod.snd n.symm⟩⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
