import OAI.Geometry.DifferentialTopology.Surgery.DoublePointCharts

/-!
Keep disjoint pieces of the immersed caps, resolve their double points and obtain compatible
extensions by one grope stage.
-/

/-! Choose a common radius and retain the exterior of each disk. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace GropeFamily.DisjointResolutions

variable {V Y : Set ComplexPlanePair} {I : Type} {G : GropeFamily I V} {d : G.TipIndex→ChartMap}
  {l : StageKind}
variable (g : DisjointResolutions G d Y)

def pointsAt(j:G.TipIndex):Set (G.DoublePoint d):={b|(g.chart b).left.1=j}

def centerCoord(b : G.DoublePoint d) : ℂ := (g.chart b).left.2

lemma inj (j : G.TipIndex) : InjOn g.centerCoord (g.pointsAt j) := by
   intro b y a v e
   have t : (g.chart b).left = (g.chart a).left :=
     Prod.ext ((show (g.chart b).left.1 = j from y).trans
     (show (g.chart a).left.1 = j from v).symm) e
   exact Subtype.ext ((g.chart b).left_eq.symm.trans (t.symm ▸ (g.chart a).left_eq))

def patch {r : ℝ} (y : 0 < r) (b : G.DoublePoint d) : DiskPatch := ⟨g.centerCoord b, r, y⟩

structure UniformResolution (l : StageKind) (r : ℝ) (T : G.TipIndex→PuncturedDisk) : Prop where
    pos : 0 < r
    patches_eq : ∀j, (T j).patches = g.patch pos '' g.pointsAt j
    disk_subset : ∀b, ∀z : ℂ, ‖z‖ < r → (z, 0) ∈ (g.chart b).domain
    realizable : ∀b, ∀M ⊆ G.cappedSupport d, IsOpen (g.neighborhoods b\M)→
      (∀z : ℂ, z ≠ 0→‖z‖ < r→(g.chart b).chart (z, 0) ∉ M)→
      ∃h : GropeStage l, AgreesNearCircle h.surface.root.chart ((g.chart b).recenteredChart ∘ scaleBase r) ∧ h.offRoot ⊆ g.neighborhoods b\M

lemma exists_puncturedDisk [Finite I] (m : G.GenericCaps d) (j : G.TipIndex) :
   ∀ᶠr in 𝓝[>] (0 : ℝ), ∀e : 0 < r, ∃T : PuncturedDisk, T.patches = g.patch e '' g.pointsAt j := by
 have w : MapsTo g.centerCoord (g.pointsAt j) (ball 0 1) := by
    intro b h
    exact mem_ball_zero_iff.mpr (m.interior _ (g.chart b).left_mem (by rw[DoublePointChart.left_eq];exact b.property.2))
 have : Finite (G.DoublePoint d) := m.finite_doublePoints.to_subtype
 exact ((Surgery.exists_puncturedDisk (toFinite _) (g.inj j) w).filter_mono nhdsWithin_le_nhds).mono
       fun r a e => a _ (fun _ _ => ⟨rfl, le_rfl⟩)

lemma angle (b : G.DoublePoint d) : ∀ᶠr in 𝓝[>] (0 : ℝ),
    ∀z : ℂ, ‖z‖ < r → (z, 0) ∈ (g.chart b).domain := by
 obtain ⟨a, p, t⟩ := Metric.mem_nhds_iff.mp ((immersionAt_firstAxis _).smoothAt.cont
   ((g.chart b).isOpen.mem_nhds (show ((0 : ℂ), (0 : ℂ)) ∈ _ from (g.chart b).zero_mem)))
 filter_upwards[(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with _ i
 exact fun _ h => t (mem_ball_zero_iff.mpr (h.trans i))

lemma exists_uniformResolution [Finite I] (m : G.GenericCaps d) (l : StageKind) :
    ∃r T, g.UniformResolution l r T := by
 have : Finite (G.DoublePoint d) := m.finite_doublePoints.to_subtype
 have t :=
   fun (b : G.DoublePoint d) => realize_stage_in_complement l (W := G.cappedSupport d)
     (g.chart b).regular (g.chart b).isOpen
    ((g.chart b).thickeningAt m) (fun _ => (g.chart b).avoids_support) (g.admissible b).pos (g.isOpen b)
    (fun z s => ⟨(g.admissible b).mapsInto _ s, g.segment_subset _ (mem_image_of_mem _ s)⟩)
    (g.meridian b).compact (g.filling_subset _) (fun h =>
      (g.admissible b).endpoint_ne_center
       ((mem_singleton_iff.mp ((g.meridian b).meets ⟨(g.chart b).center_eq ▸ h, (g.chart b).center_mem⟩)).symm))
    (g.meridian b).killsLocalLoops
 obtain ⟨r, ⟨⟨u, x⟩, i⟩, y⟩ := ((((eventually_all.mpr t).and (eventually_all.mpr g.angle)).and
     (eventually_all.mpr (g.exists_puncturedDisk m))).and self_mem_nhdsWithin).exists
 choose T e using fun j => i j y
 exact ⟨_, _, y, e, x, u⟩

variable (d)

def retainedUnion(T : G.TipIndex→PuncturedDisk) : Set ComplexPlanePair :=
  G.support∪⋃j, d j '' zeroSection (T j).planarRegion

variable {d} {r : ℝ} {g} {T : G.TipIndex→PuncturedDisk}

lemma GenericCaps.isCompact_retainedDisk(j) (m : G.GenericCaps d) :
    IsCompact (d j '' zeroSection (T j).planarRegion) := by
   refine ((T j).isCompact_planarRegion.prod isCompact_singleton).image_of_continuousOn ?_
   rintro ⟨x, z⟩ ⟨y, rfl⟩
   exact (m.generic.regular (j, x) ⟨trivial, y.1⟩).smoothAt.cont.continuousWithinAt

lemma retainedUnion_sub : retainedUnion d T ⊆ G.cappedSupport d := by
 apply union_subset subset_union_left (iUnion_subset fun j => ?_ )

 rintro _ ⟨⟨x, z⟩, ⟨a, rfl⟩, rfl⟩
 exact Or.inr ⟨(j, x), ⟨trivial, a.1⟩, rfl⟩

lemma isOpen_diff [Finite I] (m : G.GenericCaps d) (o : IsOpen V) :
    IsOpen (V\retainedUnion d T) := by
  rw [retainedUnion, ←sdiff_sdiff]
  exact (G.isOpen_diff o).sdiff (isCompact_iUnion (fun j => GenericCaps.isCompact_retainedDisk j
        m)).isClosed

namespace UniformResolution
variable (s : g.UniformResolution l r T)
include s

lemma patch_mem(b : G.DoublePoint d) : g.patch s.pos b ∈ (T (g.chart b).left.1).patches :=
 (s.patches_eq _).symm ▸ mem_image_of_mem _ (show b ∈ _ from rfl)

lemma disk_notMem (b : G.DoublePoint d) (z : ℂ) (i : ‖z‖ < r) :
   (g.chart b).left.2 + z ∉ (T (g.chart b).left.1).planarRegion := by
 set u := r⁻¹ • z
 have w : ‖u‖ < 1 := by
    unfold u
    rw[norm_smul, norm_inv, inv_mul_lt_iff₀, Real.norm_eq_abs, abs_of_pos s.pos,
      mul_one]
    · exact i
    exact norm_pos_iff.mpr s.pos.ne'
 have e : (g.patch s.pos b).chart u = (g.chart b).left.2 + z := by
   exact congr_arg _ (smul_inv_smul₀ s.pos.ne' z)
 rw[←e]
 intro n
 exact w.not_ge (((T _).near_patch_iff (s.patch_mem b) (w.le.trans one_le_two)).mp n.2)

lemma center_notMem(b : G.DoublePoint d) :
    (g.chart b).left.2 ∉ (T (g.chart b).left.1).planarRegion := by
 simpa using s.disk_notMem b 0 (by simpa using s.pos)

lemma avoids_retained (b : G.DoublePoint d) (z : ℂ) (w : z ≠ 0) (i : ‖z‖ < r) :
    (g.chart b).chart (z, 0) ∉ retainedUnion d T := by
 have a := (g.chart b).sheets_iff _ (s.disk_subset _ _ i)
 rintro (m|m)
 · exact a.1.2 m
 obtain ⟨j, ⟨x, y⟩, ⟨u, rfl⟩, p⟩ := mem_iUnion.mp m
 rcases a.2.2 (j,x) ⟨trivial,u.1⟩ p with ⟨_,h⟩|⟨n,_⟩
 · cases h
   exact s.disk_notMem _ _ i u
 exact w n

lemma injective_interior (m : G.GenericCaps d)
    {p q : G.TipIndex× ℂ}
    (i : p.2 ∈ (T p.1).planarRegion)(j : q.2 ∈ (T q.1).planarRegion)
    (u : ‖p.2‖ < 1)
    (e : diskMap d p = diskMap d q) : p = q := by
 by_contra w
 have a : p ∈ indexedDisks (univ : Set G.TipIndex) := ⟨trivial, i.1⟩
 have b : q ∈ indexedDisks (univ : Set G.TipIndex) := ⟨trivial, j.1⟩
 have h := (m.iff a).mpr u
 let z : G.DoublePoint d := ⟨_, ⟨_, a, _, b, w, rfl, e.symm⟩, h⟩
 apply s.center_notMem z
 rcases (m.generic.ordinary a b w h e).2 _ (g.chart z).left_mem (g.chart z).left_eq with t|t
 · rw[t]; exact i
 rw[t];exact j

lemma regular_planar (m : G.GenericCaps d) (j : G.TipIndex) :
    InjectiveRegularOn (d j) (zeroSection (T j).planarRegion) := by
 constructor
 · rintro ⟨x, y⟩ ⟨w, rfl⟩
   exact m.generic.regular (j, x) ⟨trivial, w.1⟩
 rintro ⟨x, u⟩ ⟨a, rfl⟩ ⟨y, v⟩ ⟨b, rfl⟩ n
 rcases (mem_closedUnitDisk.mp a.1).eq_or_lt with w|w
 · rcases (mem_closedUnitDisk.mp b.1).eq_or_lt with t|t
   · have c : rootCircle (x, 0) := rootCircle_unitCircleSet (mem_unitCircleSet.mpr w)
     have d : rootCircle (y, 0) := rootCircle_unitCircleSet (mem_unitCircleSet.mpr t)
     exact (G.tip j).regular.inj c d (Eq.trans ((m.agrees j).eqOn c).symm
        (Eq.trans n ((m.agrees j).eqOn d)))
   exact Prod.ext (congr_arg Prod.snd (s.injective_interior m (p := (j, y))
         (q := (j, x)) b a t n.symm).symm) rfl
 exact Prod.ext (Prod.mk.inj (s.injective_interior m (p := (j, x)) (q := (j, y)) a b w n)).2 rfl

end UniformResolution

def retained (d : G.TipIndex→ChartMap) (T : G.TipIndex→PuncturedDisk) (j : G.TipIndex) :
    Set ComplexPlanePair :=
  d j '' zeroSection ((T j).planarRegion\unitCircleSet)

lemma norm_lt_one {z : ℂ} {j : G.TipIndex} (w : z ∈ (T j).planarRegion\unitCircleSet) : ‖z‖ < 1 :=
  lt_of_le_of_ne (mem_closedUnitDisk.mp w.1.1) (mt mem_unitCircleSet.mpr w.2)

lemma retainedUnion_j(j : G.TipIndex) : d j '' zeroSection (T j).planarRegion ⊆ retainedUnion d T :=
   fun _ x => Or.inr (mem_iUnion.mpr ⟨j, x⟩)

lemma otherIndices_sub(j : G.TipIndex) : retained d T j ⊆ retainedUnion d T :=
   (image_mono (prod_mono sdiff_subset Subset.rfl)).trans (retainedUnion_j j)

lemma retained_subset (m : G.GenericCaps d) (j : G.TipIndex) : retained d T j ⊆ V\G.support := by
   rintro _ ⟨⟨x, _⟩, ⟨w, rfl⟩, rfl⟩
   exact (m.diskCaps j).interior _ (norm_lt_one w)

lemma UniformResolution.pairwise_disjoint (s : g.UniformResolution l r T) (m : G.GenericCaps d) :
    Pairwise (_root_.Disjoint on retained d T) := by
   refine fun j k n => disjoint_left.mpr ?_
   rintro _ ⟨⟨x, _⟩, ⟨w, rfl⟩, rfl⟩ ⟨⟨y, _⟩, ⟨z, rfl⟩, h⟩
   exact n (Prod.mk.inj (s.injective_interior m (p := (j, x)) (q := (k, y)) w.1 z.1
         (norm_lt_one w) h.symm)).1

end GropeFamily.DisjointResolutions

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace GropeFamily

variable {I : Type} {V Y : Set ComplexPlanePair} {G : GropeFamily I V} {d : G.TipIndex→ChartMap}
         {g : DisjointResolutions G d Y}{l : StageKind}{r : ℝ}{T : G.TipIndex→PuncturedDisk}

namespace DisjointResolutions

def fillingDomain (g : DisjointResolutions G d Y) (T : G.TipIndex→PuncturedDisk) (j : G.TipIndex) :
    Set ComplexPlanePair :=
  retained d T j ∪ (⋃b ∈ g.pointsAt j, g.neighborhoods b \ retainedUnion d T)

lemma diff_subset_complement (b : G.DoublePoint d) :
    g.neighborhoods b \ retainedUnion d T ⊆ V\G.support :=
  sdiff_subset_sdiff ((g.killsNearbyLoops b).subset) subset_union_left

lemma free_subset_complement (m : G.GenericCaps d) (j : G.TipIndex) :
    g.fillingDomain T j ⊆ V\G.support :=
  union_subset (retained_subset m j) (iUnion₂_subset fun _ _ => g.diff_subset_complement _)

lemma avoids_retained (j) (b : G.DoublePoint d) :
    _root_.Disjoint (g.neighborhoods b\retainedUnion d T) (retained d T j) :=
   disjoint_left.mpr fun _ a z=>a.2 <| otherIndices_sub _ z

lemma UniformResolution.disjoint_domains (e : g.UniformResolution l r T) (m : G.GenericCaps d) :
    Pairwise (_root_.Disjoint on g.fillingDomain T) := by
 intro j k n
 change _root_.Disjoint (g.fillingDomain T j) (g.fillingDomain T k)
 rw[fillingDomain, fillingDomain, disjoint_union_left, disjoint_union_right]
 refine ⟨⟨e.pairwise_disjoint m n, disjoint_iUnion₂_right.mpr fun _
       _ => (g.avoids_retained _ _).symm⟩,
     disjoint_iUnion₂_left.mpr fun a i => disjoint_union_right.mpr
       ⟨g.avoids_retained _ _, disjoint_iUnion₂_right.mpr fun b h => ?_⟩⟩
 cases eq_or_ne a b
 · subst b
   exact (n ((show (g.chart a).left.1 = j from i).symm.trans h)).elim
 exact (g.disjoint ‹_›).mono sdiff_subset sdiff_subset

namespace UniformResolution

lemma realize_all [Finite I]
    (e : g.UniformResolution l r T) (m : G.GenericCaps d)(o : IsOpen V) :
    ∀j : G.TipIndex, ∃w : GropeStage l, AgreesNearCircle w.surface.root.chart (G.tip j).chart ∧
       w.offRoot ⊆ g.fillingDomain T j ∧ KillsNearbyLoops V w.support := by
 choose z h f using fun b => e.realizable b _ retainedUnion_sub
   (isOpen_diff_of_subset (DisjointResolutions.isOpen_diff m o) (g.isOpen b) (g.killsNearbyLoops b).subset)
   (e.avoids_retained b)
 intro j

 -- Disk patches at marked points.
 have p : InjOn (g.patch e.pos) (g.pointsAt j) :=
   fun _ i _ v y => g.inj j i v (congrArg DiskPatch.center y)
 obtain ⟨q, c⟩ : ∃q : DiskPatch→GropeStage l, ∀b ∈ g.pointsAt j, q (g.patch e.pos b) = z b := by
   classical
   let q (p : DiskPatch) :=
     if m : p ∈ g.patch e.pos '' g.pointsAt j then z (Classical.choose m) else Classical.arbitrary _
   refine ⟨q, fun b i => ?_⟩
   have x := mem_image_of_mem i (f := g.patch e.pos)
   obtain ⟨u, v⟩ := Classical.choose_spec x
   unfold q;rw[dite_eq_left x, p u i v]

 have y {p : DiskPatch}(t : p ∈ (T j).patches) : p ∈ g.patch e.pos '' g.pointsAt j :=
   e.patches_eq j ▸ t
 have a : GropeStage.CompatibleCharts (T j) q (d j) := by
   refine ⟨e.regular_planar m j, (m.agrees j).left_untwisted, ?_, ?_, ?_⟩
   · intro _ t
     obtain ⟨b, i, rfl⟩ := y t
     rw[c _ i, ←(show _ = j from i)]
     exact (h b).sym
   · intro _ t
     obtain ⟨b, i, rfl⟩ := y t
     rw[c _ i]
     exact disjoint_right.mpr fun _ k u => (f _ k).2 (retainedUnion_j _ u)
   intro u t v k n
   obtain ⟨b, i, rfl⟩ := y t
   obtain ⟨a, v, rfl⟩ := y k
   change _root_.Disjoint (q _).offRoot (q _).offRoot
   rw[c _ i, c _ v]
   exact (g.disjoint (mt (congrArg _) n)).mono
     ((f _).trans sdiff_subset) ((f _).trans sdiff_subset)
 obtain ⟨w, x, t, u⟩ := a.exists_glued_stage
 have si : w.offRoot ⊆ g.fillingDomain T j := by
    rw[t]
    refine union_subset subset_union_left (iUnion₂_subset fun z m => ?_ )
    obtain ⟨b, i, rfl⟩ := y m
    rw[c _ i]
    exact fun _ v => Or.inr (mem_iUnion₂.mpr ⟨_, i, f b v⟩)

 have same := x.chain (m.agrees j)
 refine ⟨_, same, si, w.killsNearbyLoops o ?_ ?_⟩
 · rw[w.support_eq_union, same.Z_eq]
   exact union_subset ((si.trans (g.free_subset_complement m j)).trans sdiff_subset)
       ((G.tip_subset j).trans G.support_subset)
 intro v
 obtain ⟨p, t, z⟩ := u v.1
 obtain ⟨b, i, rfl⟩ := y t
 rw[c _ i] at z
 have r : range (w.boundaryAt v).circle ⊆ g.neighborhoods b := by
   rw[←FramedLoop.image_eq_range]
   exact (z.trans (f b)).trans sdiff_subset
 exact (g.killsNearbyLoops b).boundsIn ⟨(w.boundaryAt v).cont, fun _ => r (mem_range_self _)⟩
end UniformResolution

end DisjointResolutions
end GropeFamily

lemma MeridianFilling.extend_surface {V W K L : Set ComplexPlanePair} {x : ComplexPlanePair}
  (t : MeridianFilling V W x K)
  (a : ∀ᶠy in 𝓝 x, y ∈ L ↔ y ∈ W)
  (c : IsOpen (V\W)) (i : IsOpen (V\L))
  (e : K∩L ⊆ W) :
    MeridianFilling V L x K := by
 apply t.congrOn
 intro y m
 by_cases h : y ∈ W
 · have h := mem_singleton_iff.mp (t.meets ⟨m, h⟩)
   exact h.symm ▸ a
 filter_upwards[c.mem_nhds ⟨t.killsNearbyLoops.subset m, h⟩,
   i.mem_nhds ⟨t.killsNearbyLoops.subset m, fun k => h (e ⟨m, k⟩)⟩]
   using fun _ j k => iff_of_false k.2 j.2

lemma PreservesFillings.trans {U V A}
    (d : PreservesFillings U V) (e : PreservesFillings V A) : PreservesFillings U A :=
 ⟨d.subset.trans e.subset, fun _ i r => d.lift _ i (e.lift _ (i.mono d.subset) r)⟩

namespace GropeFamily.DisjointResolutions
variable {I : Type} {V Y : Set ComplexPlanePair} {G : GropeFamily I V} {d : G.TipIndex→ChartMap}
         {g : DisjointResolutions G d Y}{l : StageKind}{r : ℝ}{T : G.TipIndex→PuncturedDisk}

variable {H : GropeFamily I V}

lemma positiveFiber_free(i : G.TipIndex) :
    g.fillingDomain T i ⊆ G.cappedSupport d ∪⋃b, g.neighborhoods b :=
  union_subset ((otherIndices_sub i).trans (retainedUnion_sub.trans subset_union_left))
   (iUnion₂_subset fun j _ => fun _ z => Or.inr (mem_iUnion.mpr ⟨j, z.1⟩))

lemma exteriorCondition [Finite I]
   (m : G.GenericCaps d)(k : H.Disjoint)
   (q : ∀i, (H i).collar.openCollar = (G i).collar.openCollar)
   (o : IsOpen V)(u : IsOpen (V\Y))
   (l : H.support ⊆ G.cappedSupport d ∪⋃b, g.neighborhoods b)
   (y : _root_.Disjoint (G.cappedSupport d) Y)(d : PreservesFillings (V\Y) V)(w :
       KillsCompactLoops V H.support) :
   H.ExteriorCondition Y := by
 have v : _root_.Disjoint H.support Y :=
   (disjoint_union_left.mpr ⟨y, disjoint_iUnion_left.mpr g.avoids⟩).mono_left l
 refine ⟨k, u, v, w, PreservesFillings.trans (k.propagation.preservesFillings u
       (isOpen_diff_of_subset (H.isOpen_diff o) u sdiff_subset)
    (subset_sdiff.mpr ⟨H.support_subset, v⟩) ?_) d⟩

 intro i
 obtain ⟨x, t, K, h, e, f⟩ := g.collar_fillings i
 rw[q i]
 refine ⟨x, MeridianFilling.trivialMeridiansAt (V := V) ?_ u (subset_sdiff.mpr
       ⟨h.killsNearbyLoops.subset, f⟩), t⟩
 have b := k.propagation.area i
 rw[q i] at b
 refine h.extend_surface ?_ (m.isOpen_diff o) (H.isOpen_diff o) ?_
 · exact ((b _ t).and (m.propagation.area i _ t)).mono fun _ p => p.1.trans p.2.symm

 rintro z ⟨a, j⟩
 exact (l j).resolve_right (disjoint_left.mp (disjoint_iUnion_right.mpr e) a)

end GropeFamily.DisjointResolutions
namespace GropeFamily

theorem GenericCaps.exists_one_stage_extensions {I : Type}[Finite I] {V} {G : GropeFamily I V}
    {d : G.TipIndex→ChartMap}
    (m : G.GenericCaps d)
    (old : KillsCompactLoops V G.support)
    {S : Set (Set ComplexPlanePair)}
    (h : FillingRegions V (G.cappedSupport d) S)
    (p : FinitelyFillable V (G.cappedSupport d) S (regularSheetLocus (G.cappedSupport d)))
    (a : ∀Y ∈ S, PreservesFillings (V\Y) V)
    (l : StageKind) :
    ∃Y ∈ S, ∃z : G.TipIndex→Grope, ∃b : G.CompatibleExtensions z, (∀j, (z j).HasStages [l]) ∧
      b.grow.ExteriorCondition Y := by
 obtain ⟨Y, v, ⟨g⟩⟩ := m.disjointResolutions h p
 obtain ⟨r, T, e⟩ := g.exists_uniformResolution m l
 choose t w f d1 using e.realize_all m h.isOpen
 let z j := Grope.singleStage (t j)
 have i j : (z j).offRoot ⊆ g.fillingDomain T j := (Grope.singleStage_offRoot (t j)).symm ▸ f j
 have b : G.CompatibleExtensions z := ⟨m.disjoint, fun _ => Grope.singleStage_embedded _, w,
     fun j => (i _).trans (g.free_subset_complement m j),
     fun _ _ n => (e.disjoint_domains m n).mono (i _) (i _)⟩

 refine ⟨Y, v, z, b, fun _ => Grope.singleStage_hasStages _,
    g.exteriorCondition m b.disjoint_extensions (fun _ => rfl) h.isOpen (h.isOpen_compl _ v) ?_ (h.disjoint _ v) (a _ v)
     (b.killsCompactLoops h.isOpen old (fun j => (Grope.singleStage_W (t j)).symm ▸ d1 j))⟩
 rw[b.support_eq_union_offRoot]
 exact union_subset (subset_union_left.trans subset_union_left)
    (iUnion_subset fun _ => (i _).trans (g.positiveFiber_free _))

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def centeredSquare := rect halfRange halfRange

lemma centeredSquare_eq : centeredSquare = closedBall (0 : RealPlane) (1/2) := by
 simpa only[Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add, radiusRange, centeredSquare,
     halfRange] using
     rect_ball (show (0 : ℝ) < 1/2 by norm_num) 0

lemma isCompact_centeredSquare : IsCompact centeredSquare :=
  centeredSquare_eq ▸ isCompact_closedBall ..

lemma centeredSquare_zero : (0 : RealPlane) ∈ centeredSquare :=
  centeredSquare_eq ▸ mem_closedBall_self (by norm_num)

lemma centeredSquare_interiorPunctures :
    InteriorPunctures (puncturedPlane centeredSquare) {0} halfRange halfRange :=
   ⟨by norm_num [halfRange, rectInterior, OrientedInterval.interior], fun _ i => ⟨i.1, by simpa using i.2⟩⟩

structure PuncturedSquare (W : Set ComplexPlanePair) (x : ComplexPlanePair)
    (f : RealPlane→ComplexPlanePair) :
    Prop where
 continuousOn : ContinuousOn f centeredSquare
 center_eq : f 0 = x
 avoids : MapsTo f (puncturedPlane centeredSquare) Wᶜ
 smoothAt : SmoothAt f 0
 transverse : ∃μ, NormalCoordinate Wᶜ μ x ∧ RegularAt (μ∘f) 0

variable {W B A K : Set ComplexPlanePair} {x : ComplexPlanePair} {f : RealPlane→ComplexPlanePair}

namespace PuncturedSquare

lemma meets_only_center (p : PuncturedSquare W x f) : (f '' centeredSquare)∩W ⊆ {x} := by
 rintro _ ⟨⟨z, w, rfl⟩, h⟩
 rw[show z = 0 from not_not.mp fun v => p.avoids ⟨w, v⟩ h, p.center_eq]
 exact rfl

def KillsMeridiansAt (U : Set ComplexPlanePair) (f : RealPlane→ComplexPlanePair) : Prop :=
  ∀{G : Type}[Group G]{H : (Time→ComplexPlanePair)→G},
  PathCharacter U H→ circuit (fun p => H (f∘p)) halfRange halfRange = 1

lemma trivialMeridiansAt
  (p : PuncturedSquare W x f)
  (a : A∈𝓝 x)(m : MapsTo f centeredSquare A)
  (s : RegularSheetAt W x)
  (t : KillsMeridiansAt (A\W) f) :
  TrivialMeridiansAt A W x := by
 obtain rfl := p.center_eq
 obtain ⟨u, y, z⟩ := p.transverse
 have d : NormalCoordinate (A\W) u (f 0) := ⟨y.smoothAt, y.surjectiveDeriv, y.zero, by
    filter_upwards [a, y.outside_iff] with w g d
    exact (not_congr (and_iff_right g)).trans d⟩
 obtain ⟨k, _, _, _, j, v⟩ := d.exists_inverseChart (complexPlanePair_localDim _)

 refine ⟨s, m centeredSquare_zero, fun h => v.locallyTrivial h j d.notMem p.smoothAt z
     (Eventually.frequently ?_)⟩
 rename_i G _ H
 let l :=
   h.pullback (p.continuousOn.mono (show puncturedPlane centeredSquare ⊆ _ from sdiff_subset))
     (fun _ i => ⟨m i.1, p.avoids i⟩)
 have g := t h
 filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0 : ℝ) <
         1/2 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with r (b : 0 < r) w
 obtain ⟨_, _, q⟩ :=
   contour_transportValues l centeredSquare_interiorPunctures r b
     ((closedBall_subset_closedBall w).trans (le_of_eq centeredSquare_eq.symm))
 rw[q] at g
 exact MulEquiv.injective _ (g.trans (map_one _).symm)

lemma meridianFilling {V : Set ComplexPlanePair}
   (p : PuncturedSquare W x f)
   (s : RegularSheetAt W x)
   (o : IsOpen V) (i : IsOpen (V\W))
   (m : MapsTo f centeredSquare K)
   (c : IsCompact K)
   (b : KillsNearbyLoops V K)
   (y : K∩W ⊆ f '' centeredSquare)
   (h : KillsMeridiansAt (K\W) f) :
    MeridianFilling V W x K := by
 refine ⟨s, p.center_eq ▸ m centeredSquare_zero, c, b, fun _ t => p.meets_only_center ⟨y t, t.2⟩,
    KillsLocalLoops.of_inter ?_ b.subset o⟩
 intro T u k v
 apply (p.trivialMeridiansAt (u.mem_nhds <|k (p.center_eq ▸ m centeredSquare_zero))
    (m.mono_right k) s ?_).exists_trivial_nhds u (isOpen_diff_of_subset i u v)
 exact fun d => h (d.mono (sdiff_subset_sdiff_left k))

lemma fillable_of_trivialTransport
   {K : Set ComplexPlanePair}
   (p : PuncturedSquare W x f)
   (m : MapsTo f centeredSquare K)
   (h : TrivialTransport (K\W) (f ∘ contour halfRange halfRange)) :
   KillsMeridiansAt (K\W) f := fun {_} {_} {_} g =>
    (contour_val (g.pullback (p.continuousOn.mono sdiff_subset)
       (show MapsTo f (puncturedPlane centeredSquare) _ from fun _ t => ⟨m t.1, p.avoids t⟩)) centeredSquare_interiorPunctures.supported_boundary).symm.trans
      (h _ g)

lemma attachingMap_by
   {μ : ComplexPlanePair→RealPlane} (w : SmoothAt f 0)
   (s : SmoothAt μ (f 0))
   (z : μ (f 0) = 0)
   (p : ∀ᶠy in 𝓝 (f 0), y ∈ W ↔ μ y = 0)
   (t : RegularAt (μ∘f) 0) :
   ∃μ, NormalCoordinate Wᶜ μ (f 0) ∧ RegularAt (μ∘f) 0 := by
 refine ⟨μ, ⟨s, ?_, z, p.mono fun _ e => not_not.trans e⟩, t⟩
 intro y m
 obtain ⟨u, v⟩ := t.surjectiveDeriv y m
 rw [d_comp w s] at v
 exact ⟨_, v⟩

lemma attachingMap_on {X : Type}[TopologicalSpace X][SmoothRetract X]
   {χ : X→ComplexPlanePair}
   {μ : X→RealPlane} {e : RealPlane→X}
   (c : RegularAt χ (e 0))
   (v : ∀ᶠy in 𝓝 (e 0), χ y ∈ W ↔ μ y = 0)
   (w : SmoothAt e 0)
   (s : SmoothAt μ (e 0))
   (z : μ (e 0) = 0)
   (q : RegularAt (μ∘e) 0) :
   ∃n, NormalCoordinate Wᶜ n (χ (e 0)) ∧ RegularAt (n∘(χ∘e)) 0 := by
 obtain ⟨h, u⟩ := c.smoothInverseAt
 apply attachingMap_by (μ := μ∘h) (w.compWith c.smoothAt) (u.smooth_inverse.compWith
     (u.left_apply.symm ▸ s))
    (show μ (h (χ (e 0))) = 0 by rw[u.left_apply, z])
 · filter_upwards[u.right, u.smooth_inverse.cont.eventually
       (show ∀ᶠy in 𝓝 (h (χ (e 0))), _ from u.left_apply.symm ▸ v)] with _ e b
   exact Iff.trans (iff_of_eq <| congr_arg (·∈W) e.symm) b
 exact q.congr ((w.cont.eventually u.left).mono (fun _ i => congr_arg μ i))

end PuncturedSquare

def centeredCircleParam(s : ℝ) := circleParam (1/2+s)

@[simp] lemma centeredCircleParam_right : centeredCircleParam halfRange.right = 1 := by
  norm_num [centeredCircleParam, halfRange]

@[simp] lemma centeredCircleParam_left : centeredCircleParam halfRange.left = 1 := by
  norm_num [centeredCircleParam, halfRange]

@[simp] lemma centeredCircleParam_path(t) :
    centeredCircleParam (halfRange.param t) = paramLoop t := by
   rw[centeredCircleParam, show 1/2+halfRange.param t = t.val from by unfold halfRange OrientedInterval.param;ring]
   rfl

namespace PuncturedSquare
/-- Parametrize the cylinder by a square. -/
lemma fillable_of_cylinder {c : UnitCircle→ℝ→ComplexPlanePair}
   (e : ∀z, f z = c (centeredCircleParam z.1) z.2)
   (l : BoundsIn A (fun v => c v halfRange.left))
   (r : BoundsIn A (fun v => c v halfRange.right)) :
   KillsMeridiansAt A f := by
 intro _ _ _ h
 have x := l.trivialTransport _ h
 have y := r.trivialTransport _ h
 simp only [circleLoop, comp_def] at x y
 simp [circuit, comp_def, e, horizontalPath, verticalPath, x, y]

lemma trivial_circuit {c : TwoTorus→ComplexPlanePair}
   (e : ∀z, f z = c (centeredCircleParam z.1, centeredCircleParam z.2))
   {G : Type}[Group G]{H : (Time→ComplexPlanePair)→G}
   (h : Commute (H (circleLoop (fun z => c (z, 1)))) (H (circleLoop (fun z => c (1, z))))) :
   circuit (fun p => H (f∘p)) halfRange halfRange = 1 := by
 have d := h.eq
 simp only [circleLoop, comp_def] at d
 simp [circuit, comp_def, e, horizontalPath, verticalPath]
 rw [d];group

end PuncturedSquare

end

end OAI.Geometry.DifferentialTopology.Surgery
