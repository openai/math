import OAI.Geometry.DifferentialTopology.Surgery.GropeCollars
import OAI.Geometry.DifferentialTopology.Surgery.RealizingStages

/-!
Perturb the disk caps of a family of gropes into general position and attach compatible new stages
at their tips.
-/

/-! Terminal caps in general position. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma edgeless_of_diskCap {J : Type} {d : J→ChartMap} {V : Set ComplexPlanePair}
    (a : ∀i, Disjoint (d i '' rootCircle) V) : InteriorIn d univ V := fun p x h =>
  lt_of_le_of_ne (mem_closedUnitDisk.mp x.2) fun e => disjoint_right.mp (a p.1) h
    ⟨_, rootCircle_unitCircleSet (mem_unitCircleSet.mpr e), rfl⟩

lemma EmbeddedCollars.finite_doubleValues {J : Type}[Finite J] {d : J→ChartMap}
    {V : Set ComplexPlanePair} {r : ℝ}
    (i : EmbeddedCollars d r V)(v : r < 1)
    (p : ∀j, DiskCap (d j) V)
    (a : GenericDisks d univ V) :
   (doublePoints d univ∩V).Finite := by
 let A:=⋃j, coreDisk (d j) '' complexDisk r
 have y : complexDisk r ⊆ closedUnitDisk :=
   fun _ m => mem_closedUnitDisk.mpr ((complexDisk_mem.mp m).trans v.le)
 have k : IsCompact A := isCompact_iUnion fun j => (isCompact_complexDisk r).image_of_continuousOn
    ((a.cont (mem_univ j)).mono y)
 have e : A ⊆ V := iUnion_subset fun j => image_subset_iff.mpr fun _ m => (p j).interior _
      ((complexDisk_mem.mp m).trans_lt v)
 refine (a.finite_doublePoints (disjoint_left.mpr fun _ m n=>m.2 <| e n) k.isClosed).subset ?_
 rintro x ⟨m, h⟩
 refine ⟨m, ?_⟩
 by_contra n
 have l : ∀p ∈ indexedDisks (univ : Set J), diskMap d p = x→p ∈ collarSamples J r := by
    intro p j v

    refine ⟨trivial, (lt_of_not_ge (show ¬‖p.2‖ ≤ r from ?_)).le, mem_closedUnitDisk.mp j.2⟩
    exact fun z => n (mem_iUnion.mpr ⟨p.1, p.2, complexDisk_mem.mpr z, v⟩)
 obtain ⟨p, t, q, u, w, d, c⟩ := m
 exact w (i _ (l _ t d) _ (l _ u c) (d ▸ h) (d.trans c.symm))

variable {I : Type} {V U Y : Set ComplexPlanePair}

namespace GropeFamily
variable {G : GropeFamily I V}

/-- Each cap agrees with its prescribed germ at the tip. Its interior may meet itself and other
caps. -/
structure GenericCaps (G : GropeFamily I V) (d : G.TipIndex→ChartMap) : Prop where
 disjoint : G.Disjoint
 generic : GenericDisks d univ (V\G.support)
 agrees : ∀j, AgreesNearCircle (d j) (G.tip j).chart
 diskCaps : ∀j, DiskCap (d j) (V\G.support)

def cappedSupport (G : GropeFamily I V) (d : G.TipIndex→ChartMap) : Set ComplexPlanePair :=
  G.support∪diskUnion d univ

def doublePoints (G : GropeFamily I V) (d : G.TipIndex→ChartMap) : Set ComplexPlanePair :=
  Surgery.doublePoints d univ∩ (V\G.support)

namespace GenericCaps
variable {d h : G.TipIndex→ChartMap} (b : G.GenericCaps d)
include b

lemma interior : InteriorIn d univ (V\G.support) := edgeless_of_diskCap fun j =>
  (b.agrees j).image_eq.symm ▸ disjoint_left.mpr fun _ x y=> y.2 <| G.tip_subset _ x

lemma finite_doublePoints [Finite I] : (G.doublePoints d).Finite := by
 obtain ⟨_, y, w⟩ := ((intact_eventually (V := V\G.support) b.agrees b.disjoint.separated_tips
   (fun i=>disjoint_left.mpr fun _ m n=>n.2 <| G.tip_subset _ m)).filter_mono
    (nhdsWithin_le_nhds (s := Iio 1)) |>.and self_mem_nhdsWithin).exists
 exact y.finite_doubleValues w b.diskCaps b.generic

lemma iff {p : G.TipIndex× ℂ} (m : p ∈ indexedDisks univ) :
   diskMap d p ∈ V\G.support ↔ ‖p.2‖ < 1 := ⟨b.interior _ m, (b.diskCaps p.1).interior p.2⟩

lemma boundary_mem {j : G.TipIndex} {x : ℂ} (h : ‖x‖ = 1) : coreDisk (d j) x ∈ (G.tip j).image :=
   (((b.agrees j).eqOn (rootCircle_unitCircleSet (mem_unitCircleSet.mpr h))).symm ▸
    mem_image_of_mem _ (rootCircle_unitCircleSet (mem_unitCircleSet.mpr h)) : d j (x, 0) ∈ _)

lemma sub : diskUnion d univ ⊆ V := by
   rintro _ ⟨p, x, rfl⟩
   rcases (mem_closedUnitDisk.mp x.2).eq_or_lt with h|h
   · exact G.support_subset (G.tip_subset _ (b.boundary_mem h))
   exact ((b.iff x).mpr h).1

lemma support_subset : G.cappedSupport d ⊆ V := union_subset G.support_subset b.sub

lemma isCompact_caps [Finite I] : IsCompact (diskUnion d univ) := b.generic.compact

lemma isOpen_diff [Finite I] (o : IsOpen V) : IsOpen (V\G.cappedSupport d) := by
 rw [cappedSupport, ←sdiff_sdiff]; exact (G.isOpen_diff o).sdiff (b.isCompact_caps.isClosed)

lemma update
    (t : RelativeReplacement d h univ U)
    (u : U ⊆ V\G.support)
    (q : GenericDisks h univ U) :
   G.GenericCaps h := by
 have s (j : G.TipIndex) : AgreesNearCircle (h j) (d j) := by
   refine eventually_nhdsSet_iff_forall.mpr ?_
   rintro _ ⟨x, rfl⟩
   have e : indexedDisks univ (j, x.val) := ⟨trivial, circle_mem_disk x⟩
   exact t.agrees_outside_source _ e
      (mt (fun w => (b.iff e).mp (u w)) (by simp))
 refine ⟨b.disjoint, t.replace b.generic q, fun j => (s j).chain (b.agrees j), ?_⟩
 intro j
 constructor
 · rintro ⟨z, _⟩ ⟨m, rfl⟩
   exact q.regular (j, z) ⟨trivial, m⟩
 intro x m
 have e : indexedDisks univ (j, x) := ⟨trivial, mem_closedUnitDisk.mpr m.le⟩
 by_cases l : diskMap h (j, x) ∈ U
 · exact u l
 change diskMap h (j, x) ∈ V\G.support
 rw[←(t.agrees_outside_target _ e l).eq]; exact (b.iff e).mpr m

lemma boundsIn(j : G.TipIndex) : BoundsIn (diskUnion d univ) (G.tip j).circle := by
 rw[FramedLoop.circle, ←(b.agrees j).rootParam_eq]
 exact show BoundsIn _ (circleRestriction (coreDisk (d j))) from BoundsIn.of_disk
    (fun x m => ⟨(j, x), ⟨trivial, m⟩, rfl⟩) (b.generic.cont (mem_univ _))

lemma root_bounds (i : I) : BoundsIn (G.cappedSupport d) (G i).collar.root.circle := by
 rw[←(G i).root_agrees.circle_eq]
 exact (G i).embedded.root_bounds (((G i).grope.seams_in.trans (G i).grope_subset).trans
    ((G.grope_subset i).trans subset_union_left))
    (fun j => (b.boundsIn ⟨i, j⟩).mono subset_union_right)

end GenericCaps

variable {d : G.TipIndex→ChartMap}

lemma Disjoint.exists_caps [Finite I]
    (a : G.Disjoint)
    (u : U ⊆ V\G.support) (o : IsOpen U)
    (p : ∀i, ∃f, AgreesNearCircle f (G.tip i).chart ∧ DiskCap f U) :
   ∃d, G.GenericCaps d ∧ (∀p ∈ indexedDisks univ, ‖p.2‖ < 1→diskMap d p ∈ U) := by
 choose g y f using p
 have n := intact_eventually (V := U) y a.separated_tips (fun i =>
     disjoint_left.mpr fun _ m t => (u t).2 (G.tip_subset _ m))

 obtain ⟨_, ⟨i, w⟩, e⟩ :=
   (((eventually_gt_nhds (zero_lt_one' ℝ)).and n).filter_mono
        (nhdsWithin_le_nhds (s := Iio 1)) |>.and self_mem_nhdsWithin).exists
 obtain ⟨d, j, s, m⟩ := w.perturb i e o f
 have h k : AgreesNearCircle (d k) (G.tip k).chart := (s k).chain (y k)
 have q : ∀p ∈ indexedDisks univ,‖p.2‖ < 1→diskMap d p ∈ U := fun p _ => (m p.1).interior _
 have r : InteriorIn d univ (V\G.support) := edgeless_of_diskCap fun i =>
    (h i).image_eq.symm ▸ disjoint_left.mpr fun _ x y=> y.2 <| G.tip_subset _ x
 refine ⟨d, ⟨a, ⟨j.regular, fun {_ _} x y z v => j.ordinary x y z (q _ x (r _ x v))⟩, h, fun i =>
    ⟨(m i).regular,fun _ t=>u <| (m i).interior _ t⟩⟩,q⟩

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y K L V U : Set ComplexPlanePair}

lemma KillsNearbyLoops.mono_source {X : Type}[TopologicalSpace X] {U V K : Set X}
    (w : KillsNearbyLoops U K) (v : V ⊆ K) : KillsNearbyLoops U V := by
 obtain ⟨w, o, i, r⟩ := w;exact ⟨_, o, v.trans i, r⟩

/-- Every compact subset has a neighborhood whose loops are trivial in the ambient region. -/
def KillsCompactLoops (V X : Set ComplexPlanePair) : Prop :=
  ∀K, K ⊆ X→ IsCompact K→KillsNearbyLoops V K

lemma isCompact_inter_of_isOpen_diff
   (p : IsOpen (V\X))(k : IsCompact K)(u : K ⊆ V) :
    IsCompact (K∩X) := by
 convert k.diff p using 1; grind

lemma KillsCompactLoops.adjoin
    (p : IsOpen (V\X)) (v : X ⊆ V)
    (w : KillsCompactLoops V X) (k : IsCompact K) (a : KillsNearbyLoops V K)
    (i : IsPreconnected (X∩K)) :
   KillsCompactLoops V (X∪K) := by
 have t:K⊆V:= by obtain ⟨_,-,l,r,-⟩:=a;exact l.trans r
 intro A m k'
 let P := (A∪K)∩X
 have h : IsCompact P := isCompact_inter_of_isOpen_diff p (k'.union k)
   (union_subset (m.trans (union_subset v t)) t)
 have e:P∩K=X∩K:=by grind
 exact (KillsNearbyLoops.union h k (e.symm ▸ i) (w _ inter_subset_right h) a).mono_source (by grind)

lemma KillsCompactLoops.join
    {I : Type} {Y : I→Set ComplexPlanePair}
    {S : Set I} (s : S.Finite)
    (p : IsOpen (V\X)) (v : X ⊆ V) (w : KillsCompactLoops V X)
    (k : ∀i ∈ S, IsCompact (Y i)) (l : ∀i ∈ S, Y i ⊆ V)
    (a : ∀i ∈ S, KillsNearbyLoops V (Y i))
    (d : ∀i ∈ S, ∀j ∈ S, i ≠ j→Y i∩Y j ⊆ X)
    (t : ∀i ∈ S, IsPreconnected (X∩Y i)) :
   KillsCompactLoops V (X∪⋃i ∈ S, Y i) := by
 induction S, s using Finite.induction_on with
 | empty=> simp; exact w

 | @insert i S n s ih =>
   have m := mem_insert i S
   have r := subset_insert i S
   have c j u := k j (r u)
   rw[biUnion_insert, union_left_comm, union_comm]
   refine KillsCompactLoops.adjoin ?_ (union_subset v (iUnion₂_subset fun j u => l j (r u)))
     (ih c (fun j u => l j (r u)) (fun j u => a j (r u)) (fun j u y z => d j (r u) y (r z))
        (fun j u => t j (r u))) (k i m) (a i m) ?_
   · rw[←sdiff_sdiff]
     exact p.sdiff (s.isCompact_biUnion c).isClosed
   convert t i m using 1
   apply Subset.antisymm _ (inter_subset_inter_left _ subset_union_left)
   rintro _ ⟨(u|j),b⟩
   · exact ⟨u, b⟩
   obtain ⟨j, u, z⟩ := mem_iUnion₂.mp j
   exact ⟨d _ m _ (r u) (fun v => n (v.symm ▸ u)) ⟨b, z⟩, b⟩

lemma KillsCompactLoops.boundsIn {f : UnitCircle→ComplexPlanePair} (a : KillsCompactLoops V X)
     (b : ContinuousInto f X) : BoundsIn V f :=
  (a _ (range_subset_iff.mpr b.mem) (isCompact_range b.continuous)).boundsIn
   ⟨b.continuous, fun _ => mem_range_self _⟩

variable {I : Type}

namespace GropeFamily
variable {G : GropeFamily I V}

structure CompatibleExtensions (G : GropeFamily I V) (a : G.TipIndex→Grope) : Prop where
  disjoint : G.Disjoint
  embedded : ∀i, (a i).Embedded
  agrees : ∀i, AgreesNearCircle (a i).root.chart (G.tip i).chart
  avoids : ∀i, (a i).offRoot ⊆ V\G.support
  pairwise_disjoint : Pairwise (fun i j => _root_.Disjoint (a i).offRoot (a j).offRoot)

def branchFamily (a : G.TipIndex→Grope) (i : I) (j : (G i).grope.TipIndex) := a ⟨i, j⟩

namespace CompatibleExtensions
variable {a : G.TipIndex→Grope} (b : CompatibleExtensions G a) (i : I) {j l : G.TipIndex}
include b

lemma avoids_support (j : G.TipIndex) : _root_.Disjoint (a j).offRoot G.support :=
  disjoint_left.mpr fun _ m => (b.avoids j m).2

lemma root_subset(j : G.TipIndex) : (a j).root.image ⊆ G.support :=
  (b.agrees j).Z_eq.symm ▸ G.tip_subset j

lemma support_subset(j : G.TipIndex) : (a j).support ⊆ V := by
 rw[(a j).support_eq_union]
 exact union_subset ((b.avoids j).trans sdiff_subset) ((b.root_subset j).trans G.support_subset)

lemma compatibleGrafts : (G i).grope.CompatibleGrafts (branchFamily a i) :=
 ⟨(G i).embedded, fun _ => b.embedded _, fun _ => b.agrees _, fun _ =>
    (b.avoids_support _).mono_right ((G i).grope_subset.trans (G.grope_subset i)),
    fun j k d=>b.pairwise_disjoint fun e=>d (by cases e; rfl)⟩

def grow : GropeFamily I V := fun i =>
  {collar := (G i).collar
   grope := (G i).grope.graft (branchFamily a i)
   embedded := (b.compatibleGrafts i).attach_embedded
   root_agrees := ((b.compatibleGrafts i).matching.root_agrees).chain (G i).root_agrees
   offRoot_subset := by
     rw[(b.compatibleGrafts i).offRoot_graft]
     exact union_subset (G i).offRoot_subset (iUnion_subset fun j u m =>
        let h := b.avoids ⟨i, j⟩ m
        ⟨h.1, fun q => h.2 (G.grope_subset _ ((G i).collar_subset q))⟩) }

lemma support_extension :
    (b.grow i).support = (G i).support ∪ ⋃j : (G i).grope.TipIndex, (a ⟨i, j⟩).offRoot := by
 change (G i).collar.collar∪Grope.support (Grope.graft (G i).grope (branchFamily a i)) = _
 rw [(b.compatibleGrafts i).matching.support_graft];exact union_assoc .. |>.symm

lemma disjoint_extensions : b.grow.Disjoint := by
 intro l j n
 rw[b.support_extension, b.support_extension, disjoint_union_left, disjoint_union_right]
 refine ⟨⟨b.disjoint n, disjoint_iUnion_right.mpr fun k => (b.avoids_support _).symm.mono_left
       (G.grope_subset _)⟩, ?_⟩
 apply disjoint_iUnion_left.mpr
 intro i
 rw[disjoint_union_right]
 exact ⟨(b.avoids_support _).mono_right (G.grope_subset _),
  disjoint_iUnion_right.mpr fun k => b.pairwise_disjoint (mt (congrArg fun m : G.TipIndex => m.1) n)⟩

lemma support_eq_union_offRoot : b.grow.support = G.support∪ ⋃j : G.TipIndex, (a j).offRoot := by
 unfold GropeFamily.support
 rw [show (⋃j : G.TipIndex, (a j).offRoot) =
    ⋃i : I,⋃l : (G i).grope.TipIndex, (a ⟨i, l⟩).offRoot from iUnion_sigma (fun j:Σi : I, (G i).grope.TipIndex => (a j).offRoot)]
 simp_rw[b.support_extension]
 rw[iUnion_union_distrib]

lemma inter_subset_support (n : j ≠ l) : (a j).support∩(a l).support ⊆ G.support := by
 rw[(a j).support_eq_union, (a l).support_eq_union]
 have := b.root_subset j;have := b.root_subset l
 grind [Set.disjoint_left.mp (b.pairwise_disjoint n)]

lemma inter_eq_root(j : G.TipIndex) : G.support∩(a j).support = (a j).root.image := by
 rw [(a j).support_eq_union, inter_union_distrib_left, (b.avoids_support j).symm.inter_eq,
     empty_union, inter_eq_self_of_subset_right (b.root_subset _)]

lemma support_eq_union : b.grow.support = G.support∪⋃j : G.TipIndex, (a j).support := by
 rw[b.support_eq_union_offRoot]
 apply Subset.antisymm (union_subset_union Subset.rfl (iUnion_mono fun _ => Grope.offRoot_subset _))
 refine union_subset subset_union_left (iUnion_subset fun j => ?_)

 rw[(a j).support_eq_union]
 exact union_subset
   (fun _ m => Or.inr (mem_iUnion.mpr ⟨j, m⟩))
   ((b.root_subset _).trans subset_union_left)

lemma killsCompactLoops [Finite I]
   (o : IsOpen V)(w : KillsCompactLoops V G.support)
   (h : ∀j, KillsNearbyLoops V (a j).support) :
   KillsCompactLoops V b.grow.support := by
 rw[b.support_eq_union, ←biUnion_univ]
 exact w.join finite_univ (G.isOpen_diff o) G.support_subset (fun _ _ => Grope.isCompact_support _)
   (fun _ _ => b.support_subset _) (fun _ _ => h _) (fun _ _ _ _ => b.inter_subset_support)
   (fun _ _ => by rw[b.inter_eq_root];exact FramedLoop.pre _)

lemma hasStages_append {l k : List StageKind}
   (g : (G i).grope.HasStages l)
   (h : ∀j : G.TipIndex, (a j).HasStages k) :
   (b.grow i).grope.HasStages (l++k) := Grope.hasStages_graft (a := branchFamily a i) g
     (fun j => h ⟨_, j⟩)

end CompatibleExtensions

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Preserve the exterior filling condition when adding caps. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {U V Y T : Set ComplexPlanePair}

/-- Loops that bound disks continue to do so in the smaller region. -/
structure PreservesFillings (U V : Set ComplexPlanePair) : Prop where
 subset : U ⊆ V
 lift : ∀f, ContinuousInto f U→BoundsIn V f→BoundsIn U f

variable {z : FramedLoop}

lemma FramedLoop.exists_diskCap
   (a : InteriorGerm z (V\U))
   (o : IsOpen U)(w : IsOpen V)(p : PreservesFillings U V)
   (f : BoundsIn V z.circle) :
   ∃ d, AgreesNearCircle d z.chart ∧ DiskCap d U := by
 have g:z.image⊆V:=by rw[FramedLoop.image_eq_range]; exact range_subset_iff.mpr f.mem
 obtain ⟨r, ⟨⟨⟨x, b⟩, c⟩, y⟩, i⟩ :=
   ((((eventually_gt_nhds (zero_lt_one' ℝ)).and a.avoids_on_annulus).and z.injectiveRegularOn_close |>.and
     (z.annulus_mapsTo (w.mem_nhdsSet.mpr g))).filter_mono
      (nhdsWithin_le_nhds (s := Iio 1))|>.and self_mem_nhdsWithin).exists
 let l := scaledCircle_homotopic (convex_Icc r 1) ⟨le_rfl, i.le⟩ ⟨i.le, le_rfl⟩
       (fun y m t => scaledCircle_zeroSection m (x.le.trans m.1) t)
 have u:BoundsIn V (z.chart ∘ scaledCircle r):= BoundsIn.from ((l.compWith c.cont y)) <| by rw [scaledCircle_one];exact f

 have h(a)(e : a ∈ closedAnnulus r)(m : ‖a‖ < 1) : coreDisk z.chart a ∈ U :=
   not_not.mp fun t => b _ e m ⟨y (show (a, 0) ∈ zeroSection _ from ⟨e, rfl⟩), t⟩
 have v : BoundsIn U (z.chart ∘ scaledCircle r) := p.lift _
    ⟨u.continuous, fun t => by
       apply h
       · exact (scaledCircle_zeroSection ⟨le_rfl, i.le⟩ x.le t).1
       simp [abs_of_pos x, i, rootParam]⟩ u
 obtain ⟨d, q, t⟩ := diskCap_fill o x i.le c z.untwisted h v
 exact ⟨d, (t.filter_mono (nhdsSet_mono (zeroSection_unitCircleSet ▸ zeroSection_mono
         (unitCircleSet_closedAnnulus i.le)))).symm, q⟩

namespace GropeFamily
variable {I : Type} {G : GropeFamily I V}

structure ExteriorCondition (G : GropeFamily I V) (Y : Set ComplexPlanePair) : Prop where
  disjoint : G.Disjoint
  isOpen_diff : IsOpen (V\Y)
  avoids : _root_.Disjoint G.support Y
  killsCompactLoops : KillsCompactLoops V G.support
  preservesFillings : PreservesFillings ((V\Y)\G.support) V

variable [Finite I]

lemma ExteriorCondition.start
   (t : ExteriorCondition G Y)(o : IsOpen V) :
   ∃d, G.GenericCaps d ∧ _root_.Disjoint (G.cappedSupport d) Y := by
 let U := (V\Y)\G.support
 have e : IsOpen U := by
   change IsOpen ((V\Y)\_)
   rw[show (V\Y)\G.support = (V\Y)∩(V\G.support) by grind]
   exact t.isOpen_diff.inter <| G.isOpen_diff o

 obtain ⟨d, m, h⟩ := t.disjoint.exists_caps (U := U)
    (sdiff_subset_sdiff_left sdiff_subset) e (fun i =>
       FramedLoop.exists_diskCap (V := V) (by
         have a : InteriorGerm (G.tip i) Y :=
           InteriorGerm.of_closed_disjoint fun _ u => mem_of_superset
           (t.isOpen_diff.mem_nhds ⟨G.support_subset (G.tip_subset i u), disjoint_left.mp t.avoids (G.tip_subset i u)⟩)
              fun _ q => q.2
         exact (a.union (t.disjoint.interiorGerm_tip i)).mono (by unfold U; grind)) e o t.preservesFillings
         (t.killsCompactLoops.boundsIn ⟨FramedLoop.cont _, fun x => G.tip_subset _ (FramedLoop.circle_mem _ x)⟩))
 refine ⟨_, m, disjoint_union_left.mpr ⟨t.avoids, disjoint_left.mpr ?_⟩⟩
 rintro _ ⟨p, u, rfl⟩
 rcases (mem_closedUnitDisk.mp u.2).eq_or_lt with x|x
 · exact disjoint_left.mp t.avoids <| G.tip_subset _ <| m.boundary_mem x
 exact (h _ u x).1.2

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery
