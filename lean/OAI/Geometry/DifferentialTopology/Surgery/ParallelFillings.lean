import OAI.Geometry.DifferentialTopology.Surgery.NormalShifts

/-!
Parallel copies of a collared grope move the seams away from protected sets and give simultaneous
local fillings.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace CollaredGrope

variable {V : Set ComplexPlanePair} {t : CollaredGrope V} {d : t.CapFamily}

def cappedSupport (t : CollaredGrope V) (d : t.CapFamily) : Set ComplexPlanePair :=
  t.grope.support∪diskUnion d univ

def cappedSeams (t : CollaredGrope V) (d : t.CapFamily) : Set ComplexPlanePair :=
  t.grope.seams ∪ diskUnion d univ

lemma cappedSupport_subset : t.cappedSupport d ⊆ t.toFamily.cappedSupport d := union_subset_union
    (t.grope_subset.trans t.toFamily_w.ge) Subset.rfl

lemma root_subset_seams : t.collar.root.image ⊆ t.grope.seams :=
  t.root_agrees.Z_eq ▸ Grope.enter_seams _

lemma subset_cappedSupport : t.grope.support ⊆ t.cappedSupport d := subset_union_left

lemma cappedSeams_in : t.cappedSeams d ⊆ t.cappedSupport d :=
  union_subset_union t.grope.seams_in Subset.rfl

namespace CappedPresentation
variable (b : t.CappedPresentation d)
include b

lemma compact : IsCompact (t.cappedSupport d) :=
  t.grope.isCompact_support.union b.caps.isCompact_caps

lemma isCompact_cappedSeams : IsCompact (t.cappedSeams d) :=
  t.grope.isCompact_seams.union b.caps.isCompact_caps

lemma mem_circle {i} {x : ℂ}
    (a : x ∈ closedUnitDisk)(m : coreDisk (d i) x ∈ t.support) : x ∈ unitCircleSet := by
 rcases (mem_closedUnitDisk.mp a).eq_or_lt with w|w
 · exact mem_unitCircleSet.mpr w
 exact ((b.caps.diskCaps i).interior x w).2 (t.toFamily_w.symm ▸ m) |>.elim

lemma inter_caps_subset : t.support∩ diskUnion d univ ⊆ t.grope.seams := by
 rintro x ⟨n, p, i, rfl⟩
 exact Grope.boundaryAt_seams _ _ <| b.caps.boundary_mem (mem_unitCircleSet.mp (b.mem_circle i.2 n))

lemma inter_support_subset : t.cappedSeams d ∩ t.support ⊆ t.grope.seams := fun _ a => a.1.elim
    id (fun h => b.inter_caps_subset ⟨a.2, h⟩)

lemma inter_collar : t.cappedSupport d∩t.collar.collar = t.collar.root.image := by
 refine Subset.antisymm ?_ (subset_inter ((t.root_agrees.Z_eq.symm ▸ t.grope.root_subset).trans
       subset_cappedSupport) t.collar.contains)
 rw[←t.collar_inter_support]
 rintro x ⟨(m|m),w⟩
 · exact ⟨w, m⟩
 exact ⟨w, t.grope.seams_in (b.inter_caps_subset ⟨t.collar_subset w, m⟩)⟩

lemma exists_adapted_shift :
   ∃q : HeightShift, q.MovesOff t.grope.seams (t.cappedSupport d) ∧
     q.AdaptedRoot t.collar.root := by
 obtain ⟨q, k, u, v⟩ := t.embedded.exists_adapted_shift
 refine ⟨q, ⟨k.translatesNear, ?_⟩, u.congr t.root_agrees.sym⟩
 intro x a
 have h(i : t.toFamily.TipIndex) : ∀ᶠy in 𝓝 x, ∀z ∈ closedUnitDisk,
    coreDisk (d i) z = y→q.height (coreDisk (d i) z) = 0 := by
   apply (OAI.Topology.Compactness.eventually_forall_fiber isCompact_closedUnitDisk)
     (b.caps.generic.cont trivial)
   intro z m g
   have w := b.mem_circle m (g.symm ▸ t.grope_subset (t.grope.seams_in a))
   have s : q.AdaptedChartAt (d i) (z, 0) := ((v i.2) _ (rootCircle_unitCircleSet w)).congr
       ((b.caps.agrees i).eventuallyEq_at (rootCircle_unitCircleSet w))
   filter_upwards[eventually_nhdsWithin_of_eventually_nhds <|
       (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s.height_eq]
     with k r using r
 filter_upwards[k.zero_near x a, eventually_all.mpr h] with _ e f a'
 rcases a' with g|⟨p,j,rfl⟩
 · exact e g
 exact f p.1 p.2 j.2 rfl

lemma extend_shift {T : Set ComplexPlanePair}
  (c : IsCompact T) (a : T ⊆ t.collar.collar)
  {q : HeightShift}(s : q.MovesOff T T)(g : q.AdaptedRoot t.collar.root) :
   ∃r : HeightShift, r.Smooth ∧
     r.MovesOff (t.grope.seams∪T) (t.cappedSupport d ∪T) ∧ r.AgreeOn q T := by
 obtain ⟨p, m, f⟩ := b.exists_adapted_shift
 have o: t.cappedSupport d∩T⊆t.collar.root.image:= by rw[←b.inter_collar];exact inter_subset_inter Subset.rfl a
 obtain ⟨v, n, _, k⟩ := m.glue s (t.grope.isCompact_seams) (b.compact) c c
    inter_subset_right
    (by rw[inter_comm]; exact o.trans root_subset_seams)
    ((f.agreeOn g).mono ((inter_subset_inter (t.grope.seams_in.trans subset_cappedSupport) Subset.rfl).trans o))
 obtain ⟨r, j, l, h⟩ := n.extend (t.grope.isCompact_seams.union c)
 exact ⟨_, h, j, (l.mono subset_union_right).trans k⟩

lemma disjoint_shifted {T : Set ComplexPlanePair}
  (c : IsCompact T)
  {q : HeightShift}(h : q.MovesOff (t.grope.seams∪T) (t.cappedSupport d∪T))(s : q.Smooth) :
   ∀ᶠp in 𝓝 (0 : ℝ×ℝ), p.1 ≠ p.2→
       Disjoint (q.step p.1 '' (t.grope.seams∪T)) (q.step p.2 '' (t.cappedSupport d∪T)) ∧
       Disjoint (q.step p.1 '' t.cappedSeams d) (q.step p.2 '' (t.grope.support∪T)) := by
 have w : t.cappedSeams d ∩ (t.grope.support∪T) ⊆ t.grope.seams∪T := by
   rintro x ⟨l,(m|m)⟩
   · exact Or.inl (b.inter_support_subset ⟨l, t.grope_subset m⟩)
   exact Or.inr m
 filter_upwards[h.separate s (t.grope.isCompact_seams.union c) (b.compact.union c)
    (union_subset_union (t.grope.seams_in.trans subset_cappedSupport) Subset.rfl) Subset.rfl inter_subset_left,
   h.separate s b.isCompact_cappedSeams (t.grope.isCompact_support.union c)
    (cappedSeams_in.trans subset_union_left) (union_subset_union subset_cappedSupport Subset.rfl) w] with p i j n using ⟨i n, j n⟩

end CappedPresentation
end CollaredGrope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace CollaredGrope
variable {V O : Set ComplexPlanePair} {t : CollaredGrope V} {d : t.CapFamily}

structure LoopRelation (S F : Set ComplexPlanePair) (z : CircleMap) (a : Finset CircleMap) :
    Prop where
    supported : ContinuousInto z S
    supported_auxiliary : ∀x ∈ a, ContinuousInto x S
    relation : CommutatorsKillLoop S z a
    bounds : ∀x ∈ a, BoundsIn F x

lemma LoopRelation.exists_for_root
   {c : FramedSurface}
   {S F : Set ComplexPlanePair}
   {f : ComplexPlanePair→ComplexPlanePair}
   (n : Continuous f)
   (s : f '' c.support ⊆ S)
   (v : ∀i : c.AxisIndex, BoundsIn F (f∘(c.exit i).circle)) :
   ∃a, LoopRelation S F (f∘c.root.circle) a := by
 set x := fun i : c.AxisIndex => f ∘ (c.exit i).circle
 set a := (show (range x).Finite from finite_range _).toFinset
 have r : ∀i : c.AxisIndex, x i ∈ a := fun i => (Set.Finite.mem_toFinset _).mpr (mem_range_self i)
 have c₀ : ∀y ∈ a, ∃i : c.AxisIndex, x i = y :=
   fun y w => show y ∈ range x from (Set.Finite.mem_toFinset _).mp w
 refine ⟨a, ⟨⟨n.comp c.root.cont, fun _ => s (mem_image_of_mem _
         (c.root_subset (c.root.circle_mem _)))⟩, ?_, ?_, ?_⟩⟩
 · intro y w;obtain ⟨i, rfl⟩ := c₀ y w
   exact ⟨n.comp (c.exit _).cont, fun _ => s (mem_image_of_mem _
         ((c.exit_subset _ ((c.exit _).circle_mem _)).1))⟩
 · intro G _ H h w
   rw[c.circle_root]
   refine c.base.boundary_trivial_of_commute (h.pullback (n.comp_continuousOn c.cont)
      (fun _ i => s (mem_image_of_mem f (c.maps i)))) ?_
   intro p i
   have := w _ (r (⟨p,i⟩,.first)) _ (r (⟨p,i⟩,.second)) (by
      unfold x; rw[c.circle_exit, c.circle_exit]; rfl)
   unfold x at this; rw [c.circle_exit, c.circle_exit] at this
   exact this
 intro y w;obtain ⟨i, rfl⟩ := c₀ y w;exact v i

lemma CappedPresentation.exists_root_relation
 (b : t.CappedPresentation d){f : ComplexPlanePair→ComplexPlanePair}(h : Continuous f)
 {S F : Set ComplexPlanePair}
 (s : f '' t.grope.seams ⊆ S)(e : f '' t.cappedSeams d ⊆ F) :
 ∃a, LoopRelation S F (f∘t.collar.root.circle) a := by
 obtain ⟨r, k, u, _⟩ := Grope.exists_firstStage b.head_plain.choose_spec
 have g : (Grope.attach r k).Embedded := u ▸ t.embedded
 have p :
     ∀i : (Grope.attach r k).TipIndex, BoundsIn (t.cappedSeams d)
       ((Grope.attach r k).boundaryAt i).circle := by

   rw[←u]
   exact fun i => (b.caps.boundsIn ⟨(), i⟩).mono subset_union_right
 rw[←t.root_agrees.circle_eq, u]
 rw[u] at s
 apply LoopRelation.exists_for_root h ((image_mono (show r.surface.support ⊆
         _ from subset_union_left)).trans s)

 intro i
 let l : r.FreeTip := ⟨i, Or.inl rfl⟩
 rw [show (r.surface.exit i).circle = (k l).root.circle from (g.root_agrees l).sym.circle_eq]
 apply BoundsIn.comp _ h.continuousOn (image_subset_iff.mp e)
 exact (g.sub l).root_bounds
   ((subset_iUnion (fun j => (k j).seams) l).trans (subset_union_right.trans
       ((show (Grope.attach r k).seams ⊆ t.cappedSeams d from u ▸ subset_union_left))))
   (fun j => p ⟨l, j⟩)

def mappedRoot(t : CollaredGrope V) (f : ComplexPlanePair→ComplexPlanePair) : CircleMap :=
  f ∘ t.collar.root.circle

lemma CappedPresentation.exists_compact_fillings {J : Type}[Finite J]
   (b : t.CappedPresentation d)
   {f : J→ComplexPlanePair→ComplexPlanePair} {R : J→Set ComplexPlanePair}
   (cs : ∀j, Continuous (f j))
   (o : IsOpen O)
   (y : O ⊆ V\t.support)
   (c : ∀j, IsCompact (R j))
   (w : ∀j, SmoothDimLE 2 (R j))
   (u : ∀j, f j '' t.grope.seams ⊆ R j)
   (e : ∀j, f j '' t.cappedSeams d ⊆ O)
   (a : Pairwise (Disjoint on R))
   (s : Pairwise (fun j k => Disjoint (f j '' t.cappedSeams d) (R k)))
   (l : ∀j, Disjoint (R j) (diskUnion d univ)) :
 ∃ (g : t.CapFamily)(K : J→Set ComplexPlanePair),
   t.toFamily.GenericCaps g ∧ RelativeReplacement d g univ O ∧
   Pairwise (Disjoint on K) ∧
   ∀j, R j ⊆ K j ∧ K j ⊆ R j∪O ∧ Disjoint (K j) (diskUnion g univ) ∧ IsCompact (K j) ∧
     BoundsIn (K j) (t.mappedRoot (f j)) := by
 choose i h using fun j => b.exists_root_relation (cs j)
       (subset_inter ((image_mono subset_union_left).trans (e j))
        (u j))
       (fun x (p : x ∈ f j '' t.cappedSeams d) => show x ∈ fillingRegion O R j from ⟨e j p, fun m => by
          obtain ⟨k, v, n⟩ := mem_iUnion₂.mp m;exact disjoint_left.mp (s v) p n⟩)
 have z : LoopRequests O R (fun j => t.mappedRoot (f j)) i := ⟨o, c, w, a, fun j => (h j).supported,
        fun j => (h j).supported_auxiliary, fun j => (h j).bounds, fun j => (h j).relation⟩
 rw[← t.toFamily_w] at y
 obtain ⟨g, K, v, _, n, k, r⟩ := z.solve_all (b.caps.generic.mono .rfl y)
    (fun j m p => b.caps.interior j m (y p)) l
 exact ⟨_, _, b.caps.update n y v, n, k, fun j =>
    let p := r j; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.mono inter_subset_left⟩⟩

end CollaredGrope

lemma FramedSurface.dim_le (c : FramedSurface) : SmoothDimLE 2 c.support := by
 apply smoothDimLE_source _ c.injectiveImmersion.smoothAt
 intro x n
 have e := (c.regular.regularAt (x, 0) ⟨n, rfl⟩).dim_eq
 rw[localDim_split, localDim_low, Complex.finrank_real_complex, complexPlanePair_localDim] at e
 change localDim x+2 = 4 at e;omega

lemma Grope.dim_seams_le (x : Grope) : SmoothDimLE 2 x.seams := by
 induction x with
 | leaf g=> exact g.dim_le.mono (by decide)
 | attach r h i=> exact r.surface.dim_le.union (smoothDimLE_iUnion i)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {V W T U : Set ComplexPlanePair}

structure ProtectedFilling (V W : Set ComplexPlanePair) (x : ComplexPlanePair)
    (L : Set ComplexPlanePair)
   (p : Bool→CircleMap) : Prop where
   compact : IsCompact L
   killsNearbyLoops : KillsNearbyLoops V L
   fills : ∀K, L ⊆ K → IsCompact K→KillsNearbyLoops V K→Disjoint (K\L) W →
            (∀u, BoundsIn (K\W) (p u))→ MeridianFilling V W x K

variable {t : CollaredGrope V} {d : t.CapFamily} {J : Type}

open scoped Function

def CollaredGrope.shiftedSeams (t : CollaredGrope V) (T : Set ComplexPlanePair) (h : ChartMap) :
    Set ComplexPlanePair :=
  h '' (t.grope.seams∪T)

structure CollaredGrope.PairedFillings (t : CollaredGrope V) (W T : Set ComplexPlanePair)
    (P : CircleMap)
   (h : J×Bool→ChartMap)
   (x : J→ComplexPlanePair) (L : J→Set ComplexPlanePair) : Prop where
   fillings : ∀j, ProtectedFilling V W (x j) (L j) (fun u => h (j, u) ∘ P)
   disjoint : Pairwise (Disjoint on L)
   meets : ∀j u, L j ∩ h (j, u) '' T = range (h (j, u) ∘ P)
   avoids : ∀j k, j ≠ k→∀u, Disjoint (L j) (h (k, u) '' T)

def CollaredGrope.RootHomotopic (t : CollaredGrope V) (T : Set ComplexPlanePair) (P : CircleMap) :=
  DifferentialTopology.HomotopicOn P t.collar.root.circle univ T

variable {P : CircleMap} {h : J×Bool→ChartMap} {x : J→ComplexPlanePair} {L : J→Set ComplexPlanePair}

variable {Y : Set ComplexPlanePair} {K : J×Bool→Set ComplexPlanePair}

lemma CollaredGrope.PairedFillings.fillable (s : t.PairedFillings W T P h x L)
   {O : Set ComplexPlanePair}
   (u : t.RootHomotopic T P)
   (cs : ∀i, Continuous (h i))
   (dn : ∀j, Disjoint (L j) O)
   (dv : ∀j i, Disjoint (L j) (h i '' t.grope.seams))
   (b : ∀i, t.shiftedSeams T (h i) ⊆ K i)
   (l : ∀i, K i ⊆ t.shiftedSeams T (h i) ∪ O)
   (y : ∀i, Disjoint W (K i))
   {S : Set (Set ComplexPlanePair)}(m : Y ∈ S)
   (a : Pairwise (Disjoint on K))
   (f : ∀i, IsCompact (K i))(w : ∀i, KillsNearbyLoops V (K i))
   (ld : ∀j, Disjoint (L j) Y)(kd : ∀j, Disjoint (K j) Y)
   (p : ∀i, BoundsIn (K i) (t.mappedRoot (h i))) :
  Injective x ∧ SimultaneouslyFillable V W S (range x) := by
 have tr(i) : h i '' T ⊆ K i := (image_mono subset_union_right).trans (b i)
 have qu(i) : DifferentialTopology.HomotopicOn (h i ∘ P) (t.mappedRoot (h i)) univ (K i) :=
      HomotopicOn.compWith u (cs i).continuousOn (image_subset_iff.mp (tr i))
 have lk(j i) : L j ∩ K i = L j∩ h i '' T := by
   refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (tr i))
   rintro z ⟨m, k⟩
   have e := l i k
   rw[shiftedSeams, image_union] at e
   rcases e with (q|q)|q
   · exact (disjoint_left.mp (dv j i) m q).elim
   · exact ⟨m, q⟩
   exact (disjoint_left.mp (dn _) m q).elim

 set R := fun j => L j∪⋃u, K (j, u)
 apply GropeFamily.exists_disjoint_fillings (K := R) _ _ m (fun j => disjoint_union_left.mpr
   ⟨ld j, disjoint_iUnion_left.mpr fun i => kd _⟩)
 · intro j
   have li : L j ⊆ R j := subset_union_left
   have ki u : K (j, u) ⊆ R j := (subset_iUnion (fun v => K (j, v)) u).trans subset_union_right
   refine (s.fillings j).fills _ li
       ((s.fillings j).compact.union (isCompact_iUnion fun _ => f _))
       ?_ ?_ (fun u => (BoundsIn.from (qu _) (p (j, u))).mono
         (subset_sdiff.mpr ⟨ki _, (y _).symm⟩))
   · dsimp only [R]
     rw[←biUnion_univ]
     refine KillsNearbyLoops.many (s.fillings j).compact finite_univ (fun i _ => f _)
       (fun i _ => by rw[lk, s.meets];exact isPreconnected_range (continuousOn_univ.mp (qu _).cont))
       (fun i _ v _ n z r => False.elim (disjoint_left.mp
          (a (show (j, i) ≠ (j, v) from mt (congrArg Prod.snd) n)) r.1 r.2))
       (s.fillings j).killsNearbyLoops (fun _ _ => w _)
   refine (disjoint_iUnion_left.mpr (fun (u : Bool) => (y (j, u)).symm)).mono_left ?_
   dsimp only[R];grind
 have m : ∀ j k, j ≠ k→Disjoint (L j) (⋃u, K (k, u)) := by
   intro j k n
   refine disjoint_iUnion_right.mpr fun u => disjoint_iff_inter_eq_empty.mpr ?_
   rw[lk, (s.avoids _ _ n _).inter_eq]
 intro j k n
 exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨s.disjoint n, m _ _ n⟩,
    disjoint_union_right.mpr ⟨(m _ _ n.symm).symm, disjoint_iUnion_left.mpr fun i =>
       disjoint_iUnion_right.mpr fun v => a (show (j, i) ≠ (k, v) from mt (congrArg Prod.fst) n)⟩⟩

lemma RelativeReplacement.second_diskUnion
   {I : Type}{d g : I→ChartMap}{A : Set I}
   (a : RelativeReplacement d g A U) : diskUnion g A ⊆ diskUnion d A ∪ U := by
  rintro _ ⟨p, m, rfl⟩
  by_cases e : diskMap g p ∈ U
  · exact Or.inr e
  exact Or.inl ⟨p, m, (a.agrees_outside_target _ m e).eq⟩

lemma RelativeReplacement.image_subset
   {I : Type}{G : GropeFamily I V}{d g : G.TipIndex→ChartMap}
   (a : RelativeReplacement d g univ U) : G.cappedSupport g ⊆ G.cappedSupport d ∪U := by
  unfold GropeFamily.cappedSupport;rw [union_assoc G.support]
  exact union_subset_union Subset.rfl a.second_diskUnion

lemma CollaredGrope.PairedFillings.fillable_by_caps [Finite J] (s : t.PairedFillings W T P h x L)
   (p : t.RootHomotopic T P)(k : IsCompact T)(r : SmoothDimLE 2 T)
   (m : t.CappedPresentation d)
   (z : Disjoint W (t.toFamily.cappedSupport d))
   {N : Set ComplexPlanePair}
   (i : t.cappedSupport d ⊆ N)
   (u : IsOpen N)(v : N ⊆ V\W)(q : KillsLoops V N)
   (c : ∀j x, SmoothAt (h j) x)
   (plate : ∀j, t.shiftedSeams T (h j) ⊆ N \ t.toFamily.cappedSupport d)
   (spear : ∀j, h j '' t.cappedSeams d ⊆ N \ t.support)
   (o : Pairwise (fun i j => Disjoint (t.shiftedSeams T (h i)) (t.shiftedSeams T (h j))))
   (off : Pairwise (fun i j => Disjoint (h i '' t.cappedSeams d) (t.shiftedSeams T (h j))))
   (dv : ∀j i, Disjoint (L j) (h i '' t.cappedSeams d))
   (ld : ∀j, Disjoint (L j) (t.toFamily.cappedSupport d)) :
   Injective x ∧ SimultaneouslyFillable V W (possibleCapUnions t W) (range x) := by
 set O := (N\t.support) \ ⋃j, L j
 have no : IsOpen (N\t.support) := isOpen_diff_of_subset t.isOpen_diff u (v.trans sdiff_subset)
 have g(i) : Continuous (h i) := continuous_iff_continuousAt.mpr fun x => (c i x).cont
 have ov : O ⊆ V\t.support := sdiff_subset.trans (sdiff_subset_sdiff_left (v.trans sdiff_subset))
 obtain ⟨h', K, a, b, n, j⟩ := m.exists_compact_fillings g
   (no.sdiff (isCompact_iUnion fun j => (s.fillings j).compact).isClosed)
   ov (R := fun j => t.shiftedSeams T (h j))
   (fun _ => (t.grope.isCompact_seams.union k).image (g _))
   (fun i => (t.grope.dim_seams_le.union r).image _ (fun _ _ => c i _))
   (fun _ => image_mono subset_union_left)
   (fun i => subset_sdiff.mpr ⟨spear i, disjoint_iUnion_right.mpr fun j => (dv _ _).symm⟩)
   o off
   (fun i => (subset_sdiff.mp (plate i)).2.mono_right subset_union_right)
 have L0 i : Disjoint (L i) O := disjoint_sdiff_self_right.mono_left (subset_iUnion _ _)
 have ON : O ⊆ N := sdiff_subset.trans sdiff_subset
 have wn : Disjoint W N := (subset_sdiff.mp v).2.symm
 have nv := v.trans sdiff_subset
 have y : t.CappedPresentation h' := ⟨a, m.head_plain, _, u, by
    exact union_subset (subset_cappedSupport.trans i)
       (b.second_diskUnion.trans (union_subset (subset_union_right.trans i) ON)), nv, q⟩
 have member : t.toFamily.cappedSupport h' ∈ possibleCapUnions t W :=
   ⟨h', y, rfl, (disjoint_union_right.mpr
    ⟨z, wn.mono_right ON⟩).mono_right b.image_subset⟩
 have ks i : K i ⊆ N := (j i).2.1.trans (union_subset ((plate i).trans sdiff_subset) ON)
 refine s.fillable p g L0 (fun i l => (dv i l).mono_right (image_mono subset_union_left))
    (fun i => (j i).1) (fun i => (j i).2.1) (fun _ => wn.mono_right (ks _))
    member n (fun i => (j i).2.2.2.1)
    (fun _ => ⟨_, u, ks _, nv, q⟩)
    (fun i => (disjoint_union_right.mpr ⟨ld _, L0 i⟩).mono_right b.image_subset)
    (fun i => disjoint_union_right.mpr ⟨?_, (j i).2.2.1⟩) (fun i => (j i).2.2.2.2)
 exact (disjoint_union_left.mpr
     ⟨(subset_sdiff.mp (plate i)).2.mono_right subset_union_left,
     (subset_sdiff.mp ov).2.mono_right t.toFamily_w.le⟩).mono_left (j i).2.1

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace CollaredGrope
variable {V D R W T U : Set ComplexPlanePair} {q : HeightShift} {P : CircleMap}
variable {t : CollaredGrope V} {d : t.CapFamily}

structure CollarDisplacement (t : CollaredGrope V) (d : t.CapFamily)
  (T D : Set ComplexPlanePair) (P : CircleMap)(q : HeightShift) : Prop where
  compact : IsCompact T
  dim_le : SmoothDimLE 2 T
  killsNearbyLoops : KillsNearbyLoops V T
  subset : T ⊆ t.collar.collar
  carries : t.RootHomotopic T P
  movesOff : q.MovesOff T T
  translates_root : q.AdaptedRoot t.collar.root
  isClosed : IsClosed D
  disjoint : Disjoint D (t.cappedSupport d)
  covers : t.collar.collar ⊆ T∪D

def HasParallelFillings(t : CollaredGrope V) (W R T D : Set ComplexPlanePair) (P : CircleMap)
    (q : HeightShift) :
    Prop :=
 ∀ {J : Type}[Finite J], ∀ {A : Set ℝ}, A∈𝓝 0 →
   ∃ (β : J×Bool→ℝ) (x : J→ComplexPlanePair)(L : J→Set ComplexPlanePair),
    t.PairedFillings W T P (fun i => q.step (β i)) x L ∧
    Injective β ∧ (∀i, β i ∈ A ∧ β i ≠ 0 ∧ Disjoint (q.step (β i) '' T) t.collar.collar) ∧
    (∀j, x j ∈ R ∧ L j ⊆ D ∧ Disjoint (L j) t.collar.collar)

lemma CollarDisplacement.exists_trivial_neighborhood
   (p : t.CollarDisplacement d T D P q)
   (s : t.CappedPresentation d)
   (e : IsOpen (V\W))
   (z : Disjoint W (t.toFamily.cappedSupport d)) :
   ∃N ⊆ V\W, IsOpen N ∧ t.cappedSupport d ∪ T ⊆ N ∧ KillsLoops V N := by
 have h : t.collar.root.image ⊆ T :=
   t.collar.root.image_eq_range.symm ▸ range_subset_iff.mpr (fun i => p.carries.swap.maps
       (mem_univ i))
 have b : t.cappedSupport d ∩ T = t.collar.root.image :=
   Subset.antisymm ((inter_subset_inter Subset.rfl p.subset).trans s.inter_collar.le)
     (subset_inter (root_subset_seams.trans (t.grope.seams_in.trans subset_cappedSupport)) h)
 have y : t.cappedSupport d ∪ T ⊆ t.toFamily.cappedSupport d := union_subset cappedSupport_subset
   (((p.subset.trans t.collar_subset).trans t.toFamily_w.ge).trans subset_union_left)
 obtain ⟨_, g, k, r, _, v⟩ :=
   (KillsNearbyLoops.union s.compact p.compact (b.symm ▸ FramedLoop.pre _) s.killsNearbyLoops p.killsNearbyLoops).exists_openNeighborhood e
    (y.trans (subset_sdiff.mpr ⟨s.caps.support_subset, z.symm⟩))
 exact ⟨_, g, k, r, v⟩

lemma CollarDisplacement.shift
   (p : t.CollarDisplacement d T D P q)
   (s : t.CappedPresentation d)
   {N : Set ComplexPlanePair}
   (o : IsOpen N)(i : t.cappedSupport d∪T ⊆ N) :
    ∃A∈𝓝 (0 : ℝ), ∃ r : HeightShift, r.Smooth ∧
      (∀a ∈ A,
        EqOn (r.step a) (q.step a) T ∧
        r.step a '' (t.cappedSupport d∪T) ⊆ N ∧
        Disjoint (r.step a '' t.cappedSupport d) D) ∧
      (∀a ∈ A, ∀b ∈ A, a ≠ b→
       Disjoint (t.shiftedSeams T (r.step a)) (r.step b '' (t.cappedSupport d∪T)) ∧
       Disjoint (r.step a '' t.cappedSeams d) (r.step b '' (t.grope.support∪T))):=by
 obtain ⟨r, h, k, c⟩ := s.extend_shift p.compact p.subset p.movesOff p.translates_root
 have f : ∀ᶠu in 𝓝 (0 : ℝ), ∀x ∈ T, r.step u x = q.step u x :=
   (OAI.Topology.Compactness.eventually_forall_of_prod_nhds p.compact) fun x m => (c x m).2
 have m : ∀ᶠu in 𝓝 (0 : ℝ), ∀x ∈ t.cappedSupport d∪T, r.step u x ∈ N :=
    (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (s.compact.union p.compact)) fun x n => h.tendsto x (o.mem_nhds (i n))
 have j : ∀ᶠu in 𝓝 (0 : ℝ), ∀x ∈ t.cappedSupport d, r.step u x ∉ D :=
     (OAI.Topology.Compactness.eventually_forall_of_prod_nhds s.compact) fun x n => h.tendsto x (p.isClosed.compl_mem_nhds (disjoint_right.mp p.disjoint n))
 have l := s.disjoint_shifted p.compact k h; rw[show (0 : ℝ×ℝ) = (0, 0) from rfl, nhds_prod_eq] at l
 obtain ⟨B, e, J, o, z⟩ := mem_prod_iff.mp l
 refine ⟨_, inter_mem ((f.and m).and j) (inter_mem e o), _, h, ?_, ?_⟩
 · rintro a ⟨⟨⟨m, n⟩, g⟩, _⟩
   exact ⟨fun _ => m _, image_subset_iff.mpr n, disjoint_left.mpr (by rintro _ ⟨x, v, rfl⟩;exact g x v)⟩
 rintro x ⟨-, u, -⟩ y ⟨-, -, v⟩; exact @z (x, y) ⟨u, v⟩

lemma PairedFillings.congr
   {J : Type}{f g : J×Bool→ChartMap} {x : J→ComplexPlanePair}{L : J→Set ComplexPlanePair}
   (a : t.PairedFillings W T P f x L)(e : ∀i, EqOn (g i) (f i) T)(u : t.RootHomotopic T P) :
   t.PairedFillings W T P g x L := by
 have c i : g i∘P = f i∘P := funext fun j => e i (u.maps (mem_univ j))
 exact ⟨fun j =>
     (show (fun u => g (j, u)∘P) = (fun u => f (j, u)∘P) from funext fun _ => c _).symm ▸ a.fillings _,
    a.disjoint,fun j k=>by rw[c,(e _).image_eq,a.meets],
    fun j k n b => (e _).image_eq.symm ▸ a.avoids j k n b⟩

lemma CollarDisplacement.fillable_family
   (p : t.CollarDisplacement d T D P q)
   (l : t.HasParallelFillings W R T D P q)
   (s : t.CappedPresentation d)
   (e : IsOpen (V\W))
   (z : Disjoint W (t.toFamily.cappedSupport d))
   {J : Type}[Finite J] :
    ∃x : J→ComplexPlanePair, (∀j, x j ∈ R) ∧ Injective x ∧ SimultaneouslyFillable V W
      (possibleCapUnions t W) (range x) := by
 obtain ⟨N, v, o, i, h⟩ := p.exists_trivial_neighborhood s e z
 obtain ⟨A, m, r, c, g, f⟩ := p.shift s o i
 obtain ⟨β, x, L, b, a, j, w⟩ := l (J := J) m
 let y k := r.step (β k)
 have C := fun k => (g _ (j k).1)
 have F k := f _ (j k).1 0 (mem_of_mem_nhds m) (j k).2.1
 simp only [c.translate_zero, image_id] at F
 have ap(i) : Disjoint (y i '' T) t.collar.collar := (C i).1.image_eq.symm ▸ (j i).2.2
 have E : t.grope.seams∪T ⊆ t.cappedSupport d∪T :=
   union_subset_union (t.grope.seams_in.trans subset_cappedSupport) Subset.rfl
 have da(i) : Disjoint (y i '' t.cappedSeams d) t.collar.collar := by
    exact (disjoint_union_right.mpr ⟨(F i).2.mono_right subset_union_right,
      (C i).2.2.mono_left (image_mono cappedSeams_in)⟩).mono_right p.covers
 have Pool : t.toFamily.cappedSupport d ⊆ t.collar.collar∪t.cappedSupport d := by
    rw [GropeFamily.cappedSupport, t.toFamily_w, support, union_assoc]
    exact Subset.rfl
 refine ⟨_, fun _ => (w _).1,
   (b.congr (g := y) (fun k => (C k).1) p.carries).fillable_by_caps p.carries p.compact p.dim_le s z
      (subset_union_left.trans i) o v h (fun _ => c.smoothAt_step _) ?_ ?_ ?_ ?_ ?_ ?_⟩
 · intro i
   refine subset_sdiff.mpr ⟨(image_mono E).trans (C i).2.1,
     (disjoint_union_right.mpr ⟨?_, (F i).1.mono_right subset_union_left⟩).mono_right Pool⟩
   rw[shiftedSeams, image_union]
   exact disjoint_union_left.mpr ⟨(da i).mono_left (image_mono subset_union_left), ap _⟩
 · intro i;exact subset_sdiff.mpr
    ⟨(image_mono (cappedSeams_in.trans subset_union_left)).trans (C _).2.1,
      disjoint_union_right.mpr ⟨da i, (F i).2.mono_right subset_union_left⟩⟩
 · intro i k h
   exact (f _ (j i).1 _ (j k).1 (fun e => h (a e))).1.mono_right (image_mono E)
 · intro i k h
   exact (f _ (j i).1 _ (j k).1 (fun e => h (a e))).2.mono_right
     (image_mono (union_subset_union t.grope.seams_in Subset.rfl))
 · intro k i
   exact (C i).2.2.symm.mono (w k).2.1 (image_mono cappedSeams_in)
 intro k
 exact (disjoint_union_right.mpr ⟨(w k).2.2, p.disjoint.mono_left (w k).2.1⟩).mono_right Pool

lemma CollarDisplacement.finitelyFillable
   (p : t.CollarDisplacement d T D P q)
   (l : t.HasParallelFillings W R T D P q)
   (s : t.CappedPresentation d)
   (e : IsOpen (V\W))
   (z : Disjoint W (t.toFamily.cappedSupport d))
   (o : IsOpen V)(v : W ⊆ V)
   (r : RegularPatch W R)(c : IsPreconnected R) :
   FinitelyFillable V W (possibleCapUnions t W) R := by
 intro X a b
 have : Finite X := a.to_subtype
 obtain ⟨u, i, h, f⟩ := p.fillable_family l s e z (J := X)
 have d := possibleCapUnions.fillingRegions (t := t) o v e
 obtain ⟨y, j, k⟩ := choose_distinct_avoiding (s := (univ : Set X)) finite_univ
    (P := fun _ => R)
    (fun m _ => r.infinite ⟨_, i m⟩) ((finite_range u).union a)
 have g : SimultaneouslyFillable V W (possibleCapUnions t W) (y '' univ ∪ ∅) := by
   refine SimultaneouslyFillable.replace_family (x := u) (P := fun _ => R) d finite_univ
     (fun i' x => ⟨r.1, c, i _, (k _ x).1⟩)
     h.injOn j (disjoint_right.mpr ?_) finite_empty (disjoint_empty _) (disjoint_empty _) ?_
   · rintro _ ⟨z, t, rfl⟩
     rw[image_univ]
     exact (not_or.mp (k _ t).2).1
   simpa
 rw[← (show (Subtype.val : X→ComplexPlanePair) '' univ ∪ ∅=X by simp)]
 exact SimultaneouslyFillable.replace_family (P := fun _ => R) d finite_univ
   (fun i' w => ⟨r.1, c, (k _ w).1, b i'.prop⟩)
    j Subtype.val_injective.injOn (disjoint_left.mpr (by
      rintro _ ⟨_, w, rfl⟩ ⟨u, _, e⟩; exact (not_or.mp (k _ w).2).2 (e ▸ u.prop)))
    finite_empty (disjoint_empty _) (disjoint_empty _) g

end CollaredGrope

end

end OAI.Geometry.DifferentialTopology.Surgery
