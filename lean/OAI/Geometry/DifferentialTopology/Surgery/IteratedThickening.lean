import OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

/-!
Cut a grope into its root stage and attached subgropes. Iteration gives compatible neighborhoods of
the stages when suitable spines exist.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Geometry.DiskEmbedding
open OAI.Topology (CompactGraph)
open OAI.Topology.Cell (SquareCircle Plane)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages (squareCircleHomeo complexToSquare torusPoint AttachingChart UnitCircle circleVal polarPoint)
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

open Grope (attach Embedded)

variable {m : StageKind} {r : GropeStage m} {a : r.FreeTip→Grope} {n : StageKind}

lemma exists_single_stage (t : FramedSurface) (d : t.base.patches=∅) (n : StageKind)
    (l : List StageKind) :
   ∃x : Grope, x.HasStages (n::l) ∧ x.HasStages [n] ∧ x.Embedded ∧ x.root = t.root ∧
      x.support = t.support := by
 let f := FramedSurface.no_axes d
 let k : GropeStage n :=
  ⟨t, fun i => (f.false i).elim, fun _ => t, fun _ _ _ => d,
    fun _ p=> (f.false (p,TorusAxis.first)).elim,by simp[d],by simp[d]⟩
 refine ⟨Grope.singleStage k, Grope.hasStages_attach.mpr ⟨rfl, fun i => (f.false i.val).elim⟩,
     Grope.singleStage_hasStages k, Grope.singleStage_embedded k, rfl, ?_⟩
 rw[Grope.singleStage_W, GropeStage.support, union_eq_left]
 rintro _ ⟨e,p,h,-⟩;exact (f.false (⟨_,h⟩,TorusAxis.first)).elim

def SingleStage(x : Grope) : Prop := ∃n, x.HasStages [n]

structure BranchOrCap (a : r.FreeTip→Grope) (i : r.surface.AxisIndex) (x : Grope) : Prop where
   free_eq : ∀d : IsFreeTip m i.2, x = a ⟨_, d⟩
   capped_eq : ¬IsFreeTip m i.2→ SingleStage x ∧ x.support = (r.cap i.1).support ∧ x.offRoot = (r.cap i.1).offRoot

lemma exists_branchOrCap (a : r.FreeTip→Grope) (b : (attach r a).Embedded)
    {l : List StageKind}(h : ∀j, (a j).HasStages (n::l))
    (i : r.surface.AxisIndex) :
    ∃x : Grope, x.Embedded ∧ x.HasStages (n::l) ∧ x.support ⊆ (attach r a).offRoot ∧
        AgreesNearCircle x.root.chart (r.surface.exit i).chart ∧
          Disjoint x.offRoot r.surface.support ∧ BranchOrCap a i x := by
 by_cases d : IsFreeTip m i.2
 · exact ⟨_, b.sub ⟨_, d⟩, h _, b.inside _, b.root_agrees _,
       (b.avoids_stage _).mono_right r.surface_subset, fun _ => rfl, fun e => (e d).elim⟩
 obtain ⟨p, j⟩ := i
 obtain ⟨e, rfl⟩ := fail_isFreeTip d
 obtain ⟨x, u, v, k, w, y⟩ := exists_single_stage (r.cap p) (r.empty_caps e p.val p.prop) n l
 have z:x.offRoot=(r.cap p).offRoot:=by rw[Grope.offRoot,y,w];rfl

 refine ⟨x, k, u, y ▸ (r.cap_subset e p.prop).trans (Grope.offRoot_stage_subset a),
     w ▸ r.root_agrees e p,
       z ▸ (r.disjoint_surface e _ p.prop).symm, fun g => (d g).elim, fun _ => ⟨⟨_, v⟩, y, z⟩⟩

lemma BranchOrCap.subset_of_capped {x : Grope} {i : r.surface.AxisIndex} (t : BranchOrCap a i x)
    (d:¬IsFreeTip m i.2) :
    x.support ⊆ r.support :=
 by rw[(t.capped_eq d).2.1];exact (r.cap_subset (fail_isFreeTip d).1 i.1.prop).trans r.offRoot_subset

lemma BranchOrCap.disj {x y : Grope} {i j : r.surface.AxisIndex}
    (p : BranchOrCap a i x)(q : BranchOrCap a j y)(b : (attach r a).Embedded)(v : i ≠ j) :
     Disjoint x.offRoot y.offRoot := by
 by_cases u : IsFreeTip m i.2
 · rw[p.free_eq u]
   by_cases t : IsFreeTip m j.2
   · rw[q.free_eq t];exact b.disjoint_siblings (mt (congrArg Subtype.val) v)
   exact (b.avoids_stage _).mono_right (y.offRoot_subset.trans (q.subset_of_capped t))
 by_cases t : IsFreeTip m j.2
 · rw[q.free_eq t]
   exact ((b.avoids_stage _).mono_right (x.offRoot_subset.trans (p.subset_of_capped u))).symm
 rw[(p.capped_eq u).2.2, (q.capped_eq t).2.2]
 exact r.disjoint_caps (fail_isFreeTip u).1 i.1.prop j.1.prop (mt (fun e => Prod.ext
    (Subtype.ext e) ((fail_isFreeTip u).2.trans (fail_isFreeTip t).2.symm)) v)

variable {x : Grope} {l : List StageKind}

lemma not_terminal_of_cons {l} (h : x.HasStages (n::l)):¬x.IsLeaf := by
 obtain ⟨_, _, rfl, -⟩ := Grope.exists_firstStage h
 exact Grope.hasStages_void

lemma no_tips_of_short (h : ∀j, (a j).HasStages (n::l)) (d : SingleStage (attach r a)) :
    IsEmpty r.FreeTip :=
   ⟨fun i => not_terminal_of_cons (h i) ((Grope.hasStages_attach.mp d.choose_spec).2 i)⟩

variable {δ : ℝ}

structure TrimmedBranches (a : r.FreeTip→Grope) (l : List StageKind) (δ : ℝ) where
  embedded : (attach r a).Embedded
  stages : (∀i, (a i).HasStages l)
  width : AdmissibleWidth r.surface δ
  exits i : ExitCollar r.surface δ i
  branches : r.surface.AxisIndex→Grope
  contained i : (branches i).support ⊆ (attach r a).offRoot
  cases i : BranchOrCap a i (branches i)
  trimmed : r.surface.AxisIndex→Grope
  trims i : (branches i).TrimsRoot (trimmed i) (r.surface.exit i).chart (1-δ)
  preserves_stages i : (branches i).PreservesStages (trimmed i)
  trimmed_embedded i : (trimmed i).Embedded
  trimmed_stages i : (trimmed i).HasStages l
  disjoint_body i : Disjoint (body r.surface δ) (trimmed i).offRoot

theorem eventually_trimmedBranches (a : r.FreeTip→Grope) (b : (attach r a).Embedded)
    (h : ∀j, (a j).HasStages (n::l)) :
  ∀ᶠδ in 𝓝[>] 0, Nonempty (TrimmedBranches a (n::l) δ) := by
 choose X O F I S U P using exists_branchOrCap a b h
 filter_upwards[eventually_admissibleWidth r.surface,
     eventually_all.mpr fun i => eventually_exitCollar r.surface i,
     eventually_all.mpr fun i => trim_avoiding_body r.surface i (O i) (not_terminal_of_cons (F i)) (S i) (U i)]
     with δ w j L
 choose x t g e y using L
 exact ⟨⟨b, h, w, j, X, I, P, x, t, e, g, fun i => e i _ (F i), y⟩⟩

structure Subgrope (x : Grope) (d : List StageKind) where
    grope : Grope
    embedded : grope.Embedded
    hasStages : grope.HasStages d
    root_agrees : AgreesNearCircle grope.root.chart x.root.chart
    subset : grope.support ⊆ x.support
    reverse_of_short : SingleStage x→x.support ⊆ grope.support

lemma Subgrope.offRoot_subset (h : Subgrope x l) : h.grope.offRoot ⊆ x.offRoot := by
 rw[Grope.offRoot, Grope.offRoot, h.root_agrees.Z_eq]
 exact sdiff_subset_sdiff_left h.subset

namespace TrimmedBranches
variable {L : List StageKind} (k : TrimmedBranches a L δ)

lemma support_subset_offRoot(i) : (k.trimmed i).support ⊆ (k.branches i).offRoot :=
  (k.trims i).subset_offRoot (sub_lt_self _ k.width.pos)

lemma disjoint_supports :
    Pairwise (fun i j => Disjoint (k.trimmed i).support (k.trimmed j).support) :=
  fun i j d => ((k.cases i).disj (k.cases j) k.embedded d).mono (k.support_subset_offRoot i)
    (k.support_subset_offRoot j)

variable {v : StageKind} {d : List StageKind}

lemma extend_branch (i : r.FreeTip) (h : Subgrope (k.trimmed i.val) (v::d)) :
   ∃y : Grope, y.Embedded ∧ y.HasStages (v::d) ∧ AgreesNearCircle y.root.chart
     (r.boundaryAt i).chart ∧
      y.support = h.grope.support ∪ exitAnnulus r.surface δ i.val ∧ y.support ⊆ (a i).support ∧
        y.offRoot ⊆ (a i).offRoot := by
 have u := k.trims i.val
 obtain ⟨y, b, f, p⟩ := h.embedded.extend_root u.pos u.le_one u.regular (r.boundaryAt i).untwisted
    (not_terminal_of_cons h.hasStages) (h.root_agrees.chain u.final_eq) (u.disjoint.mono_left h.offRoot_subset)
 have z : y.support ⊆ (a i).support := by
    have g : k.branches i.val = a i := (k.cases i.val).free_eq i.prop
    rw [f.support_eq, ←g, u.support_eq]
    exact union_subset_union h.subset .rfl
 refine ⟨_, b, p _ h.hasStages, f.initial, f.support_eq, z, ?_⟩
 rw[Grope.offRoot, Grope.offRoot, f.initial.Z_eq, (k.embedded.root_agrees i).Z_eq]
 exact sdiff_subset_sdiff_left z

abbrev retainedSpine {d} (h : ∀i, Subgrope (k.trimmed i) d) :=
  spine r.surface δ ∪ ⋃i, (h i).grope.support

lemma restore {d} (h : ∀i, Subgrope (k.trimmed i) d) :
    r.support ⊆ retainedSpine k h := by
 rintro w (x|⟨e,p,t,u⟩)
 · exact Or.inl (Or.inl x)
 let i:r.surface.AxisIndex:=(⟨p,t⟩,.first)
 have z:¬IsFreeTip m i.2 := e ▸ not_free_capped_axis
 obtain ⟨⟨f, g⟩, v, y⟩ := (k.cases i).capped_eq z
 have L := (k.trims i).support_eq.le (v.ge u.1)
 rcases L with l|l
 · exact Or.inr (mem_iUnion.mpr ⟨_, (h i).reverse_of_short ⟨_, k.preserves_stages i _ g⟩ l⟩)
 exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, l⟩))

variable (q : TrimmedBranches a (n::l) δ)

theorem exists_retained_subgrope (h : ∀i, Subgrope (q.trimmed i) (v::d)) :
   ∃G : Subgrope (attach r a) (m::v::d),
      G.grope.support ⊆ retainedSpine q h := by
 choose j b u g y w t using fun i => q.extend_branch i (h i.val)
 have zs := q.stages
 refine ⟨⟨attach r j, Grope.Embedded.attach b g (fun i => (q.embedded.avoids_stage i).mono_left
         (t i))
     (fun i u n => (q.embedded.disjoint_siblings n).mono (t i) (t u)),
      Grope.hasStages_attach.mpr ⟨rfl, u⟩, AgreesNearCircle.rfl,
         union_subset_union .rfl (iUnion_mono w), fun p => ?_⟩, ?_⟩
 · have i := no_tips_of_short zs p
   exact union_subset subset_union_left (iUnion_subset fun v => (i.false v).elim)

 refine union_subset (q.restore h)
   (iUnion_subset fun i => ?_)
 rw [y i]
 exact union_subset
   (fun _ t => Or.inr (mem_iUnion.mpr ⟨_, t⟩))
   (fun _ t => Or.inl (Or.inr (mem_iUnion.mpr ⟨_, t⟩)))

theorem exists_root_subgrope (b : (attach r a).Embedded) (e : m=.plain) :
    ∃G : Subgrope (attach r a) [m], G.grope.support ⊆ r.surface.support := by
 refine ⟨⟨Grope.singleStage r, Grope.singleStage_embedded r, Grope.singleStage_hasStages r,
       AgreesNearCircle.rfl, ?_, ?_⟩, ?_⟩
 · rw[Grope.singleStage_W];exact Grope.stage_subset _
 · intro p
   rw[Grope.singleStage_W]
   have ⟨_, g⟩ := Grope.hasStages_attach.mp p.choose_spec
   refine union_subset .rfl (iUnion_subset fun i => ?_)
   refine (show (a i).support ⊆ (a i).root.image by nth_rw 1 [Grope.eq_leaf (g i)];exact .rfl).trans
      ((b.entry_offRoot i).trans r.offRoot_subset)
 change (Grope.singleStage r).support ⊆ _
 rw[Grope.singleStage_W, r.support_of_plain (by simp[e])]

end TrimmedBranches

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Geometry.DiskEmbedding
open OAI.Topology (CompactGraph)
open OAI.Topology.Cell (SquareCircle Plane)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages (squareCircleHomeo complexToSquare torusPoint AttachingChart UnitCircle circleVal polarPoint)
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

open DiskEmbedding.TowerReduction

variable {p q : AttachingChart} {U X : Set ComplexPlanePair}

abbrev ProtectedRegion := DiskEmbedding.HandleStages.StageSpine

lemma stops_at_depth_zero {I : Type}[Finite I] {p} {a : Stage p I} (g : HasHeight 0 a) :
      ∃C, a.AdmitsModel C ∧ HasPlugs C := by
 obtain ⟨v, x, y, -⟩ :=
   g.exists_small_tori (fun _ => (0 : ℝ)) 0 1 (fun _ _ _ _ => by simp) continuous_const.continuousOn
     one_pos
 exact ⟨_, x, y⟩

lemma hasHeight_append {I : Type}[Finite I] {J : I→Type}[∀i, Finite (J i)] {a : Stage p I}
  {b : Children (κ := J) a} (w : Attachable a b) {n m}
  (k : (m = 0 ∧ n = 0 ∧ ∃C, a.AdmitsModel C) ∨ (m = n+1 ∧ AdmitsFolds a))
  (t : ∀i, HasHeight n (b i)) :
   HasHeight m (w.attach a b) := by
 rcases k with ⟨rfl,rfl,C,h⟩|⟨rfl,h⟩
 · choose D U P using fun i => stops_at_depth_zero (t i)
   exact HasHeight.of_plugs (DiskEmbedding.TowerReduction.composeTori C D) (h.append w U)
     (fun ⟨i, k⟩ => Composition.exists_plug C D i k (P i _))
 exact HasHeight.extend_fold a b w t h

structure IteratedCut (p : AttachingChart) (U X : Set ComplexPlanePair) (n : ℕ) where
    Index : Type
    [finite : Finite Index]
    cut : Stage p Index
    hasHeight : HasHeight n cut
    outside_subset : cut.carrier\U ⊆ attachingImage p
    covers : X ⊆ cut.carrier
    disjoint_lip : Disjoint cut.side X
    regions : Index→Set ComplexPlanePair
    admissible : ∀j, ProtectedRegion cut.carrier U AdmitsGrope (cut.exit j) (regions j)
    pairwise_disjoint : Pairwise (Disjoint on regions)
    avoids : ∀j, Disjoint X (regions j)
    subset : ∀j, regions j ⊆ U
attribute [instance] IteratedCut.finite

variable {n m : ℕ}

lemma IteratedCut.mono (b : IteratedCut p U X n) {V} (v : V ⊆ X) : Nonempty (IteratedCut p U V n) :=
  ⟨{b with covers := v.trans b.covers, disjoint_lip := b.disjoint_lip.mono_right v, avoids := fun _ => (b.avoids _).mono_left v}⟩

lemma IteratedCut.subset_of_roots_subset (b : IteratedCut p U X n) {V} (v : U ⊆ V)
    (r : attachingImage p ⊆ V) :
   b.cut.carrier ⊆ V := by
    intro x h
    by_cases k : x ∈ U
    · exact v k
    exact r (b.outside_subset ⟨h, k⟩)

lemma ProtectedRegion.grow {U V P K T : Set ComplexPlanePair}
   (m : ProtectedRegion K V AdmitsGrope q P)
   (z : P ⊆ V)(o : IsOpen V)
   (h : V ⊆ U) (f : T ∩ V ⊆ K) : ProtectedRegion T U AdmitsGrope q P := by
 refine ⟨m.hasArcSpine.mono h, fun S v u => ?_⟩
 obtain ⟨A, r, b, d⟩ := m.stage_in_nhds (S∩V) (v.inter o) (subset_inter u z)
 exact ⟨_, r.trans inter_subset_left, b,
    disjoint_left.mpr fun _ k w => disjoint_left.mp d k (f ⟨w, (r (interior_subset k)).2⟩)⟩

variable {I : Type}[Finite I] {a : Stage p I}
variable {N Y : I→Set ComplexPlanePair}
variable (b : ∀j, IteratedCut (a.exit j) (N j\a.carrier) (Y j) n)

abbrev appendCuts := Children (κ := fun j => (b j).Index) a

abbrev branchCuts : appendCuts b := fun j => (b j).cut

structure ExitNeighborhoods (a : Stage p I) (U : Set ComplexPlanePair)
    (N : I→Set ComplexPlanePair) :
    Prop where
    subset : ∀i, N i ⊆ U
    contains_roots : ∀i, attachingImage (a.exit i) ⊆ N i
    isOpen : ∀i, IsOpen (N i)
    disjoint : Pairwise (Disjoint on N)

variable (g : ExitNeighborhoods a U N)
include g b
omit [Finite I] in
lemma branchCut_subset (i) : (branchCuts b i).carrier ⊆ N i :=
  (b i).subset_of_roots_subset sdiff_subset (g.contains_roots _)

omit [Finite I] in
lemma branchCuts_glue : Attachable a (branchCuts b) :=
  ⟨fun j _ k => (b j).outside_subset ⟨k.2, fun e => e.2 k.1⟩,
  fun i j h => (g.disjoint h).mono (branchCut_subset b g i) (branchCut_subset b g j)⟩

theorem assemble_iteratedCut
  (u : X ⊆ a.carrier) (s : Disjoint a.side X)
  (r : a.carrier\U ⊆ attachingImage p)
  (k : (m = 0 ∧ n = 0 ∧ ∃C, a.AdmitsModel C) ∨ (m = n+1 ∧ AdmitsFolds a))
  (w : ∀i, attachingImage (a.exit i)∩X ⊆ Y i)
  (v : ∀i, a.carrier ∩ Y i ⊆ X) :
   Nonempty (IteratedCut p U (X∪⋃i, Y i) m) := by
 let z := branchCuts_glue b g
 let f := z.attach a (branchCuts b)
 refine ⟨{
    Index := Σi, (b i).Index
    cut := f
    hasHeight := hasHeight_append z k (fun i => (b i).hasHeight)
    outside_subset := ?ar
    covers := union_subset_union u (iUnion_mono fun i => (b i).covers)
    disjoint_lip := ?shade
    regions := fun j => (b j.1).regions j.2
    admissible := ?firm
    pairwise_disjoint := ?dis
    avoids := ?away
    subset := fun ⟨i, t⟩ => ((b i).subset t).trans (sdiff_subset.trans (g.subset i)) }⟩

 case ar =>
  rintro x ⟨(l|l),q⟩
  · exact r ⟨l, q⟩
  obtain ⟨i, t⟩ := mem_iUnion.mp l
  exact (q (g.subset i (branchCut_subset b g _ t))).elim
 case shade =>
  rw[show f.side = a.side∪⋃i, (b i).cut.side from rfl, disjoint_union_left, disjoint_union_right,
       disjoint_iUnion_right, disjoint_iUnion_left]
  refine ⟨⟨s, fun i => disjoint_left.mpr fun _ l y => disjoint_left.mp s l
        (v i ⟨a.side_subset l, y⟩)⟩,
        fun i => ?_⟩
  rw[disjoint_union_right, disjoint_iUnion_right]
  refine ⟨disjoint_left.mpr fun _ l y => disjoint_left.mp (b i).disjoint_lip l
        (w i ⟨z.inter_subset _ ⟨u y, (b i).cut.side_subset l⟩, y⟩), fun j => ?_⟩
  by_cases d : i = j
  · subst j;exact (b i).disjoint_lip
  exact (z.disjoint_children d).mono (b i).cut.side_subset (b j).covers
 case firm =>
  rintro ⟨i, t⟩
  refine ProtectedRegion.grow ((b i).admissible t) ((b i).subset _)
    ((g.isOpen i).sdiff a.compact.isClosed)
      (sdiff_subset.trans (g.subset i)) ?_
  rintro x ⟨(l|l),h⟩
  · exact (h.2 l).elim
  obtain ⟨j, t⟩ := mem_iUnion.mp l
  by_cases d : i = j
  · subst j;exact t
  exact (disjoint_left.mp (g.disjoint d) h.1 (branchCut_subset b g _ t)).elim
 case dis =>
  rintro ⟨i, t⟩ ⟨j, y⟩ n
  by_cases d : i = j
  · subst j
    exact (b i).pairwise_disjoint (show t ≠ y from fun e => n (e ▸ rfl))
  exact (g.disjoint d).mono (((b i).subset t).trans sdiff_subset)
    (((b j).subset y).trans sdiff_subset)
 case away =>
  rintro ⟨i, t⟩
  rw [disjoint_union_left, disjoint_iUnion_left]
  refine ⟨disjoint_right.mpr fun _ j y => ((b i).subset t j).2 (u y), fun j => ?_⟩
  by_cases d : j = i
  · subst j;exact (b i).avoids t
  exact (g.disjoint d).mono ((b j).covers.trans (branchCut_subset b g _))
    (((b i).subset t).trans sdiff_subset)

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Geometry.DiskEmbedding
open OAI.Topology (CompactGraph)
open OAI.Topology.Cell (SquareCircle Plane)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages (squareCircleHomeo complexToSquare torusPoint AttachingChart UnitCircle circleVal polarPoint)
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

open DiskEmbedding.TowerReduction (HasHeight NestedStage)
open Grope (attach Embedded)

def GropeSpineExistence : Prop :=
  ∀{U : Set ComplexPlanePair}{x : Grope}{p : AttachingChart}, IsOpen U→ x.Embedded →
     MatchesScale p x.root.chart → GropeThickening.extendedSupport p x ⊆ U →
       Disjoint (attachingImage p) x.offRoot → KillsNearbyLoops U x.support →
         Topology.EmbeddedArc.HasArcSpine U (GropeThickening.extendedSupport p x)

variable {x : Grope} {U V : Set ComplexPlanePair}

structure AdmissibleNeighborhood (x : Grope) (U : Set ComplexPlanePair) : Prop where
   isOpen : IsOpen U
   embedded : x.Embedded
   offRoot_subset : x.offRoot ⊆ U
   entrance : Entrance x.root U

abbrev HasIteratedCut (x : Grope) (l : List StageKind) (n : ℕ) (p : AttachingChart)
    (U : Set ComplexPlanePair) :
    Prop :=
    ∃h : Subgrope x l, Nonempty (IteratedCut p U h.grope.support n)

variable {m v : StageKind} {n : ℕ} {l d : List StageKind} {r : GropeStage m} {a : r.FreeTip→Grope}
  {δ ρ : ℝ}
variable (k : TrimmedBranches a l δ)

lemma exists_disjoint_regions (p : AdmissibleNeighborhood (attach r a) U) :
 ∃N : r.surface.AxisIndex→Set ComplexPlanePair, (∀i, IsOpen (N i) ∧ (k.trimmed i).support ⊆ N i ∧
     N i ⊆ U) ∧
            Pairwise (Disjoint on N) :=
  Grope.disjoint_open_neighborhoods p.isOpen (fun _ => (Grope.isCompact_support _).isClosed)
     (fun i => (k.trims i).support_subset.trans ((k.contained i).trans p.offRoot_subset))
       k.disjoint_supports

variable {N : r.surface.AxisIndex→Set ComplexPlanePair}

abbrev branchExterior (r : GropeStage m) (N : r.surface.AxisIndex→Set ComplexPlanePair) (δ i) :=
  N i \ body r.surface δ

lemma admissible_branch (i : r.surface.AxisIndex) (o : IsOpen V) (h : (k.trimmed i).support ⊆ V) :
    AdmissibleNeighborhood (k.trimmed i) (V\body r.surface δ) := by
 refine ⟨o.sdiff k.width.isCompact_body.isClosed, k.trimmed_embedded i,
     fun _ j => ⟨h j.1, disjoint_right.mp (k.disjoint_body i) j⟩, ?_⟩
 intro x u
 filter_upwards [(k.exits i).exterior_iff _ u, (k.trims i).final_eq.eventuallyEq_at u,
    ((k.trimmed i).root.regular.smoothAt _ u).cont.eventually (o.eventually_mem
      (h ((k.trimmed i).root_subset (mem_image_of_mem _ u))))] with y e f b
 exact ⟨fun j => e.mp (fun d => j.2 (f ▸ d)), fun q => ⟨b, f ▸ e.mpr q⟩⟩

structure ExitCharts (k : TrimmedBranches a l δ) (ρ : ℝ)
    (N : r.surface.AxisIndex→Set ComplexPlanePair) where
   legal : ValidRadii δ ρ
   charts : r.surface.AxisIndex→AttachingChart
   fits_root(i) : FitsRoot (charts i) (k.trimmed i).root.chart ρ
   fits_exit(i) : FitsRoot (charts i) (exitChart r.surface δ i) ρ
   full (i) : FillsCollar (charts i) (branchExterior r N δ i)
   roots_subset(i) : attachingImage (charts i) ⊆ N i

structure BranchNeighborhoods (k : TrimmedBranches a l δ) (U : Set ComplexPlanePair)
    (N : r.surface.AxisIndex→Set ComplexPlanePair) :
    Prop where
  covers(i) : (k.trimmed i).support ⊆ N i
  isOpen(i) : IsOpen (N i)
  subset(i) : N i ⊆ U
  disjoint : Pairwise (Disjoint on N)
  admissible : OutsideAtRoot r.surface δ U

variable (t : BranchNeighborhoods k U N)

include t in
lemma BranchNeighborhoods.admissible_exterior (i) :
    AdmissibleNeighborhood (k.trimmed i) (branchExterior r N δ i) :=
 admissible_branch _ i (t.isOpen i) (t.covers i)

include t in
lemma eventually_exitCharts :
   ∀ᶠρ in 𝓝[>] 0, Nonempty (ExitCharts k ρ N) := by
 filter_upwards [eventually_validRadii k.width.pos, eventually_all.mpr fun i =>
     exists_matching_chart ((t.admissible_exterior k i).entrance) ((k.trims i).final_eq)
       (t.isOpen i) ((Grope.root_subset _).trans (t.covers i))]
    with ρ c s

 choose x h y C z using s
 exact ⟨⟨c, x, h, y, C, z⟩⟩

theorem exists_branchNeighborhoods (u : AdmissibleNeighborhood (attach r a) U)
    (b : ∀i, (a i).HasStages (v::l)) :
   ∀ᶠδ in 𝓝[>] 0, ∃(k : TrimmedBranches a (v::l) δ), ∃N, BranchNeighborhoods k U N := by
 filter_upwards[eventually_trimmedBranches a u.embedded b,
    (eventually_outsideAtRoot r.surface u.isOpen u.entrance (r.surface_subset_offRoot.trans ((Grope.offRoot_stage_subset a).trans u.offRoot_subset))).filter_mono nhdsWithin_le_nhds]
    with δ k f
 obtain ⟨k⟩ := k
 obtain ⟨N, g, y⟩ := exists_disjoint_regions k u
 exact ⟨k, N, fun i => (g i).2.1, fun i => (g i).1, fun i => (g i).2.2, y, f⟩

abbrev extendedStages := cappedStages []++[.capped]

def DepthStep (m : StageKind) (n j : ℕ) : Prop :=
   j = 0 ∧ n = 0 ∨ j = n+1 ∧ m=.plain

lemma untwisted_axes (r : GropeStage m) : UntwistedAxes r.surface (m=.plain) :=
  fun _ u => r.untwisted_tip _ (u.symm)

variable {p : AttachingChart}

theorem iteratedCut_succ {j} (k : TrimmedBranches a (v::(d++extendedStages)) δ)
    (t : BranchNeighborhoods k U N)
    (g : ExitCharts k ρ N)
    (pm : FitsRoot p r.surface.root.chart δ)
    (u : DepthStep m n j)
    (h : ∀i, HasIteratedCut (k.trimmed i) (v::d) n (g.charts i) (branchExterior r N δ i)) :
    HasIteratedCut (attach r a) (m::v::d) j p U := by
 choose y hy using h
 let c : BoundaryCharts r.surface p g.legal g.charts := ⟨k.width, pm, g.fits_exit⟩
 let A := cut c (untwisted_axes r)
 have L : ExitNeighborhoods A U N := ⟨t.subset, g.roots_subset, t.isOpen, t.disjoint⟩
 have Z(i) : IteratedCut (A.exit i) (N i \ A.carrier) (y i).grope.support n := (hy i).some
 obtain ⟨G, x⟩ := k.exists_retained_subgrope y
 have a : Nonempty (IteratedCut p U (k.retainedSpine y) j) :=
   assemble_iteratedCut Z L (spine_subset _ k.exits)
    (c.disjoint_spine k.exits) (t.admissible _ pm) ?cost ?w ?v
 exact ⟨_, a.some.mono x⟩
 case cost =>
  obtain ⟨⟨C, e, -⟩, w⟩ := c.emits (untwisted_axes r)
  exact Or.imp (fun x => ⟨x.1, x.2, C, e⟩) (fun x => ⟨x.1, w x.2⟩) u

 case w =>
  intro i
  apply (c.upperSplit_exitCircle k.exits i).trans
  refine Subset.trans ?_ (y i).grope.root_subset
  rw[(y i).root_agrees.Z_eq, FramedLoop.image, (k.trims i).final_eq.image_eq]
  exact .rfl

 case v =>
  rintro i x ⟨w, u⟩
  have v : x ∈ (k.trimmed i).root.image := Classical.byContradiction fun e =>
     disjoint_left.mp (k.disjoint_body i) w ⟨(y i).subset u, e⟩
  exact Or.inr (mem_iUnion.mpr ⟨i, (k.trims i).root_subset_collar v⟩)

theorem cut_of_single_stage (fern : GropeSpineExistence)
    (k : TrimmedBranches a extendedStages δ)
    (t : BranchNeighborhoods k U N)
    (g : ExitCharts k ρ N)
    (pm : FitsRoot p r.surface.root.chart δ)
    (e : m=.plain) :
    HasIteratedCut (attach r a) [m] 0 p U := by
 let c : BoundaryCharts r.surface p g.legal g.charts := ⟨k.width, pm, g.fits_exit⟩
 let A := cut c (untwisted_axes r)
 have H (i : r.surface.AxisIndex) : ∃P ⊆ N i, Disjoint r.surface.support P ∧
        ProtectedRegion A.carrier (N i) AdmitsGrope (g.charts i) P := by
   have f := t.admissible_exterior k i
   obtain ⟨x, h, b, y, v, w, l⟩ :=
      (k.trimmed_embedded i).killsNearbyLoops_truncate (show (k.trimmed i).HasStages (cappedStages []++[.capped]) from k.trimmed_stages i) (by simp)
         (t.isOpen i) (t.covers i)
   have z : MatchesScale (g.charts i) x.root.chart :=
     ((g.fits_root i).matchesScale g.legal.2.1).congr b
   have ss : x.offRoot ⊆ branchExterior r N δ i := w.trans f.offRoot_subset
   have off : Disjoint (body r.surface δ) x.offRoot := (k.disjoint_body i).mono_right w
   have sub : GropeThickening.extendedSupport (g.charts i) x ⊆ N i :=
     union_subset (g.roots_subset i) (v.trans (t.covers i))
   refine ⟨_, sub, ?_, fern (t.isOpen i) h z sub (off.mono_left (A.exit_subset i)) l, ?_⟩
   · rw [GropeThickening.extendedSupport_eq z, disjoint_union_right]
     exact ⟨(disjoint_surface_support _ c.admissible).symm.mono_right (c.roots_subset_surface _),
         off.mono_left (support_subset ..)⟩
   intro S o d
   obtain ⟨B, u, r, a⟩ := exists_protected_region h ⟨_, y⟩ z ss f.isOpen (g.full i) o d
   exact ⟨B, u, r, disjoint_left.mpr fun _ j => (a j).2⟩
 choose P h d q using H
 obtain ⟨⟨C, z, f⟩, -⟩ := c.emits (untwisted_axes r)
 let L : IteratedCut p U r.surface.support 0 := {
   Index := r.surface.AxisIndex
   cut := A
   hasHeight := HasHeight.of_plugs _ z (f e)
   outside_subset := t.admissible _ pm
   covers := support_subset ..
   disjoint_lip := c.disjoint_support
   regions := P
   admissible := fun _ => (q _).mono (t.subset _)
   pairwise_disjoint := fun i j y => (t.disjoint y).mono (h i) (h j)
   avoids := d
   subset := fun i => (h i).trans (t.subset i) }
 obtain ⟨G, x⟩ := TrimmedBranches.exists_root_subgrope k.embedded e
 exact ⟨G, L.mono x⟩

inductive StageDepth : List StageKind→ℕ→Prop
| finalStage:StageDepth [.plain] 0
| succ {m n j v d}:StageDepth (v::d) n→ DepthStep m n j→ StageDepth (m::v::d) j

theorem eventually_iteratedCut (fern : GropeSpineExistence) (a : StageDepth l n)
    (b : AdmissibleNeighborhood x U) (g : x.HasStages (l++extendedStages)) :
   ∀ᶠδ in 𝓝[>] 0, ∀p : AttachingChart, FitsRoot p x.root.chart δ → HasIteratedCut x l n p U := by
 induction a generalizing x U with
 | finalStage =>
    obtain ⟨r, y, rfl, e⟩ := Grope.exists_firstStage g
    filter_upwards [exists_branchNeighborhoods (v := .plain) (l := [.plain, .capped, .capped,
            .capped]) b e]
       with δ h
    obtain ⟨k, u, L⟩ := h
    obtain ⟨ρ, ⟨j⟩⟩ := (eventually_exitCharts k L).exists
    intro p m
    exact cut_of_single_stage fern k L j m rfl
 | succ rc w ih=>
    obtain ⟨r, y, rfl, e⟩ := Grope.exists_firstStage g
    filter_upwards[exists_branchNeighborhoods b e] with δ h
    obtain ⟨k, u, L⟩ := h
    obtain ⟨ρ, ⟨j⟩, F⟩ := ((eventually_exitCharts k L).and
       (eventually_all.mpr fun i => ih (L.admissible_exterior k i) (k.trimmed_stages i))).exists
    intro p m
    exact iteratedCut_succ k L j m w (fun i => F i _ (j.fits_root i))

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Geometry.DiskEmbedding
open OAI.Topology (CompactGraph)
open OAI.Topology.Cell (SquareCircle Plane)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages (squareCircleHomeo complexToSquare torusPoint AttachingChart UnitCircle circleVal polarPoint)
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

open DiskEmbedding.TowerReduction (HasHeight NestedStage HasArbitraryHeight)

variable {U V : Set ComplexPlanePair} {p : AttachingChart} {n : ℕ}

lemma exists_scale_inter (v : p.FacesInward U) (o : IsOpen V) (h : p '' rootCircle ⊆ V) :
 ∀ᶠs : ℝ in 𝓝[>] 0, ∀(a : 0 < s)(b : s ≤ 1), (p.scale s a b).FacesInward (U∩V) := by
 have q : ∀ᶠx in 𝓝ˢ rootCircle, p x ∈ U∩V ↔ ‖x.1‖ < 1 := by
   apply eventually_nhdsSet_iff_forall.mpr
   intro x b
   filter_upwards[v.locally_inward _ (rootCircle_face b),
       ((InjectiveRegularOn.flat.mpr p.regularEmbeddingOn).smoothAt _
      (DiskEmbedding.HandleStages.openAttachingRegion_subset (rootCircle_face b))).cont.eventually (o.eventually_mem (h (mem_image_of_mem _ b)))]
    with x c d using (and_iff_left d).trans (c.trans (DiskEmbedding.HandleStages.mem_inwardSide _))
 exact ((eventually_near_fullCollar q).filter_mono nhdsWithin_le_nhds).mono fun _ j a b =>
    collar_of_full (v.isOpen.inter o) (p := p.scale _ a b) j

lemma realizes_depth(n) : ∃d, StageDepth (cappedStages d++[.plain]) n := by
 induction n with
 | zero =>
   use []
   exact (StageDepth.succ (StageDepth.succ (StageDepth.succ (StageDepth.succ StageDepth.finalStage
           (Or.inl ⟨rfl, rfl⟩))
         (Or.inl ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩))
 | succ n h=>
   obtain ⟨d, k⟩ := h
   exact ⟨.plain::d, StageDepth.succ k (Or.inr ⟨rfl, rfl⟩)⟩

theorem iteratedCut_after_scaling (fern : GropeSpineExistence) (n) (v : p.FacesInward U)
    (f : AdmitsGrope.holds p U) :
   ∃(x : Grope), x.Embedded ∧ x.offRoot ⊆ U ∧ (∃d, x.HasStages (cappedStages d)) ∧
     MatchesScale p x.root.chart ∧
   ∃(hi : ℝ)(h : 0 < hi)(q : hi ≤ 1), Nonempty (IteratedCut (p.scale hi h q) U x.support n) := by
 obtain ⟨x, b, u, l, ps, g⟩ := f
 obtain ⟨d, r⟩ := realizes_depth n
 obtain ⟨y, a, c, t, w⟩ :=
   b.add_plain_stages (ps := ps) v.isOpen u (by simpa[cappedStages, List.append_assoc] using g)
    (((d++[.capped, .capped])++[.plain])++extendedStages)
 have j := l.congr t
 have k := exists_matching_scale j (eventually_iteratedCut fern r ⟨v.isOpen, a, c, j.enters v⟩ w)
 obtain ⟨s, pos, h, δ, t₀, w, o⟩ := k.exists
 obtain ⟨z, ⟨L⟩⟩ := o _ w
 obtain ⟨q, _, g, d₀, -, e⟩ := Grope.split_hasStages z.hasStages
 have i := d₀.compatibleGrafts (e ▸ z.embedded)
 have l' : MatchesScale p z.grope.root.chart := j.congr z.root_agrees
 refine ⟨q, i.embedded, (show q.offRoot ⊆ z.grope.offRoot from e ▸ d₀.offRoot_subset).trans
     (z.offRoot_subset.trans c), ⟨d, g⟩, ?_,
     s, pos, h, L.mono (show q.support ⊆ z.grope.support from e ▸ d₀.support_subset) ⟩
 exact l'.congr (e.symm ▸ d₀.root_agrees.sym)

theorem ready_of_spineExistence (fern : GropeSpineExistence) : HasArbitraryHeight AdmitsGrope := by
 intro p U v f
 apply Eventually.frequently
 apply Eventually.of_forall
 intro n
 obtain ⟨x, d, u, g, j, hi, pos, q, ⟨B⟩⟩ := iteratedCut_after_scaling fern n v f
 have D : IsClosed (B.cut.side∪⋃i, B.regions i) :=
     B.cut.compact_side.isClosed.union (isClosed_iUnion_of_finite fun i => (B.admissible i).hasArcSpine.compact.isClosed)
 obtain ⟨L, o, r, k⟩ :=
   normal_exists_closure_subset x.isCompact_support.isClosed D.isOpen_compl (disjoint_left.mp
    (disjoint_union_right.mpr ⟨B.disjoint_lip.symm, disjoint_iUnion_right.mpr B.avoids⟩))
 have a:p '' rootCircle⊆L:=by rw[root_eq j];exact x.root_subset.trans r
 obtain ⟨s, t, m⟩ := ((exists_scale_inter v o a).and (Ioo_mem_nhdsGT pos)).exists

 refine ⟨{
   subregion := U∩L
   lo := s
   hi := hi
   pos := m.1
   lo_lt_hi := m.2
   hi_le_one := q
   Index := B.Index
   stage := B.cut
   outside_subset := B.outside_subset
   height := B.hasHeight
   spine := B.regions
   isStageSpine := B.admissible
   disjoint := B.pairwise_disjoint
   inward := t m.1 _
   subset := inter_subset_left
   disjoint_boundary := disjoint_left.mpr fun _ h w => k (closure_mono inter_subset_right h) (Or.inl w)
   disjoint_spines := fun i => disjoint_left.mpr fun z h w => k (subset_closure h.2)
             (Or.inr (mem_iUnion.mpr ⟨i, w⟩))
   valid := ⟨_, d, subset_inter u (x.offRoot_subset.trans r), j.scale _ _, g⟩}⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening
