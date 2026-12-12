import OAI.Geometry.DifferentialTopology.Surgery.BranchCharts

/-!
Extend a family of gropes and propagate local conditions on their supports from the root stage along
the new branches.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {B : Set ComplexPlanePair}
namespace GropeStage
variable {m : StageKind} {r : GropeStage m}

lemma propagates
    {C : r.FreeTip→Set ComplexPlanePair}
    (b : Disjoint r.support B)
    (c : ∀i, PropagatingSupport (r.boundaryAt i) (C i) B)
    (j : ∀i, r.support∩C i ⊆ (r.boundaryAt i).image)
    (d : Pairwise (fun i k => C i∩C k ⊆ r.support∪B)) :
   PropagatingSupport r.surface.root (r.support ∪ ⋃i, C i) B := by
  classical
  let Y(i : r.surface.AxisIndex) := if h : IsFreeTip m i.2 then C ⟨i, h⟩ else (r.cap i.1).support
  have w(i : r.FreeTip) : (r.boundaryAt i).image ⊆ r.surface.support :=
    (r.surface.exit_subset i.val).trans sdiff_subset
  have l : ∀p : r.surface.base.patches, m=.capped →(r.cap p).support ⊆ r.support := fun p e =>
    (r.cap_subset e p.prop).trans r.offRoot_subset
  have m'(i : r.surface.AxisIndex) : Y i ⊆ r.support∪⋃i, C i := by
     unfold Y
     split
     · rename_i h;exact (subset_iUnion C _).trans subset_union_right
     rename_i h;exact (l i.1 (fail_isFreeTip h).1).trans subset_union_left
  have y0(i : r.FreeTip) : Y i.val = C i := by
     unfold Y;rw[dite_eq_left i.property]
  have yeq : branchUnion r.surface Y = r.support∪⋃i, C i := by
     refine Subset.antisymm (union_subset (r.surface_subset.trans subset_union_left)
         (iUnion_subset m')) ?_
     rintro x ((j|⟨e,p,u,k⟩)|t)
     · left;exact j

     · refine Or.inr (mem_iUnion.mpr ⟨(⟨p,u⟩,TorusAxis.first),?_⟩)
       have n:¬ IsFreeTip m TorusAxis.first:=by rw[e];simp[IsFreeTip]
       unfold Y;rw[dite_eq_right n];exact k.1
     obtain ⟨i, q⟩ := mem_iUnion.mp t;exact Or.inr (mem_iUnion.mpr ⟨i.val, by rw[y0];exact q⟩)
  have s0 : ∀i, PropagatingSupport (r.surface.exit i) (Y i) B := by
    rintro ⟨p, s⟩
    unfold Y
    split
    · rename_i h;exact c ⟨(p, s), h⟩
    rename_i h
    obtain ⟨e, rfl⟩ := fail_isFreeTip h
    exact (FramedSurface.propagates _ (b.mono_left (l p e))).congr (r.root_agrees e p).sym

  have s1(i) : r.surface.support ∩ Y i = (r.surface.exit i).image := by
     refine Subset.antisymm ?_ (subset_inter ((r.surface.exit_subset i).trans sdiff_subset)
         (s0 i).root_subset)
     obtain ⟨p, s⟩ := i; unfold Y
     split
     ·rename_i h
      exact (inter_subset_inter_left _ r.surface_subset).trans (j ⟨(p, s), h⟩)
     rename_i h
     obtain ⟨e, rfl⟩ := fail_isFreeTip h
     exact le_of_eq ((r.meets_cap e p.prop).trans (r.root_agrees e p).Z_eq)
  rw [←yeq]
  apply AttachedSupports.propagates_root
  refine ⟨b.mono_left r.surface_subset, s0, s1, ?_⟩
  have yC(i : r.FreeTip)(k : r.surface.AxisIndex)(n : i.val ≠ k) :
      C i∩Y k ⊆ r.surface.support∪B := by
     intro x q

     suffices v : x ∈ r.support∪B from Or.imp (fun t => w _ (j i ⟨t, q.1⟩)) id v
     unfold Y at q
     split at q
     · rename_i h
       exact @d i ⟨k, h⟩ (mt (congr_arg _) n) _ q
     rename_i h;exact Or.inl (l k.1 (fail_isFreeTip h).1 q.2)
  rintro ⟨p, i⟩ ⟨q, k⟩ n
  by_cases u : IsFreeTip m i
  · rw[y0 ⟨(p, i), u⟩];exact yC ⟨_, u⟩ _ n
  by_cases v : IsFreeTip m k
  · rw[y0 ⟨(q, k), v⟩, inter_comm];exact yC ⟨_, v⟩ _ n.symm
  obtain ⟨e, rfl⟩ := fail_isFreeTip u
  obtain ⟨-, rfl⟩ := fail_isFreeTip v
  unfold Y;rw[dite_eq_right u, dite_eq_right v]
  exact (r.inter_caps_subset e p.prop q.prop (fun e => n (Prod.ext (Subtype.ext e) rfl))).trans
     subset_union_left

end GropeStage

namespace Grope

def extendedSupport(x : Grope) (a : x.TipIndex→Set ComplexPlanePair) : Set ComplexPlanePair :=
  x.support ∪ ⋃i, a i

structure PropagationData (x : Grope) (a : x.TipIndex→Set ComplexPlanePair)
    (B : Set ComplexPlanePair) :
    Prop where
  propagates : ∀i, PropagatingSupport (x.boundaryAt i) (a i) B
  meets_at_tips : ∀i, x.support∩a i ⊆ (x.boundaryAt i).image
  pairwise : Pairwise (fun i j => a i∩a j ⊆ x.support∪B)

variable {m : StageKind} {r : GropeStage m} {h : r.FreeTip→Grope} {x : Grope}
   {a : (Grope.attach r h).TipIndex→Set ComplexPlanePair}

def extendBranch (a : (Grope.attach r h).TipIndex→Set ComplexPlanePair) (i : r.FreeTip)
    (j : (h i).TipIndex) := a ⟨i, j⟩

def branchSupport (a : (Grope.attach r h).TipIndex→Set ComplexPlanePair) (i : r.FreeTip) :=
  extendedSupport (h i) (extendBranch a i)

lemma extendedSupport_attach :
    extendedSupport (Grope.attach r h) a = r.support ∪ ⋃i, branchSupport a i := by
  have e : (⋃j, a j) = ⋃i,⋃j, extendBranch a i j := iUnion_sigma _
  rw[extendedSupport, support, e]
  simp_rw[branchSupport, extendedSupport, iUnion_union_distrib]
  exact union_assoc ..

variable (g : (Grope.attach r h).Embedded) (l : PropagationData (Grope.attach r h) a B) (i : r.FreeTip)
include g l

omit g in lemma PropagationData.branch : PropagationData (h i) (extendBranch a i) B:= by
  refine ⟨fun j => l.propagates ⟨i, j⟩, fun j => (inter_subset_inter_left _
        (branch_subset h i)).trans
     (l.meets_at_tips ⟨i, j⟩), ?_⟩
  intro j k n p w
  rcases l.pairwise (fun e=>n (by cases e; rfl)) w with v|b

  · exact Or.inl <| (h i).boundaryAt_in _ <| l.meets_at_tips ⟨i,j⟩ ⟨v,w.1⟩
  exact Or.inr b

omit g in lemma PropagationData.inter_support_subset: (Grope.attach r h).support ∩ branchSupport a i ⊆ (h i).support:= by
 rintro x ⟨v,(m|u)⟩
 · exact m
 obtain ⟨j, w⟩ := mem_iUnion.mp u
 exact (h i).boundaryAt_in j <| l.meets_at_tips ⟨i,j⟩ ⟨v,w⟩
lemma PropagationData.inter_stage_subset_tip :
    r.support∩ branchSupport a i ⊆ (r.boundaryAt i).image := by
 rw[←(g.root_agrees i).Z_eq, ←g.inter_eq_root]
 exact subset_inter inter_subset_left
    ((inter_subset_inter_left _ (stage_subset _)).trans (l.inter_support_subset i))

lemma PropagationData.inter_branches_subset :
    Pairwise (fun i j => branchSupport a i∩branchSupport a j ⊆ r.support ∪ B) := by
  intro i j n x w
  by_cases t : x ∈ (Grope.attach r h).support
  · exact Or.inl (g.inter_subset_stage n ⟨l.inter_support_subset _ ⟨t, w.1⟩,
          l.inter_support_subset _ ⟨t, w.2⟩⟩)
  obtain ⟨q,c⟩:=mem_iUnion.mp <| Or.resolve_left w.1 (fun y=>t (branch_subset h i y))
  obtain ⟨p,d⟩:=mem_iUnion.mp <| Or.resolve_left w.2 (fun y=>t (branch_subset h j y))
  right
  exact (l.pairwise (mt (congr_arg Sigma.fst) n) ⟨c, d⟩).resolve_left t
omit g l

lemma PropagationData.propagates_root {y : x.TipIndex→Set ComplexPlanePair}
   (a : x.PropagationData y B)(v : x.Embedded)
   (d : Disjoint x.support B) :
    PropagatingSupport x.root (x.extendedSupport y) B := by
 induction x with
 | leaf f=>
    have : (⋃i, y i) = y () := by
       refine Subset.antisymm (iUnion_subset ?_) (subset_iUnion y _)
       rintro ⟨⟩;exact .rfl
    rw[extendedSupport, this, union_eq_self_of_subset_left (show (leaf f).support ⊆
          y () from (a.propagates ()).root_subset)]
    exact a.propagates ()
 | attach r h c=>
    rw[extendedSupport_attach]
    exact r.propagates (d.mono_left (stage_subset _))
       (fun i=>(c i (a.branch i) (v.sub i) (d.mono_left <| branch_subset h i)).congr
         ((v.root_agrees i).sym)) (a.inter_stage_subset_tip v) (a.inter_branches_subset v)

lemma Embedded.propagatingSupport (v : x.Embedded) {D : Set ComplexPlanePair}
    (s : Disjoint x.support D) :
    PropagatingSupport x.root x.support D := by
  let y(i : x.TipIndex) := (x.boundaryAt i).image
  have e : x.PropagationData y D :=
     ⟨fun _ => FramedLoop.propagatingSupport _, fun _ => inter_subset_right,
       fun i _ _ => (inter_subset_left.trans (x.boundaryAt_in i)).trans subset_union_left⟩
  have w := e.propagates_root v s
  rwa [extendedSupport, union_eq_self_of_subset_right (iUnion_subset x.boundaryAt_in)] at w

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Propagate along the regular locus of a terminal disk. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma finite_preimage {X Y : Type}[TopologicalSpace X]
   {f : X→Y}{K : Set X}{S : Set Y}
   (k : IsCompact K)(s : S.Finite)
   (v : ∀x ∈ K, ∃U∈𝓝 x, InjOn f U) :
   (K∩f ⁻¹' S).Finite := by
 classical
 choose! U i d using v
 obtain ⟨t, p, q⟩ := k.elim_nhds_subcover _ i
 have h := t.finite_toSet.biUnion (t := fun x => U x ∩ f ⁻¹' S) (fun x y =>
    (s.subset <| image_subset_iff.mpr fun x (h:x∈U _ ∩ f ⁻¹' S)=>h.2).of_finite_image
        ((d _ (p _ y)).mono inter_subset_left))
 refine h.subset ?_
 rintro z ⟨m, n⟩
 obtain ⟨x, j, w⟩ := mem_iUnion₂.mp (q m)
 exact mem_iUnion₂.mpr ⟨x, j, w, n⟩

variable {f : ChartMap} {U W M B : Set ComplexPlanePair}

lemma diskCap_radialArc
    {g : FramedLoop}
    (s : AgreesNearCircle f g.chart)
    (p : DiskCap f U)
    (d : Disjoint U g.image)
    (y : ∀x ∈ closedUnitDisk, ∀z ∈ closedUnitDisk, coreDisk f x = coreDisk f z→x = z ∨
        coreDisk f x ∈ B)
    (e : Disjoint g.image B)
    (b : B.Finite) :
     PropagatingSupport g (f '' zeroSection closedUnitDisk) B := by
   let M := f '' zeroSection closedUnitDisk
   have i : (zeroSection closedUnitDisk).Pairwise (fun x z => f x = f z→f x ∈ B) := by
     rintro ⟨x, k⟩ ⟨m, rfl : k = 0⟩ ⟨z, t⟩ ⟨r, rfl : t = 0⟩ n o
     exact (y _ m _ r o).resolve_left (mt (fun a => Prod.ext a rfl) n)
   have c : ContinuousOn f (zeroSection closedUnitDisk) :=
     fun x h => (p.regular _ h).smoothAt.cont.continuousWithinAt
   have l : rootCircle ⊆ zeroSection closedUnitDisk := by
     rintro _ ⟨x, rfl⟩; exact ⟨circle_mem_disk _, rfl⟩
   have r : f '' rootCircle = g.image := s.image_eq
   have a : g.image ⊆ M := r ▸ (image_mono (f := f) l : f '' rootCircle ⊆ M)
   have o (x)(m : x ∈ zeroSection closedUnitDisk)(n : f x ∉ B) :
       ∀ᶠz in 𝓝 x, f z ∈ M ↔ z ∈ zeroSection closedUnitDisk :=
      InjectiveImmersionOn.image_mem_iff_of_unique (isCompact_zeroSection isCompact_closedUnitDisk) m c (p.regular x m).toImmersionAt
         fun z t h => not_not.mp (fun j => n (i m t (Ne.symm j) h.symm))
   refine ⟨(isCompact_zeroSection isCompact_closedUnitDisk).image_of_continuousOn c, a,
       Or.inr ⟨fun x m => ?_, ?_⟩⟩
   · filter_upwards[s.eventuallyEq_at m, o x (l m) (disjoint_left.mp e
           (r ▸ mem_image_of_mem _ m))] with y d t
     exact d ▸ t
   intro W P t u v
   have s1 (z)(m : z ∈ closedUnitDisk) : ImmersionAt (coreDisk f) z :=
     (immersionAt_firstAxis z).compWith (p.regular (z, 0) ⟨m, rfl⟩).toImmersionAt
   have q : ball (0 : ℂ) 1 ⊆ closedUnitDisk :=
     fun _ h => mem_closedUnitDisk.mpr (mem_ball_zero_iff.mp h).le
   let D := ball (0 : ℂ) 1 \ (closedUnitDisk ∩ coreDisk f ⁻¹' B)
   have pre : IsPreconnected (coreDisk f '' D) := (SmoothDimLE.isPathConnected_diff
       (smoothDimLE_of_countable
         (finite_preimage isCompact_closedUnitDisk b (fun z m => (s1 z m).inj)).countable)
       (t := 0) plane_localDim
       (by decide) isOpen_ball ((convex_ball _ _).isConnected
         ⟨_, mem_ball_self one_pos⟩)).isConnected.isPreconnected.image _ (fun _ m =>
            (s1 _ (q m.1)).smoothAt.cont.continuousWithinAt)
   let T := M\(g.image∪B)
   have sub : T ⊆ coreDisk f '' D := by
     rintro _ ⟨⟨⟨x, z⟩, ⟨m, rfl : z = 0⟩, rfl⟩, n⟩
     refine ⟨x, ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedUnitDisk.mp m) ?_),
        fun j => n (Or.inr j.2)⟩, rfl⟩
     exact fun h => n (Or.inl (r ▸ mem_image_of_mem _ (rootCircle_unitCircleSet
             (mem_unitCircleSet.mpr h))))
   have back : coreDisk f '' D ⊆ T := by
     rintro _ ⟨x, m, rfl⟩
     exact ⟨⟨(x, 0), ⟨q m.1, rfl⟩, rfl⟩, not_or.mpr ⟨disjoint_left.mp d
       (p.interior x (mem_ball_zero_iff.mp m.1)), fun i => m.2 ⟨q m.1, i⟩⟩⟩
   have reg : T ⊆ regularSheetLocus W := by
     intro z j
     refine RegularSheetAt.congr (?_ : RegularSheetAt M z) (t _ j)
     obtain ⟨x, m, rfl⟩ := sub j
     refine ⟨f, (x, 0), rfl, p.regular _ ⟨q m.1, rfl⟩, rfl, ?_⟩
     filter_upwards[o (x, 0) ⟨q m.1, rfl⟩ (fun n => j.2 (Or.inr n)),
         continuousAt_fst.eventually (isOpen_ball.eventually_mem m.1)] with w h i
     exact h.trans (and_iff_right (q i))
   have h := u.of_meets (sub.antisymm back ▸ pre) reg (v.some (by
      intro x m
      have w : ∀ᶠy in 𝓝 x, y ∉ B := b.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp e m)
      filter_upwards [w] with y h l
      exact ⟨l.1, not_or.mpr ⟨l.2, h⟩⟩))
   exact (g.dim_le.union (OAI.Geometry.DifferentialTopology.smoothDimLE_of_countable
         b.countable)).subset
      (fun x m => not_not.mp fun n => m.2 (h ⟨m.1, n⟩))

namespace GropeFamily
variable {I : Type} {V : Set ComplexPlanePair} {G : GropeFamily I V}

structure PropagationData (G : GropeFamily I V) (N : Set ComplexPlanePair)
    (K : I→Set ComplexPlanePair) (B : Set ComplexPlanePair) :
    Prop where
  disjoint : G.Disjoint
  union_eq : N=⋃i, (G i).collar.collar∪K i
  propagates : ∀i, PropagatingSupport (G i).collar.root (K i) B
  subset : ∀i, K i ⊆ V
  avoids : ∀i, _root_.Disjoint (G i).collar.collar B
  meets_root:∀i j,(G i).collar.collar∩K j ⊆ {x|i=j ∧ x∈(G i).collar.root.image}
  pairwise : Pairwise (fun i j => K i∩K j ⊆ B)

lemma Disjoint.propagationData (a : G.Disjoint) :
    PropagationData G G.support (fun i => (G i).grope.support) ∅:=by
 refine ⟨a, rfl, fun i => PropagatingSupport.congr ((G i).embedded.propagatingSupport
       (disjoint_empty _)) (G i).root_agrees.sym,
    fun i => (G i).grope_subset.trans (G i).support_subset, fun _ => (disjoint_empty _), ?_, ?_⟩
 · intro i j x w
   have e : i = j :=
     not_not.mp fun h => disjoint_left.mp (a h) ((G i).collar_subset w.1) ((G j).grope_subset w.2)
   subst j; exact ⟨rfl, (G i).collar_inter_support ▸ w⟩
 intro i j n x h; exact (disjoint_left.mp (a n) ((G i).grope_subset h.1) ((G j).grope_subset h.2)).elim

variable {d : G.TipIndex→ChartMap}

def extendedGrope (d : G.TipIndex→ChartMap) (i : I) : Set ComplexPlanePair :=
  (G i).grope.extendedSupport (fun j => d ⟨i, j⟩ '' zeroSection closedUnitDisk)

namespace GenericCaps
variable (m : G.GenericCaps d)
include m

lemma meets_at_root(j : G.TipIndex) :
   G.support∩ d j '' zeroSection closedUnitDisk ⊆ (G.tip j).image := by
 rintro _ ⟨s, ⟨x, k⟩, ⟨p, rfl : k = 0⟩, rfl⟩
 exact m.boundary_mem <| le_antisymm (mem_closedUnitDisk.mp p)
    (not_lt.mp fun h => ((m.diskCaps j).interior _ h).2 s)

lemma inter_support_subset(i : I) :
    G.support∩extendedGrope d i ⊆ (G i).grope.support := by
  rintro x ⟨p,(y|u)⟩
  · exact y
  obtain ⟨j, k⟩ := mem_iUnion.mp u
  exact (G i).grope.boundaryAt_in _ (m.meets_at_root ⟨i, j⟩ ⟨p, k⟩)

lemma inner_doublePoints{j k : G.TipIndex} {y : ComplexPlanePair} (r : y ∉ G.support)
    {x z : ℂ}(p : x ∈ closedUnitDisk)(q : z ∈ closedUnitDisk)
    (l : (j, x) ≠ (k, z))
    (e : coreDisk (d j) x = y)
    (f : coreDisk (d k) z = y) : y ∈ G.doublePoints d :=
    ⟨⟨_, ⟨trivial, p⟩, _, ⟨trivial, q⟩, l, e, f⟩, m.sub ⟨(j, x), ⟨trivial, p⟩, e⟩, r⟩

lemma rootCircle_of_mem {j : G.TipIndex} {x : ℂ} (r : coreDisk (d j) x ∈ G.support)
    (p : x ∈ closedUnitDisk) : (x, 0) ∈ rootCircle :=
    rootCircle_unitCircleSet (mem_unitCircleSet.mpr <| le_antisymm (mem_closedUnitDisk.mp p)
      (not_lt.mp fun h => ((m.diskCaps j).interior _ h).2 r))

lemma propagates_cap [Finite I] (j : G.TipIndex) :
   PropagatingSupport (G.tip j) (d j '' zeroSection closedUnitDisk) (G.doublePoints d) := by
 refine diskCap_radialArc (m.agrees j) (m.diskCaps j)
   (disjoint_left.mpr fun _ x n=>x.2 <| G.tip_subset _ n) ?_
   (disjoint_left.mpr fun _ x n=>n.2.2 <| G.tip_subset _ x) m.finite_doublePoints
 intro x p z q e
 by_cases r : coreDisk (d j) x ∈ G.support
 · have a := m.rootCircle_of_mem r p
   have b := m.rootCircle_of_mem (e ▸ r) q
   left
   exact congr_arg Prod.fst ((G.tip j).regular.inj a b
      (((m.agrees j).eqOn a).symm.trans <| e.trans ((m.agrees j).eqOn b)))

 by_cases h : x = z
 · exact Or.inl h
 exact Or.inr (m.inner_doublePoints r p q (mt (congr_arg Prod.snd) h) rfl e.symm)

lemma inter_subset :
    Pairwise (fun j k : G.TipIndex => (d j '' zeroSection closedUnitDisk)∩
        (d k '' zeroSection closedUnitDisk) ⊆ G.support∪G.doublePoints d) := by
  intro j k n y
  by_cases r : y ∈ G.support
  · intro;left;exact r
  rintro ⟨⟨⟨x, v⟩, ⟨p, rfl : v = 0⟩, e⟩, ⟨⟨z, v⟩, ⟨q, rfl : v = 0⟩, f⟩⟩
  exact Or.inr (m.inner_doublePoints r p q (mt (congr_arg Prod.fst) n) e f)

lemma propagationData_at [Finite I] (i : I) :
    Grope.PropagationData (G i).grope (fun j => d ⟨i, j⟩ '' zeroSection closedUnitDisk)
      (G.doublePoints d) := by
   refine ⟨fun j => m.propagates_cap ⟨i, j⟩, fun j =>
        (inter_subset_inter_left _ ((G i).grope_subset.trans (G.grope_subset i))).trans
           (m.meets_at_root ⟨i, j⟩), ?_⟩
   intro j k n y h
   exact (m.inter_subset (fun e => n (by cases e; rfl)) h).imp
      (fun w => (G i).grope.boundaryAt_in j (m.meets_at_root ⟨i, j⟩ ⟨w, h.1⟩)) id

omit m in lemma cappedSupport_eq_union:G.cappedSupport d=⋃i,(G i).collar.collar∪extendedGrope d i:=by
 have h :
     diskUnion d univ=⋃i,⋃j : (G i).grope.TipIndex, d ⟨i, j⟩ '' zeroSection closedUnitDisk := by
   ext x
   constructor
   · rintro ⟨⟨⟨i, j⟩, t⟩, m, rfl⟩
     exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, (t, 0), ⟨m.2, rfl⟩, rfl⟩⟩
   intro w
   obtain ⟨i, w⟩ := mem_iUnion.mp w
   obtain ⟨j, ⟨t, z⟩, ⟨p, rfl : z = 0⟩, rfl⟩ := mem_iUnion.mp w
   exact ⟨(⟨i, j⟩, t), ⟨trivial, p⟩, rfl⟩
 rw [cappedSupport, h]
 simp_rw[extendedGrope, Grope.extendedSupport, ←union_assoc]
 rw[iUnion_union_distrib]; rfl

lemma propagationData [Finite I] :
   PropagationData G (G.cappedSupport d) (extendedGrope d) (G.doublePoints d) := by
 refine ⟨m.disjoint, cappedSupport_eq_union, fun i => ((m.propagationData_at i).propagates_root
       (G i).embedded
      (disjoint_left.mpr fun _ x n=> n.2.2 (G.grope_subset i <| (G i).grope_subset x))).congr (G i).root_agrees.sym,
   fun i=> ?_,fun i=>disjoint_left.mpr fun _ x n=> n.2.2 (G.grope_subset _ <| (G i).collar_subset x),?_,?_⟩
 · exact fun _ y => m.support_subset (cappedSupport_eq_union ▸ (mem_iUnion.mpr ⟨i, Or.inr y⟩))
 · intro i j x h
   have u := (G i).collar_subset h.1
   have q := m.inter_support_subset _ ⟨G.grope_subset _ u, h.2⟩
   have e : i = j := not_not.mp fun n => disjoint_left.mp (m.disjoint n) u ((G j).grope_subset q)
   subst j;exact ⟨rfl, (G i).collar_inter_support ▸ ⟨h.1, q⟩⟩
 intro i j n x h
 have u : x ∉ G.support :=
   fun r => disjoint_left.mp (m.disjoint n) ((G i).grope_subset (m.inter_support_subset _ ⟨r, h.1⟩))
     ((G j).grope_subset (m.inter_support_subset _ ⟨r, h.2⟩))
 obtain ⟨l,q⟩:=mem_iUnion.mp (Or.resolve_left h.1 (fun r=>u (G.grope_subset i <| (G i).grope_subset r)))
 obtain ⟨p,w⟩:=mem_iUnion.mp (Or.resolve_left h.2 (fun r=>u (G.grope_subset j <| (G j).grope_subset r)))
 exact (m.inter_subset (mt (congr_arg Sigma.fst) n) ⟨q, w⟩).resolve_left u

end GenericCaps

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma CollarGerm.frequently_mem_diff
  {g : FramedLoop}{N : Set ComplexPlanePair}{L : Set ℂ}{t : UnitCircle}
  (m : CollarGerm g N L)
  (l : ∃ᶠr in 𝓝 (1 : ℝ), r ≠ 1 ∧ r • t.val ∈ L) :
    ∃ᶠy in 𝓝 (g.circle t), y ∈ N\g.image := by
 let f (r : ℝ) : ComplexPlanePair := (r • t.val, 0)
 have h:f 1=rootParam t:=by simp[f,rootParam]
 have i : f 1 ∈ rootCircle := h ▸ rootParam_rootCircle _
 have c:ContinuousAt f 1:=by unfold f;fun_prop
 rw[FramedLoop.circle, comp_apply, ←h]
 apply ((g.regular.smoothAt _ i).cont.comp c).frequently
 refine (l.and_eventually ((eventually_gt_nhds (show 0<(1:ℝ) from one_pos)).and <|
    c.eventually ((m _ i).and (g.collarGerm _ i)))).mono ?_
 intro x r
 refine ⟨r.2.2.1.mpr ⟨r.1.2, rfl⟩, fun d => r.1.1 ?_⟩
 have j := mem_unitCircleSet.mp (r.2.2.2.mp d).1
 rw [show (f x).1 = x • t.val from rfl, norm_smul, UnitSphere.unit, mul_one,
     Real.norm_of_nonneg r.2.1.le] at j
 exact j

lemma ExteriorCollar.outer {V} (s : ExteriorCollar V) (t : UnitCircle) :
    ∃ᶠy in 𝓝 (s.root.circle t), y ∈ s.openCollar := by
 have j : ∃ᶠr in 𝓝 (1 : ℝ), r ∈ Ioi 1 := frequently_mem_iff_neBot.mpr
     (show (𝓝[>] (1 : ℝ)).NeBot from inferInstance)
 exact s.agrees.frequently_mem_diff (j.mono fun r p =>
    ⟨(mem_Ioi.mp p).ne', show 1 ≤ ‖r • t.val‖ from by
       rw[norm_smul, UnitSphere.unit, mul_one, Real.norm_of_nonneg
           (one_pos.trans (mem_Ioi.mp p)).le]
       exact (mem_Ioi.mp p).le⟩)

lemma CollarGerm.inside{N} {g : FramedLoop} (m : CollarGerm g N closedUnitDisk) (t : UnitCircle) :
     ∃ᶠy in 𝓝 (g.circle t), y ∈ N\g.image := by
 have j : ∃ᶠr in 𝓝 (1 : ℝ), r ∈ Iio 1 := frequently_mem_iff_neBot.mpr
     (show (𝓝[<] (1 : ℝ)).NeBot from inferInstance)
 exact m.frequently_mem_diff ((j.and_eventually (eventually_gt_nhds one_pos)).mono fun r p =>
    ⟨(mem_Iio.mp p.1).ne, mem_closedUnitDisk.mpr (by
       rw[norm_smul, UnitSphere.unit, mul_one, Real.norm_of_nonneg p.2.le]
       exact (mem_Iio.mp p.1).le)⟩)

namespace GropeFamily
variable {V N P B : Set ComplexPlanePair} {I : Type} {G : GropeFamily I V}

structure Propagation (G : GropeFamily I V) (N : Set ComplexPlanePair) : Prop where
  collar_agrees : ∀i, AgreeNear (G i).collar.openCollar (G i).collar.collar N
  propagates : ∀{P}, PropagatesAcrossBranches N P→(∀i, (P∩(G i).collar.openCollar).Nonempty)→ SmoothDimLE 1 (N\P)

lemma Propagation.collars_regular (b : Propagation G N) (i : I) :
    (G i).collar.openCollar ⊆ regularSheetLocus N := fun x m =>
  ((G i).collar.regular x m).congr (b.collar_agrees i x m)

lemma Propagation.area (b : Propagation G N) (i : I) :
   AgreeNear (G i).collar.openCollar (G i).collar.openCollar N := fun x m => by
  filter_upwards[b.collar_agrees i x m,
      (G i).collar.root.isCompact_image.isClosed.isOpen_compl.mem_nhds m.2] with y u t
  exact u.trans (and_iff_left t).symm

lemma Propagation.eq_regularLocus (b : Propagation G N) (u : PropagatesAcrossBranches N P)
   (h : ∀i, (P∩(G i).collar.openCollar).Nonempty) : P = regularSheetLocus N :=
  u.eq_regularLocus (b.propagates u h)

namespace PropagationData
variable [Finite I] {K : I→Set ComplexPlanePair} (b : G.PropagationData N K B) (i : I)
include b

def line (G : GropeFamily I V) (K : I→Set ComplexPlanePair) (i : I) := (G i).collar.collar∪K i

omit [Finite I] in lemma component_subset :line G K i⊆N:=b.union_eq.symm ▸ subset_iUnion (line G K) i
omit [Finite I] in lemma subset_ambient:line G K i⊆V:=union_subset (G i).collar.subset (b.subset _)
omit [Finite I] in lemma isOpen_diff:IsOpen (V\line G K i):=by
 rw[line, ←sdiff_sdiff]
 exact (G i).collar.isOpen_diff.sdiff (b.propagates _).compact.isClosed
omit [Finite I] in lemma inter_subset {j:I}(n:i≠j):
   line G K i∩line G K j ⊆ B := by
  rintro x ⟨(p|p),(t|t)⟩
  · exact (disjoint_left.mp (b.disjoint n) ((G i).collar_subset p) ((G j).collar_subset t)).elim
  · exact (n (b.meets_root i j ⟨p, t⟩).1).elim
  · exact (n (b.meets_root j i ⟨t, p⟩).1.symm).elim
  exact b.pairwise n ⟨p, t⟩

lemma agrees_off :
   AgreeNear (line G K i\B) (line G K i) N := by
  intro x h
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun n : i ≠ j =>
      (show ∀ᶠy in 𝓝 x, y ∈ V\line G K j from (b.isOpen_diff _).mem_nhds
        ⟨b.subset_ambient _ h.1, fun d => h.2 (b.inter_subset _ n ⟨h.1, d⟩)⟩)] with y q
  refine ⟨?_, fun m => b.component_subset i m⟩
  intro m
  rw [b.union_eq] at m
  obtain ⟨j, w⟩ := mem_iUnion.mp m
  exact (not_not.mp fun n => (q j n).2 w) ▸ w

lemma agrees_near_collar(x) (a : x ∈ (G i).collar.collar) :
    ∀ᶠy in 𝓝 x, y ∈ N ↔ y ∈ (G i).collar.collar∪K i :=
  b.agrees_off _ _ ⟨Or.inl a, disjoint_left.mp (b.avoids _) a⟩

lemma collar_agrees :
   AgreeNear (G i).collar.openCollar (G i).collar.collar N := by
 intro x h
 have e : ∀ᶠy in 𝓝 x, y ∉ K i := (b.propagates i).compact.isClosed.isOpen_compl.mem_nhds
    (fun d => h.2 (b.meets_root i i ⟨h.1, d⟩).2)
 filter_upwards[b.agrees_near_collar i x h.1, e] with y u v
 exact u.trans (or_iff_left v)

lemma interior_agrees :
   AgreeNear (K i\((G i).collar.root.image∪B)) (K i) N := by
 intro x h
 filter_upwards[b.agrees_off i x ⟨Or.inr h.1, mt Or.inr h.2⟩, (G i).collar.isOpen_diff.mem_nhds
     ⟨b.subset _ h.1,
    fun d => h.2 (Or.inl (b.meets_root i i ⟨d, h.1⟩).2)⟩] with y u v
 exact u.trans (or_iff_right v.2)

lemma regular_root (m : CollarGerm (G i).collar.root (K i) closedUnitDisk) (t : UnitCircle) :
     RegularSheetAt N ((G i).collar.root.circle t) := by
 let s := (G i).collar
 have e := b.agrees_near_collar i _ (s.contains (s.root.circle_mem t))
 have p := rootParam_rootCircle t
 refine ⟨s.root.chart, rootParam t, rfl, s.root.regular.regularAt _ p, rfl, ?_⟩
 filter_upwards[(s.root.regular.smoothAt _ p).cont.eventually e, m _ p, s.agrees _ p] with y h u v
 rw[h, mem_union, u, v]
 refine ⟨fun a => a.elim (fun t => t.2) (fun t => t.2), fun a => ?_⟩
 exact (le_total 1 ‖y.1‖).imp (fun z => ⟨z, a⟩) (fun z => ⟨mem_closedUnitDisk.mpr z, a⟩)

lemma accessibleFrom (m : CollarGerm (G i).collar.root (K i) closedUnitDisk)
   (u : PropagatesAcrossBranches N P)(a : (G i).collar.openCollar ⊆ P) :
    AccessibleFrom (G i).collar.root.image (K i\(G i).collar.root.image) P := by
 let s := (G i).collar
 have x := b.regular_root i m 1
 have e : ∀ᶠy in 𝓝 (s.root.circle 1), y ∈ N→(s.root.circle 1 ∈ P ↔ y ∈ P) :=
    (u.locally_constant _ x).mp (x.near.mono fun _ d l h => l (d h))
 obtain ⟨w, y, z⟩ := ((s.outer 1).and_eventually e).exists
 have j:=(z (regularLocus_subset <| u.subset_regular <| a y)).mpr (a y)
 exact ⟨_, s.root.circle_mem _, ((m.inside 1).and_eventually e).mono fun _ h =>
   ⟨h.1,(h.2 (b.component_subset i <| Or.inr h.1.1)).mp j⟩⟩

lemma propagation : Propagation G N := by
 refine ⟨b.collar_agrees, fun {P} u h => ?_⟩
 rw[b.union_eq, iUnion_sdiff]
 refine smoothDimLE_iUnion fun i => ?_
 have a := u.of_meets (G i).collar.preconnected (fun x m => ((G i).collar.regular x m).congr
     (b.collar_agrees i _ m)) (h i)
 rw[union_sdiff_distrib]
 refine ((G i).collar.root.dim_le.subset (fun x m => not_not.mp fun n => m.2 (a ⟨m.1, n⟩))).union ?_
 rcases (b.propagates i).propagates with t|t
 · rw[t]; exact (G i).collar.root.dim_le.subset sdiff_subset
 exact t.2 _ _ (b.interior_agrees i) u (b.accessibleFrom i t.1 u a)

end PropagationData

lemma Disjoint.propagation [Finite I] (a : G.Disjoint) : Propagation G G.support :=
  a.propagationData.propagation

lemma GenericCaps.propagation [Finite I] {d : G.TipIndex→ChartMap} (m : G.GenericCaps d) :
    Propagation G (G.cappedSupport d) :=
  m.propagationData.propagation

end GropeFamily

end

end OAI.Geometry.DifferentialTopology.Surgery
