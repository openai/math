import OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhoods
import OAI.Geometry.DifferentialTopology.Surgery.IteratedThickening

/-!
Compress a root neighborhood onto a smaller region. Spines for the individual surfaces give spines
for a grope.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

open DiskEmbedding.HandleStages (AttachingChart)
open DiskEmbedding.TowerReduction (attachingImage)
open GropeThickening (AdmitsGrope MatchesScale GropeSpineExistence extendedSupport scaleNormal)
open Grope (attach)

variable {U K S : Set ComplexPlanePair}

lemma preconnected_iUnion {α : Type} {w : Set α} {f : α→Set ComplexPlanePair} (h : w.Finite)
    (p : IsPreconnected K)(t : ∀i ∈ w, IsPreconnected (f i))(c : ∀i ∈ w, (K∩f i).Nonempty) :
     IsPreconnected (K∪⋃i ∈ w, f i) := by
 induction w, h using Set.Finite.induction_on with
 | empty =>simpa using p
 | @insert i w _ _ v=>
    rw[biUnion_insert, union_left_comm]
    obtain ⟨x, u, b⟩ := c i (mem_insert ..)
    exact (t i (mem_insert ..)).union x b (Or.inl u) (v
       (fun _ k => t _ (mem_insert_of_mem _ k)) (fun _ k => c _ (mem_insert_of_mem _ k)))

lemma preconnected_surface(t : FramedSurface) : IsPreconnected t.support :=
 t.base.isPreconnected_region.image _ t.cont

lemma preconnected_stage{m : StageKind} (r : GropeStage m) : IsPreconnected r.support := by
 by_cases e : m=.capped
 · rw[r.support_of_capped e]
   exact preconnected_iUnion r.surface.base.finite (preconnected_surface _)
     (fun _ _ => preconnected_surface _) (fun p u =>
      (r.meets_cap e u) ▸ ⟨_, FramedLoop.circle_mem _ 1⟩)
 rw [r.support_of_plain e];exact preconnected_surface _

variable {x : Grope}

lemma preconnected_support(u : x.Embedded) : IsPreconnected x.support := by
 induction x with
 | leaf=> apply FramedLoop.pre
 | attach r h ih=>
   rw [Grope.support, ← biUnion_univ]
   exact preconnected_iUnion finite_univ (preconnected_stage _)
     (fun i _ => ih _ (u.sub _))
     (fun i _ => (u.inter_eq_root i) ▸ ⟨_, FramedLoop.circle_mem _ 1⟩)

variable {p : AttachingChart}

lemma isPreconnected_collar : IsPreconnected GropeThickening.fullCollar := by
 have h :1<Module.rank ℝ ℂ:=by simp
 exact (isPreconnected_sphere h 0 1).prod isPreconnected_closedBall

lemma root_subset(m : GropeThickening.MatchesScale p x.root.chart) : x.root.image ⊆ attachingImage p := by
 rw[FramedLoop.image, ← GropeThickening.root_eq m]
 exact image_mono (fun _ u => DiskEmbedding.HandleStages.openAttachingRegion_subset (GropeThickening.rootCircle_face u))

lemma connected_extendedSupport (u : x.Embedded) (m : GropeThickening.MatchesScale p x.root.chart) :
    IsConnected (GropeThickening.extendedSupport p x) := by
 let d := FramedLoop.circle_mem x.root 1
 exact ⟨⟨_, Or.inr (x.root_subset d)⟩, (isPreconnected_collar.image _
       p.regularEmbeddingOn.continuousOn).union _
     (GraphNeighborhood.root_subset m d) (x.root_subset d) (preconnected_support u)⟩

lemma killsNearbyLoops_ball (m : GropeThickening.MatchesScale p x.root.chart)
    (l : Disjoint (attachingImage p) x.offRoot)
    (s : GropeThickening.extendedSupport p x ⊆ U)
    (q : KillsNearbyLoops U x.support)(o : IsOpen U) : KillsNearbyLoops U
      (GropeThickening.extendedSupport p x) := by
 refine KillsNearbyLoops.union (GropeThickening.isCompact_roots _) x.isCompact_support ?_ ?_ q
 · rw[x.support_eq_union, inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp l, empty_union,
      inter_eq_self_of_subset_right (GraphNeighborhood.root_subset m)]
   exact x.root.pre

 let g : ℝ×ComplexPlanePair→ComplexPlanePair := fun z => GropeThickening.scaleNormal (1-z.1) z.2
 have u : MapsTo g (timeInterval×ˢGropeThickening.fullCollar) GropeThickening.fullCollar := by
    rintro ⟨t, y⟩ ⟨h, d, e⟩
    refine ⟨d, mem_closedBall_zero_iff.mpr ?_⟩
    change ‖(1-t)•y.2‖ ≤ _
    rw[norm_smul_of_nonneg (by linarith[h.2] : 0 ≤ 1-t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith[h.1])).trans
      (mem_closedBall_zero_iff.mp e)
 refine KillsNearbyLoops.by_end (s := p ∘ GropeThickening.scaleNormal 0)
   GropeThickening.isCompact_fullCollar o p.regularEmbeddingOn.inj
    ⟨p ∘ g, p.regularEmbeddingOn.continuousOn.comp (by dsimp[g, GropeThickening.scaleNormal];fun_prop) u,
        (mapsTo_iff_image_subset.mpr (subset_union_left.trans s)).comp u,
        by simp[g,GropeThickening.scaleNormal,EqOn], by simp[g,GropeThickening.scaleNormal,EqOn], by simp⟩
    (q.mono ?_ .rfl)
 have k : p '' rootCircle ⊆ x.support := (GropeThickening.root_eq m).symm ▸ x.root_subset
 rintro _ ⟨y, u, rfl⟩;exact k (mem_image_of_mem _ (GropeThickening.scale_zero_mem u))

/-- Prescribe positions at finitely many marked points. -/
def HasSpines (Z A : Set ComplexPlanePair) : Prop :=
   ∀M ⊆ Z, M.Finite→ ∃S, CompressesTo A S ∧ Absorbable S ∧ M ⊆ S

abbrev exit(t : FramedSurface) (i : t.AxisIndex) := (t.exit i).image

def SurfaceSpineExistence : Prop :=
  ∀(t : FramedSurface)(M : Set ComplexPlanePair), M ⊆ t.root.image →M.Finite→
     ∃S : Set ComplexPlanePair, IsCompact S ∧ Absorbable S ∧ M ⊆ S ∧
        (∀i, (S∩exit t i).Finite) ∧ CompressesTo t.support (S ∪ ⋃i, exit t i)

lemma inter_exits (t : FramedSurface) {i j : t.AxisIndex} (h : i ≠ j) :
 exit t i∩exit t j ⊆ {(t.exit i).circle 1} := by
 simp only [exit, FramedLoop.image_eq_range]
 rintro _ ⟨⟨x, rfl⟩, y, e⟩
 obtain ⟨f, u⟩ := FramedSurface.exit_eq_iff e.symm
 have d : i.2 ≠ j.2 := mt (Prod.ext f) h
 have l:x=1:=by cases q:i.2<;>cases v:j.2<;>simp_all [TorusAxis.loop,TorusAxis.permute]
 rw [l];rfl

variable {t : FramedSurface}

lemma spines_attach (leaf : SurfaceSpineExistence)
   (J : t.AxisIndex→Set ComplexPlanePair)
   (h : ∀i, HasSpines (exit t i) (J i))
   (e : ∀i, t.support∩J i = exit t i)
   (x : ∀i j, i ≠ j→ J i∩J j ⊆ t.support) :
      HasSpines t.root.image (t.support∪⋃i, J i) := by
 intro M k f
 obtain ⟨S, b, d, a, v, w⟩ := leaf t M k f
 let y(i : t.AxisIndex) := insert ((t.exit i).circle 1) (S ∩ exit t i)
 choose L g l m using fun i => h i (y i) (insert_subset_iff.mpr ⟨FramedLoop.circle_mem .., inter_subset_right⟩)
      ((v i).insert _)
 have b' := CompressesTo.many g (fun i j u z t' => m i (Or.inl ((inter_exits t u)
      (show z ∈ exit t i∩exit t j from ⟨(e i).le ⟨x _ _ u t', t'.1⟩, (e j).le ⟨x _ _ u t', t'.2⟩⟩))))
 refine ⟨_, w.second b' S b subset_union_left ?_ ?_ ?_, d.union (Absorbable.many l),
      a.trans subset_union_left⟩
 · rw [inter_iUnion]; simp_rw [e];exact subset_union_right
 · exact union_subset_union Subset.rfl (iUnion_mono fun i => (e i).symm.le.trans inter_subset_right)
 rw[inter_iUnion];exact iUnion_mono fun i z u => m i (Or.inr
   ⟨u.1, (e i).le ⟨w.subset (Or.inl u.1), u.2⟩⟩)

lemma HasSpines.zero (leaf : SurfaceSpineExistence) (t : FramedSurface) (u : t.base.patches=∅) :
    HasSpines t.root.image t.support := by
 intro M q f
 obtain ⟨S, k, d, w, j, y⟩ := leaf t M q f
 have := FramedSurface.no_axes u
 simp only [iUnion_of_empty, union_empty] at y
 exact ⟨_, y, d, w⟩

variable {m : StageKind} {r : GropeStage m}

lemma HasSpines.attach (leaf : SurfaceSpineExistence)
    {C : r.FreeTip→Set ComplexPlanePair}
    (c : ∀i, HasSpines (r.boundaryAt i).image (C i) ∧ (r.boundaryAt i).image ⊆ C i)
    (j : ∀i, r.support∩C i ⊆ (r.boundaryAt i).image)
    (d : Pairwise (fun i k => C i∩C k ⊆ r.support)) :
    HasSpines r.surface.root.image (r.support∪⋃i, C i) := by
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
  have s0 : ∀i, HasSpines (r.surface.exit i).image (Y i) ∧ (r.surface.exit i).image ⊆ Y i := by
    rintro ⟨p, s⟩
    unfold Y
    split
    · rename_i h;exact c ⟨(p, s), h⟩
    rename_i h
    obtain ⟨e, rfl⟩ := fail_isFreeTip h
    rw[show (r.surface.exit (p,TorusAxis.first)).image=(r.cap p).root.image from (r.root_agrees e p).Z_eq.symm]
    exact ⟨HasSpines.zero leaf _ (r.empty_caps e _ p.prop), FramedSurface.root_subset _⟩

  have s1(i) : r.surface.support ∩ Y i = (r.surface.exit i).image := by
     refine Subset.antisymm ?_ (subset_inter ((r.surface.exit_subset i).trans sdiff_subset)
         (s0 i).2)
     obtain ⟨p, s⟩ := i; unfold Y
     split
     ·rename_i h
      exact (inter_subset_inter_left _ r.surface_subset).trans (j ⟨(p, s), h⟩)
     rename_i h
     obtain ⟨e, rfl⟩ := fail_isFreeTip h
     exact le_of_eq ((r.meets_cap e p.prop).trans (r.root_agrees e p).Z_eq)
  rw [←yeq]
  refine spines_attach leaf Y (fun _ => (s0 _).1) s1 ?_
  have yC(i : r.FreeTip)(k : r.surface.AxisIndex)(n : i.val ≠ k) : C i∩Y k ⊆ r.surface.support := by
     intro x q

     suffices v : x ∈ r.support from w _ (j i ⟨v, q.1⟩)
     unfold Y at q
     split at q
     · rename_i h
       exact @d i ⟨k, h⟩ (mt (congr_arg _) n) _ q
     rename_i h;exact l k.1 (fail_isFreeTip h).1 q.2
  rintro ⟨p, i⟩ ⟨q, k⟩ n
  by_cases u : IsFreeTip m i
  · rw[y0 ⟨(p, i), u⟩];exact yC ⟨_, u⟩ _ n
  by_cases v : IsFreeTip m k
  · rw[y0 ⟨(q, k), v⟩, inter_comm];exact yC ⟨_, v⟩ _ n.symm
  obtain ⟨e, rfl⟩ := fail_isFreeTip u
  obtain ⟨-, rfl⟩ := fail_isFreeTip v
  unfold Y;rw[dite_eq_right u, dite_eq_right v]
  exact (r.inter_caps_subset e p.prop q.prop (fun e => n (Prod.ext (Subtype.ext e) rfl)))

lemma absorbable_circle (g : FramedLoop) : Absorbable g.image := by
 have e : g.image = (g.circle ∘ circleParam) '' interval := by
    rw[g.image_eq_range]
    refine Subset.antisymm ?_ (by rw [image_comp];exact image_subset_range _ _)
    rintro x ⟨y, rfl⟩
    obtain ⟨t, v, rfl⟩ := circleParam_Ico 0 y
    exact ⟨t, ⟨v.1, by linarith[v.2]⟩, rfl⟩
 rw[e]
 apply absorbable_image isCompact_Icc
 intro x _
 have v : ImmersionAt rootParam (circleParam x) := by
    refine SmoothLeftInverseAt.immersionAt (g := fun z => direction z.1)
      ⟨?_, ?_, Eventually.of_forall (fun y => direction_at y)⟩
    · unfold rootParam;fun_prop
    · exact (SmoothAt.fst _).compWith (SmoothAt.direction_smoothAt (circleParam x).coe_ne_zero)
 exact ⟨_, (regularAt_circleParam x).toImmersionAt.compWith (v.compWith
      (g.regular.toInjectiveImmersionOn.immersionAt _ (rootParam_rootCircle _))), EventuallyEq.rfl⟩

lemma hasSpines_grope (leaf : SurfaceSpineExistence) (h : x.Embedded) :
    HasSpines x.root.image x.support := by
 induction x with
 | leaf g=>exact fun _ u _=> ⟨_,CompressesTo.refl g.isCompact_image, absorbable_circle _,u⟩
 | attach r z ih=>
   refine HasSpines.attach leaf (C := fun i => (z i).support) ?_ ?_ ?_
   · intro i; rw[←(h.root_agrees i).Z_eq]
     exact ⟨ih _ (h.sub _), (z i).root_subset⟩
   · intro i; rw [←(h.root_agrees i).Z_eq, h.inter_eq_root]
   exact fun _ _ => h.inter_subset_stage

def CompressibleRoot : Prop :=
  ∀p : AttachingChart, CompressesTo (attachingImage p) (p '' rootCircle)

theorem grope_spine_of_surface (l : SurfaceSpineExistence) (a : CompressibleRoot) :
    GropeThickening.GropeSpineExistence := by
 intro U x p o h d u q w
 obtain ⟨S, b, v, -⟩ := hasSpines_grope l h ∅ (empty_subset _) (finite_empty)
 have t : CompressesTo (GropeThickening.extendedSupport p x) S := by
    have m : p '' rootCircle = x.root.image := GropeThickening.root_eq d
    have z := (a p).second b ∅ isCompact_empty (empty_subset _)
       (by rw[m,x.support_eq_union,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp q,empty_union];
           exact inter_subset_right)
       (m ▸ x.root_subset.trans subset_union_right) (by simp)
    simpa using z
 exact thickens_trivial_region t v (killsNearbyLoops_ball d q u w o) (connected_extendedSupport h d)

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {X : Type}[TopologicalSpace X][SmoothRetract X]

variable {O W A : Set ComplexPlanePair} {f : ℝ×X→ComplexPlanePair} {M H : Set X} {d : ℝ}

/-- A family of strips extending beyond the compact subset. -/
lemma exists_compression (o : IsOpen O) (k : IsCompact M) (l : d ≤ 1)
    (s : InjectiveRegularOn f (Icc d 1×ˢM))
    (i : MapsTo f (Icc d 1×ˢM) O)
    (h : ∀z ∈ Icc d 1×ˢM, ∀ᶠ y in 𝓝 z, f y ∈ A ↔ y.1 ≤ 1 ∧ y.2 ∈ H)
    (b : A\W ⊆ f '' (Ioc d 1×ˢM)) :
     ∃q : AmbientDiffeo ComplexPlanePair, q.SupportedIn O ∧ MapsTo (⇑q) A W := by

 let T:={y|f y∈O ∧ (f y∈A↔y.1≤1∧y.2∈H)}
 have t : Icc d 1 ×ˢ M ⊆ interior T := fun z j => mem_interior_iff_mem_nhds.mpr
   (((s.regularAt _ j).smoothAt.cont.eventually (o.eventually_mem (i j))).and (h z j))

 obtain ⟨U, u, n, v⟩ := s.exists_open_extension (isCompact_Icc.prod k)
 let G := U∩interior T
 have e : Icc d 1 ×ˢ M ⊆ G := subset_inter n t
 have V := u.inter (isOpen_interior (s := T))
 obtain ⟨D, R, a, m, w, y, c⟩ := generalized_tube_lemma
   isCompact_Icc k V e

 obtain ⟨r, jr, shine, zr⟩ := exists_smoothCutoff k (fun x g => m.eventually_mem (y g))
 let D' := connectedComponentIn D d
 have n' : Icc d 1 ⊆ D' := isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, l⟩ w
 obtain ⟨p, K, j, g, d', v', ρ⟩ := lift_isotopy_prod (W := R)
    (a.connectedComponentIn (x := d)) isPreconnected_connectedComponentIn
    (n' ⟨l, le_rfl⟩) (n' ⟨le_rfl, l⟩) jr zr

 have mono (x : X) : StrictMono (fun t => (p (1, t, x)).1) := by
    have hc : Continuous (fun t => (p (1, t, x)).1) := continuous_iff_continuousAt.mpr
       (fun t => ((d'.joint 1 one_mem_timeInterval (t, x)).cont.comp
         (f:=fun t=>(1,t,x)) (by fun_prop)).fst)
    rcases hc.strictMono_of_inj (fun s t i => show s = t from congrArg Prod.fst
       ((d'.isDiffeomorphism _ one_mem_timeInterval).bij.injective
        (show p (1,s,x)=p (1,t,x) from Prod.ext i (by rw[ρ,ρ])))) with h'|h'
    · exact h'
    obtain ⟨t, w⟩ := (j.image continuous_fst).bddAbove
    have a' r (h : t < r) : p (1, r, x) = (r, x) := d'.fixes _ _ (fun n => not_le.mpr h
       (w (mem_image_of_mem _ n)))
    specialize h' (by linarith : t+1 < t+2)
    simp only[a' (t+1) (by linarith), a' (t+2) (by linarith)] at h'
    exfalso;linarith

 have g' : K ⊆ G := g.trans ((Set.prod_mono (connectedComponentIn_subset _ _) Subset.rfl).trans c)
 obtain ⟨_, _, J, J', -⟩ := d'.transfer (v.mono inter_subset_left) V j g'
 obtain ⟨q, y', qq⟩ := J _ one_mem_timeInterval
 obtain ⟨F, lF, hF, eqF⟩ := y'.exists_compact_support
 refine ⟨⟨q, fun x => (y'.regularAt x).flat⟩, ⟨F, hF.trans (image_subset_iff.mpr
       fun _ m => (show _ ∈ T from interior_subset m.2).1), lF, eqF⟩, ?_⟩
 intro x jx
 suffices ∀z ∈ G, f z = x→q x ∈ W by
    by_cases kx : x ∈ f '' G
    · obtain ⟨z, vz, u⟩ := kx;exact this z vz u
    rw [show (AmbientDiffeo.toHomeo {toHomeo := q, regularAt := fun x => (y'.regularAt x).flat}) x = x from
       y'.fixed_off x kx]
    exact by_contra fun wx => kx (image_mono ((Set.prod_mono Ioc_subset_Icc_self
        Subset.rfl).trans e) (b ⟨jx, wx⟩))

 rintro ⟨a, r'⟩ i rfl
 obtain ⟨j', u'⟩ := (show _ ∈ T from interior_subset i.2).2.mp jx

 let z := p (1, a, r')
 have jz : z ∈ G := by
    by_cases c : (a, r') ∈ K
    · exact g' (d'.maps _ one_mem_timeInterval c)
    rwa [show z = _ from d'.fixes 1 _ c]
 rw[qq, J' _ one_mem_timeInterval _ i]

 have pz:z.1≤1+r r'*(d-1):=calc
    _ ≤ (p (1, 1, r')).1 := (mono r').monotone j'
    _ = _ := by simp[v']
 have zs : z.2 = r' := ρ ..
 have fz : f z ∈ A := (show z ∈ T from interior_subset jz.2).2.mpr
      ⟨pz.trans (by nlinarith[(jr.range_subset r').1]), zs ▸ u'⟩
 by_contra wx
 obtain ⟨α, m, eα⟩ := b ⟨fz, wx⟩
 have hm : α = z := v.inj (n ⟨⟨m.1.1.le, m.1.2⟩, m.2⟩) jz.1 eα
 rw [show r r' = 1 from EventuallyEq.self_of_nhdsSet (g := fun _ => 1) shine
     (((congrArg Prod.snd hm).trans zs) ▸ m.2)] at pz
 exact not_lt.mpr (by linarith) ((show d < α.1 from m.1.1).trans_eq (congrArg Prod.fst hm))

variable {K : Set ComplexPlanePair}

lemma compresses_of_radial
 (k : IsCompact A)(j : IsCompact K)(v : K ⊆ A)
 (s : InjectiveRegularOn f (Ioc 0 1×ˢM))
 (h : ∀z ∈ Ioc 0 1×ˢM, ∀ᶠ y in 𝓝 z, f y ∈ A ↔ y.1 ≤ 1 ∧ y.2 ∈ M)
 (b : f '' (Ioc 0 1×ˢM) = A\K) :
   CompressesTo A K := by

 refine ⟨k, j, v, ?_⟩
 intro O W o w t i
 let D := Ioc (0 : ℝ) 1 ×ˢ M
 let C := A\W
 by_cases n:¬ C.Nonempty
 · exact ⟨_, AmbientDiffeo.supportedIn_refl, fun _ u => by_contra fun d => n ⟨_, u, d⟩⟩
 push Not at n
 have u : SurjOn f D C := (sdiff_subset_sdiff Subset.rfl t).trans b.ge
 have : Nonempty (ℝ×X) := let ⟨_, m⟩ := n;let ⟨x, _⟩ := u m;⟨x⟩
 let g := f.invFunOn D
 have r : ContinuousOn g C := by
    intro y e a d
    have z := u.mapsTo_invFunOn e
    rw [mem_map]
    have m: {p|f p∈A ↔ p∈D} ∈ 𝓝 (g y):= by
       have p : 0 < (g y).1 := z.1.1
       filter_upwards[h _ z, continuousAt_fst.eventually (lt_mem_nhds p)] with p b c
       exact b.trans ⟨fun j => ⟨⟨c, j.1⟩, j.2⟩, fun j => ⟨j.1.2, j.2⟩⟩

    have D' : f '' _ ∈ 𝓝 y := u.rightInvOn_invFunOn e ▸
       (s.regularAt _ z).image_mem_nhds (inter_mem m d)
    filter_upwards[self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds D']
    rintro _ h ⟨p, ⟨j, l⟩, rfl⟩
    change g (f p) ∈ a
    rw [show g (f p) = p from s.inj.leftInvOn_invFunOn (j.mp h.1)]
    exact l

 obtain ⟨x, l, min⟩ := (k.diff w).exists_isMinOn n r.fst
 have g0 := u.mapsTo_invFunOn l
 obtain ⟨δ, d, e⟩ := exists_between (show 0 < (g x).1 from g0.1.1)
 have cm : image (Prod.snd ∘ g) C ⊆ M := image_subset_iff.mpr fun _ h => (u.mapsTo_invFunOn h).2
 have w' := Set.prod_mono (Icc_subset_Ioc_left d (b := 1)) cm
 refine exists_compression o ((k.diff w).image_of_continuousOn r.snd) (e.le.trans g0.1.2)
    (s.mono w') ((mapsTo_iff_image_subset.mpr (b.le.trans i)).mono_left w')
    (fun _ y => h _ (w' y)) ?_
 intro y m
 exact ⟨_, ⟨⟨e.trans_le (min m), (u.mapsTo_invFunOn m).1.2⟩, mem_image_of_mem _ m⟩,
     u.rightInvOn_invFunOn m⟩

section
variable {D : Set X} {a : X→ComplexPlanePair}

lemma image_mem_iff (s : InjectiveRegularOn a D) (k : IsCompact D) {x : X} (m : x ∈ D) :
    ∀ᶠy in 𝓝 x, a y ∈ a '' D ↔ y ∈ D := by
 obtain ⟨U, o, n, t⟩ := s.exists_open_extension k
 exact (o.eventually_mem (n m)).mono (fun _ h => t.inj.mem_image_iff n h)

end

open GropeThickening (fullCollar)

abbrev NormalPolarCoords := ℝ × (ℂ × UnitCircle)

def polarMap (z : NormalPolarCoords) : ComplexPlanePair := (z.2.1, ofPolar (z.2.2, z.1))

def rootCylinder:Set (ℂ×UnitCircle):={p|‖p.1‖=1}

lemma injectiveRegularOn_polarMap : InjectiveRegularOn polarMap (Ioc 0 1×ˢrootCylinder) := by
 let g : ComplexPlanePair→NormalPolarCoords := fun x => (‖x.2‖, x.1, direction x.2)
 have v(x : NormalPolarCoords)(h : 0 < x.1) : g (polarMap x) = x := Prod.ext (norm_ofPolar h.le)
    (Prod.ext rfl (direction_ofPolar h))
 refine ⟨fun z h => ?_, LeftInvOn.injOn (f₁' := g) (fun _ h => v _ h.1.1)⟩
 have n : (polarMap z).2 ≠ 0 := ofPolar_ne h.1.1
 exact (SmoothLeftInverseAt.immersionAt (g := g)
    ⟨by unfold polarMap;fun_prop,by unfold g;fun_prop,
      (continuousAt_fst.eventually (lt_mem_nhds h.1.1)).mono v⟩).regular_of_dim
      (by simp[localDim_split, localDim_low, localDim_unitCircle])

lemma polar_mem_iff {x : NormalPolarCoords} (v : 0 < x.1) :
    polarMap x ∈ fullCollar ↔ x.1 ≤ 1 ∧ x.2 ∈ rootCylinder := by
 rw[mem_prod, mem_closedBall_zero_iff, polarMap]
 simp [DiskEmbedding.HandleStages.unitSphere, norm_ofPolar (q := (x.2.2, x.1)) v.le, rootCylinder,
     and_comm]

lemma compressible_root : CompressibleRoot := by
 intro p
 have c : rootCircle ⊆ fullCollar :=
   fun _ h => DiskEmbedding.HandleStages.openAttachingRegion_subset
     (GropeThickening.rootCircle_face h)

 have e : polarMap '' Ioc 0 1 ×ˢrootCylinder = fullCollar \ rootCircle := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, h, rfl⟩
      exact ⟨(polar_mem_iff h.1.1).mpr ⟨h.1.2, h.2⟩, fun m => ofPolar_ne h.1.1
          (rootCircle_iff.mp m).2⟩
    intro x h
    have t := mem_sphere_zero_iff_norm.mp h.1.1
    exact ⟨(‖x.2‖, x.1, direction x.2), ⟨⟨norm_pos_iff.mpr
       (fun d => h.2 (rootCircle_iff.mpr ⟨t, d⟩)), mem_closedBall_zero_iff.mp h.1.2⟩, t⟩, Prod.ext rfl (scale_direction _)⟩
 have b := InjectiveRegularOn.flat.mpr p.regularEmbeddingOn
 refine compresses_of_radial (GropeThickening.isCompact_roots _)
   (isCompact_rootCircle.image_of_continuousOn (p.regularEmbeddingOn.continuousOn.mono c))
   (image_mono c)
   (injectiveRegularOn_polarMap.compWith b (mapsTo_iff_image_subset.mpr (e.le.trans sdiff_subset)))
   ?_ (by rw [image_comp, e, p.regularEmbeddingOn.inj.image_sdiff_subset c];rfl)

 intro z h
 have m : polarMap z ∈ fullCollar := (polar_mem_iff h.1.1).mpr ⟨h.1.2, h.2⟩
 filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h.1.1),
   (injectiveRegularOn_polarMap.smoothAt _ h).cont.eventually (image_mem_iff b GropeThickening.isCompact_fullCollar m)] with y l t
 exact t.trans (polar_mem_iff l)

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {c : ℝ} {f g : ℝ→ℝ}

def splice(c : ℝ) (f g : ℝ→ℝ) (x : ℝ) := if x < c then f x else g x

lemma increasing_splice (a : ∀x, x ≤ c→IncreasingAt f x) (b : ∀x, c ≤ x→ IncreasingAt g x)
    (e : f=ᶠ[𝓝 c]g)(x : ℝ) :
    IncreasingAt (splice c f g) x := by
 rcases lt_trichotomy x c with h|h|h
 · exact (a x h.le).congr ((gt_mem_nhds h).mono fun _ q => ite_eq_left q)
 · exact (b x h.ge).congr ((h.symm ▸ e : f=ᶠ[𝓝 x]g).mono (fun _ q => by unfold splice;split <;>simp_all))
 exact (b x h.le).congr ((lt_mem_nhds h).mono fun _ q => ite_eq_right q.not_gt)

def middleSegment (x : ℝ) := 1/2+ 1/64*x

lemma middleSegment_increasingAt (x) : IncreasingAt middleSegment x :=
  IncreasingAt.aff (by norm_num) ..

def upperTail (x : ℝ) := 1-x⁻¹

def lowerTail (x : ℝ) := -x⁻¹

lemma boundaryInclusion_increasingAt (a : ℝ) {x : ℝ} (n : x ≠ 0) :
    IncreasingAt (fun t => a - t⁻¹) x := by
 refine ⟨by fun_prop, ?_⟩
 simp[ambientDerivProc]
 positivity

lemma top_increasingAt {x : ℝ} (n : x ≠ 0) : IncreasingAt upperTail x :=
  boundaryInclusion_increasingAt 1 n

lemma bot_increasingAt {x : ℝ} (n : x ≠ 0) : IncreasingAt lowerTail x := by
  change IncreasingAt (fun t => -t⁻¹) _;simpa using boundaryInclusion_increasingAt 0 n

structure TransitionProfile where
 f : ℝ→ℝ
 increasing : ∀x, IncreasingAt f x
 upper_eq : ∀x, 8 ≤ x→ f x = upperTail x
 middle_eq:∀x,|x|≤2→ f x=middleSegment x
 lower_eq : ∀x, x ≤ -8 → f x = lowerTail x

instance : Nonempty TransitionProfile := by
 obtain ⟨v, s, w, q⟩ :=
   increasingAt_pair (bot_increasingAt (x := -8) (by norm_num)) (middleSegment_increasingAt (-3))
    (by norm_num) (by norm_num[lowerTail, middleSegment])
 obtain ⟨u, t, m, n⟩ :=
   increasingAt_pair (middleSegment_increasingAt (3)) (top_increasingAt (x := 8) (by norm_num))
    (by norm_num) (by norm_num[middleSegment, upperTail])
 let g := splice (-8) lowerTail v
 have a :=
   increasing_splice (fun x k => bot_increasingAt (x := x) (by linarith))
     (fun _ _ => s.increasingAt _) w.symm
 let l := splice 8 u upperTail
 have b :=
   increasing_splice (fun _ _ => t.increasingAt _) (fun x k => top_increasingAt (x := x)
       (by linarith)) n
 have c : g=ᶠ[𝓝 (-3)]middleSegment := by
    filter_upwards[q, lt_mem_nhds (by norm_num : (-8 : ℝ) < -3)] with _ d y
    simp[g, splice, d, y.not_gt]
 have e := increasing_splice (fun _ _ => a _) (fun _ _ => middleSegment_increasingAt _) c

 have h : splice (-3) g middleSegment =ᶠ[𝓝 3] l := by
    filter_upwards[m, lt_mem_nhds (by norm_num : (-3 : ℝ) < 3),
        gt_mem_nhds (by norm_num : (3 : ℝ) < 8)] with _ d y z
    simp[splice, y.not_gt, l, d, z]
 refine ⟨⟨_, increasing_splice (fun _ _ => e _) (fun _ _ => b _) h, ?_, ?_, ?_⟩⟩
 · intro x d
   simp[splice, not_lt.mpr d, not_lt.mpr (by linarith : 3 ≤ x)]
 · intro x d
   simp[splice, (by linarith[(abs_le.mp d).2] : x < 3),
      not_lt.mpr (by linarith[(abs_le.mp d).1]:-3≤x)]
 intro x d
 simp[splice, (by linarith : x < 3), (by linarith : x < -3)]
 intro j;rw [le_antisymm d j, w.eq_of_nhds]

abbrev profile := (Classical.arbitrary TransitionProfile).f

lemma strictMono_profile : StrictMono profile :=
  IncreasingAt.increasing (Classical.arbitrary TransitionProfile).increasing

lemma profile_upper (x) : 8 ≤ x→ profile x = upperTail x :=
  (Classical.arbitrary TransitionProfile).upper_eq _

lemma profile_lower (x) : x ≤ -8→ profile x = lowerTail x :=
  (Classical.arbitrary TransitionProfile).lower_eq _

lemma regularAt_step(x) : DifferentialTopology.RegularAt profile x :=
  ((Classical.arbitrary TransitionProfile).increasing x).regularAt

lemma profile_mem(x) : profile x ∈ Ioo (0 : ℝ) 1 := by
 obtain ⟨t, u⟩ := exists_lt (min (-8 : ℝ) x)
 obtain ⟨r, v⟩ := exists_gt (max 8 x)
 rw[lt_min_iff] at u;rw[max_lt_iff] at v
 have y := strictMono_profile u.2; rw[profile_lower _ u.1.le] at y
 have z := strictMono_profile v.2; rw[profile_upper _ v.1.le] at z
 unfold lowerTail at y; unfold upperTail at z
 exact ⟨(by linarith [inv_neg''.mpr (by linarith[u.1] : t < 0)]), by linarith[inv_pos.mpr (by linarith[v.1] : 0 < r)]⟩

lemma surjective_profile{y : ℝ} (d : y ∈ Ioo (0 : ℝ) 1) : ∃t, profile t = y := by
 obtain ⟨x, h⟩ := exists_gt (max 8 (max y⁻¹ (1-y)⁻¹))
 simp only [max_lt_iff] at h
 have z:0<x:=by linarith[h.1]
 refine intermediate_value_univ (-x) x (continuous_iff_continuousAt.mpr fun _ =>
     (regularAt_step _).smoothAt.cont) ?_

 rw [profile_lower _ (by linarith[h.1]), profile_upper _ h.1.le, upperTail, lowerTail, inv_neg,
     neg_neg]
 exact ⟨((inv_lt_comm₀ z d.1).mpr
       h.2.1).le, by linarith[(inv_lt_comm₀ z (sub_pos.mpr d.2)).mpr h.2.2]⟩

def torusChart := fun z : ℂ => (circleParam (profile z.re), circleParam (profile z.im))

lemma regularAt_torusChart (z) : DifferentialTopology.RegularAt GraphNeighborhood.torusChart z :=
  (RegularAt.lin Complex.equivRealProdCLM z).compWith (DifferentialTopology.RegularAt.prodMap
    ((regularAt_step _).compWith (regularAt_circleParam _)) ((regularAt_step _).compWith (regularAt_circleParam _)))

lemma torusChart_inj : Injective torusChart := by
  have e : InjOn circleParam (Ioo (0 : ℝ) 1) :=
     (circleParam_inj_Ico 0).mono (by simpa using Ioo_subset_Ico_self)
  exact fun _ _ h => Complex.ext
    (strictMono_profile.injective (e (profile_mem _) (profile_mem _) (congrArg Prod.fst h)))
    (strictMono_profile.injective (e (profile_mem _) (profile_mem _) (congrArg Prod.snd h)))

lemma clear_torusChart(x) : GraphNeighborhood.torusChart x ∉ axes :=
  not_or.mpr ⟨circleParam_inner_ne (profile_mem _), circleParam_inner_ne (profile_mem _)⟩

lemma every_torusChart{t : TwoTorus} (n : t ∉ axes) : ∃z, GraphNeighborhood.torusChart z = t := by
  obtain ⟨p, q⟩ := not_or.mp n
  obtain ⟨x, e⟩ := surjective_profile (by simpa using angle_gt (a := 0) (by simpa using p))
  obtain ⟨y, f⟩ := surjective_profile (by simpa using angle_gt (a := 0) (by simpa using q))
  exact ⟨⟨x, y⟩, Prod.ext (by simp [GraphNeighborhood.torusChart, e])
      (by simp [GraphNeighborhood.torusChart, f])⟩

lemma exact_torusPatch {x} (m : ‖x‖ ≤ 2) : GraphNeighborhood.torusChart x = torusPatch x := by
  simp [GraphNeighborhood.torusChart, show profile x.re = middleSegment x.re from
      (Classical.arbitrary TransitionProfile).middle_eq _ ((Complex.abs_re_le_norm x).trans m),
      show profile x.im = middleSegment x.im from
      (Classical.arbitrary TransitionProfile).middle_eq _ ((Complex.abs_im_le_norm x).trans m),
      middleSegment, torusPatch, torusParam, DiskPatch.chart, centerPatch, squareCenter]

lemma tail_circleParam {x : ℝ} (n : x ≠ 0) : ∀ᶠt in 𝓝 (0 : ℝ),
    t ≠ 0 → circleParam (profile (t⁻¹*x)) = circleParam (t*(-x⁻¹)) := by
 filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
      (show |(0:ℝ)| < |x|/8 by simp;positivity))] with t q p
 have r:8≤|t⁻¹*x|:=by
    rw[abs_mul, abs_inv, mul_comm, ←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
 rcases le_abs.mp r with u|u
 · rw[profile_upper _ u, upperTail, sub_eq_add_neg, circleParam_add, circleParam_one, one_mul]
   simp [mul_comm]
 rw[profile_lower _ (by linarith), lowerTail]
 simp[mul_comm]

lemma smooth_extension_at_zero (x : ℝ) : ∃f : ℝ→UnitCircle, SmoothAt f 0 ∧
    (x ≠ 0→ ImmersionAt f 0 ∧ f 0 = 1) ∧
      ∀ᶠt in 𝓝 0, t ≠ 0 → circleParam (profile (t⁻¹*x)) = f t := by
 by_cases n : x = 0
 · exact ⟨fun _ => circleParam (profile 0), SmoothAt.away .., fun m => (m n).elim,
        Eventually.of_forall fun _ _=> by rw[n,mul_zero]⟩
 have a : ImmersionAt (fun t => t*(-x⁻¹)) (0 : ℝ) :=
     SmoothLeftInverseAt.immersionAt (g:=fun y=>y*(-x)) ⟨by fun_prop,by fun_prop,Eventually.of_forall
      (by intro t; simp[n])⟩
 have u := a.compWith (regularAt_circleParam _).toImmersionAt
 exact ⟨_, u.smoothAt, fun _ => ⟨u, by simp⟩, tail_circleParam n⟩

lemma extends_torusChart {x : ℂ} (n : x ≠ 0) : ∃f : ℝ→TwoTorus, ImmersionAt f 0 ∧ f 0 ∈ axes ∧
    ∀ᶠt in 𝓝 0, t ≠ 0→ GraphNeighborhood.torusChart (t⁻¹•x) = f t := by
 obtain ⟨g, u, gu, e⟩ := smooth_extension_at_zero x.re
 obtain ⟨h, v, hv, r⟩ := smooth_extension_at_zero x.im
 have y : x.re ≠ 0 ∨ x.im ≠ 0 := or_iff_not_imp_left.mpr (fun y z =>
     n (Complex.ext (not_not.mp y) z))
 refine ⟨fun z => (g z, h z), ?_, y.imp (fun n => (gu n).2) (fun n => (hv n).2), ?_⟩
 · rcases y with m|m
   · obtain ⟨l, z⟩ := (gu m).1.smoothLeftInverseAt
     exact SmoothLeftInverseAt.immersionAt (g := l ∘ Prod.fst) ⟨u.mk v,
         (SmoothAt.fst _).compWith z.smooth_inverse, z.left⟩
   obtain ⟨l, z⟩ := (hv m).1.smoothLeftInverseAt
   exact SmoothLeftInverseAt.immersionAt (g := l ∘ Prod.snd) ⟨u.mk v,
       (SmoothAt.snd _).compWith z.smooth_inverse, z.left⟩
 filter_upwards[e, r] with t r y m
 simp [GraphNeighborhood.torusChart, r m, y m]

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood
