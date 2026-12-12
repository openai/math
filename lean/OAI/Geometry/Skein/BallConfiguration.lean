import OAI.Geometry.Skein.BallSplitting
import OAI.Geometry.Skein.DiskInsertion

/-!
Isotopies along polygonal paths shrink a finite configuration of disjoint balls inside a connected
open set. A regular radial slice produces a collared ball enclosing the chosen inputs.
-/

/-! Part of the arity argument for signed lasagna operations. -/

namespace OAI.Geometry.Skein.BallContraction.Configuration

open scoped ContDiff _root_.Topology _root_.Manifold Function ENNReal
open Function Set Filter Manifold.PartialDiffeomorph
open Skein

noncomputable section

variable {U V R : Set AmbientSpace}

inductive FiniteSegments : Set AmbientSpace → Prop where
  | segment (x y : AmbientSpace) : FiniteSegments (_root_.segment ℝ x y)
  | empty : FiniteSegments ∅
  | union {P Q : Set AmbientSpace} : FiniteSegments P → FiniteSegments Q → FiniteSegments (P ∪ Q)

namespace FiniteSegments

def cone (P : Set AmbientSpace) (x : AmbientSpace) : Set AmbientSpace := {w | ∃ (t : ℝ) (y : AmbientSpace), y∈P ∧ w=x+t • (y-x)}

private lemma dimH_cone_segment (z a b : AmbientSpace) : dimH (cone (_root_.segment ℝ a b) z) ≤ 2 := by
 let f := fun p : ℝ × ℝ => z + p.1 • (a + p.2 • (b-a)-z)
 have i : cone (_root_.segment ℝ a b) z ⊆ range f := by
   rintro _ ⟨t, y, k, rfl⟩; rw [segment_eq_image'] at k; obtain ⟨j, b, rfl⟩ := k; exact ⟨(t, j), rfl⟩
 refine (dimH_mono i).trans ?_
 have g : ContDiff ℝ 1 f :=
   contDiff_const.add (contDiff_fst.smul
       ((contDiff_const.add (contDiff_snd.smul contDiff_const)).sub contDiff_const))
 simpa [Module.finrank_prod] using g.differentiable_one.dimH_range_le

variable (r : FiniteSegments R) (x z : AmbientSpace)
include r
lemma isCompact : IsCompact R := by
 induction r with
 | segment a b => rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
 | empty => exact isCompact_empty
 | union _ _ p q => exact p.union q

lemma dimH_cone : dimH (cone R x) ≤ 2 := by
 induction r with
 | segment a b=> exact dimH_cone_segment x a b
 | empty=> simp [cone]
 | @union P Q _ _ p q=> rw [show cone (P∪Q) x=cone P x ∪ cone Q x from (by ext; simp [cone, or_and_right,exists_or]), dimH_union]; exact sup_le p q

lemma dense_compl_cones : Dense ((cone R x ∪ cone R z)ᶜ) := by
 refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt ?_ (show (2 : ENNReal) <
       Module.finrank ℝ AmbientSpace from (by norm_num [AmbientSpace, Euclidean])))
 rw [dimH_union]; exact sup_le (r.dimH_cone x) (r.dimH_cone z)

lemma dense_compl : Dense Rᶜ := by
 refine (r.dense_compl_cones 0 0).mono (compl_subset_compl.mpr fun x i => Or.inl ?_); exact ⟨1, x, i, by simp⟩

omit r in
lemma segment_subset_compl (h : x ∉ R) (k : z ∉ cone R x) : (_root_.segment ℝ x z) ⊆ Rᶜ := by
 rw [segment_eq_image']; rintro _ ⟨t, i, rfl⟩
 intro q; by_cases b : t = 0
 · exact h (by simpa [b] using q)
 apply k; refine ⟨t⁻¹, _, q, ?_⟩; rw [add_sub_cancel_left]; simp [smul_smul, b, add_comm x]

lemma isPreconnected_convex_sdiff {S : Set AmbientSpace} (o : IsOpen S) (j : Convex ℝ S) :
    IsPreconnected (S \ R) := by
 refine isPreconnected_of_forall_pair fun x i y p => ?_
 obtain ⟨z, l, k⟩ := (dense_compl_cones r x y).exists_mem_open o (show S.Nonempty from ⟨x, i.1⟩)
 refine ⟨_root_.segment ℝ x z ∪ _root_.segment ℝ y z, union_subset
   (subset_inter (j.segment_subset i.1 k) (segment_subset_compl _ _ i.2 (mt Or.inl l)))
   (subset_inter (j.segment_subset p.1 k) (segment_subset_compl _ _ p.2 (mt Or.inr l))), Or.inl (left_mem_segment ..), Or.inr (left_mem_segment ..), IsPreconnected.union z (right_mem_segment ..) (right_mem_segment ..) (convex_segment ..).isPreconnected (convex_segment ..).isPreconnected⟩

lemma isPreconnected_sdiff (u : IsOpen U) (v : IsPreconnected U) : IsPreconnected (U \ R) := by
 refine preconnected_deletion_dense v sdiff_subset (fun x i => ?acc) ?_
 case acc =>
   rw [mem_closure_iff_nhds]; intro S p
   obtain ⟨x, ⟨m, t⟩, b⟩ := mem_closure_iff_nhds.mp (r.dense_compl _) (S∩U) (inter_mem p (u.mem_nhds i)); exact ⟨_, m, t, b⟩
 intro x p; obtain ⟨ε, w, h⟩ := Metric.mem_nhds_iff.mp (u.mem_nhds p.1); use Metric.ball x ε, Metric.ball_mem_nhds _ w
 rw [show Metric.ball x ε ∩ (U\R) = Metric.ball x ε \ R from (by rw [← inter_sdiff_assoc, inter_eq_left.mpr h])]; exact isPreconnected_convex_sdiff r Metric.isOpen_ball (convex_ball _ _)

end FiniteSegments

inductive PolygonalPath (U : Set AmbientSpace) :
    AmbientSpace → AmbientSpace → Set AmbientSpace → Prop
| segment (x y) (h: _root_.segment ℝ x y ⊆ U) : PolygonalPath U x y (_root_.segment ℝ x y)
| append {x y z A B} : PolygonalPath U x y A → PolygonalPath U y z B → PolygonalPath U x z (A ∪ B)
namespace PolygonalPath
variable {x y z : AmbientSpace} (r : PolygonalPath U x y V)
include r
lemma finiteSegments : FiniteSegments V := by
 induction r with
 | segment x y _ => exact .segment ..
 | append _ _ p q=> exact p.union q

lemma endpoints : x ∈ V ∧ y ∈ V := by
 induction r with
 | segment x y i => exact ⟨left_mem_segment ..,right_mem_segment ..⟩
 | append _ _ p q=> exact ⟨Or.inl p.1,Or.inr q.2⟩

lemma subset : V ⊆ U := by
 induction r with
 | segment x y i => exact i
 | append _ _ p q => exact union_subset p q

lemma isPreconnected : IsPreconnected V := by
 induction r with
 | segment x y i => exact (convex_segment ..).isPreconnected
 | append a b p q => exact IsPreconnected.union _ a.endpoints.2 b.endpoints.1 p q
omit r
lemma exists_path (u : IsOpen U) (w : IsPreconnected U) (i : x ∈ U) (e : y ∈ U) :
    ∃ V, PolygonalPath U x y V := by
 classical
 let P := {y | ∃ V, PolygonalPath U x y V}
 have H (p : AmbientSpace) (v : p ∈ U) : ∀ᶠ z in 𝓝 p, z ∈ P ↔ p ∈ P := by
    obtain ⟨ε, t, h⟩ := Metric.mem_nhds_iff.mp (u.mem_nhds v); have j := Metric.mem_ball_self (x := p) t
    filter_upwards [Metric.ball_mem_nhds p t] with z v
    exact ⟨fun ⟨V, a⟩ => ⟨_, a.append (.segment _ _ (((convex_ball p ε).segment_subset v j).trans
            h))⟩, fun ⟨V, a⟩ => ⟨_, a.append (.segment _ _
            (((convex_ball p ε).segment_subset j v).trans h))⟩⟩
 have q : x ∈ P := ⟨_, .segment x x (by simp [segment_same, i])⟩
 have A : U ⊆ interior P ∪ interior (Pᶜ) := fun z k => by
   by_cases p : z ∈ P; exacts [Or.inl (mem_interior_iff_mem_nhds.mpr ((H z k).mono (fun _ k => k.mpr p))), Or.inr (mem_interior_iff_mem_nhds.mpr ((H z k).mono (fun _ k => mt k.mp p)))]
 by_contra b
 obtain ⟨y, v, j, l⟩ :=
   w _ _ isOpen_interior isOpen_interior A ⟨x, i, (A i).resolve_right
       (fun p => interior_subset p q)⟩ ⟨y, e, (A e).resolve_left
       (fun p => b (show y ∈ P from interior_subset p))⟩
 exact interior_subset l (interior_subset j)

end PolygonalPath

end

end OAI.Geometry.Skein.BallContraction.Configuration

namespace OAI.Geometry.Skein.BallContraction.Configuration

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein CompactIsotopy
open DiskReading
noncomputable section

open _root_.OAI.Geometry.Skein.SeparatingCut (TimeProductModel)
variable {U V : Set AmbientSpace}
open _root_.OAI.Geometry.Skein.IsotopySupport (SelfDiffeomorph)

lemma move_along {x y : AmbientSpace} (r : PolygonalPath U x y V) (u : IsOpen U) :
    ∃ β : SelfDiffeomorph AmbientSpace, CompactlyIsotopic β U ∧ β x = y := by
 induction r with
 | segment x y k =>
   let a (p : ℝ) : AmbientSpace := Real.smoothTransition p • (y-x)
   let c (p : ℝ) := (ProductCharts.translate AmbientSpace (a p)).toPartialDiffeomorph
   have r : ChartFamily c univ := ⟨isOpen_univ, fun s => subset_univ _, fun t z _ => ?_⟩
   · have w (p : ℝ) : c p x ∈ U :=
       k ((segment_eq_image' ℝ x y).symm ▸ (mem_image_of_mem (fun t : ℝ => x+t • (y-x))
             (SeparatingCut.transition_mem p)))
     obtain ⟨β, d, v⟩ := r.isotopicNear (W := U) (isCompact_singleton (x := x)) (subset_univ _) (fun s => (by rw [image_singleton]; exact singleton_subset_iff.mpr (w s))) u 0 1
     have j := (v x rfl).self_of_nhds; change β (x+ a 0) = x+ a 1 at j; exact ⟨β, d, by simpa [a, add_comm x] using j⟩
   exact ((contMDiff_snd (I := 𝓘(ℝ, ℝ))).add ((Real.smoothTransition.contDiff.smul
           (contDiff_const (c := y-x))).contMDiff.comp contMDiff_fst)).contMDiffAt
 | append a b p q => obtain ⟨f,h,e⟩:=p; obtain ⟨g,w,r⟩:=q; exact ⟨f.trans g,h.comp w,(congrArg g e).trans r⟩

lemma segments_finset (R : Finset AmbientSpace) : FiniteSegments R := by
 classical
 induction R using Finset.induction_on with
 | empty=> simp only [Finset.coe_empty]; exact FiniteSegments.empty
 | insert a s h t=> rw [Finset.coe_insert,insert_eq]; exact ((segment_same ℝ a) ▸ FiniteSegments.segment a a).union t

lemma move_finset (u : IsOpen U) (c : IsPreconnected U) (j : IsOpen V) (e : V.Nonempty) (k : V ⊆ U)
    (R : Finset AmbientSpace) (r : (↑R : Set AmbientSpace) ⊆ U) : ∃ β :
      SelfDiffeomorph AmbientSpace, CompactlyIsotopic β U ∧ MapsTo β (R : Set AmbientSpace) V := by
 classical
 induction R using Finset.induction_on with
 | empty=> exact ⟨_,CompactlyIsotopic.id U,by simp only [Finset.coe_empty]; exact mapsTo_empty _ _⟩
 | @insert x s h a =>
   obtain ⟨f, t, p⟩ := a (fun z i => r (Finset.mem_insert_of_mem i)); let x' := f x
   let S := s.image f; have l := segments_finset S
   obtain ⟨g, y, v⟩ := l.dense_compl.exists_mem_open j e
   have r' : f x ∈ U \ (S : Set AmbientSpace) :=
     ⟨(t.within Subset.rfl).mpr (r (Finset.mem_insert_self ..)), (by
     intro w; obtain ⟨x', p, g⟩ := Finset.mem_image.mp w; exact h (f.injective g ▸ p))⟩
   obtain ⟨V, a⟩ :=
     PolygonalPath.exists_path (u.sdiff l.isCompact.isClosed) (l.isPreconnected_sdiff u c) r'
       ⟨k v, y⟩
   obtain ⟨d, b, i⟩ := move_along a (u.sdiff l.isCompact.isClosed); refine ⟨f.trans d, t.comp (b.mono sdiff_subset), ?_⟩
   intro z w; change d (f z) ∈ _
   rcases Finset.mem_insert.mp w with rfl|a; rw [i]; exact v
   rw [b.fixed (fun j => j.2 (Finset.mem_image_of_mem f a))]; exact p a

abbrev Ball := EmbeddedBall ℬ

def bodies (l : List Ball) : Set AmbientSpace := ⋃ i ∈ l, i.body

@[simp] lemma bodies_append (l r : List Ball) :
    Configuration.bodies (l++r) = Configuration.bodies l ∪ Configuration.bodies r := by
  ext; simp [Configuration.bodies, or_and_right, exists_or]

@[simp] lemma bodies_nil : Configuration.bodies []=∅:=by simp [Configuration.bodies]

@[simp] lemma bodies_cons (s : Ball) (l) :
    Configuration.bodies (s::l) = s.body∪ Configuration.bodies l := by
  rw [show s::l=[s]++l from rfl, Configuration.bodies_append]; congr 1; simp [Configuration.bodies]

lemma isCompact_bodies (l : List Ball) : IsCompact (Configuration.bodies l) :=
  l.finite_toSet.isCompact_biUnion (fun i _ => i.body_compact)

abbrev PairwiseDisjoint (l : List Ball) := List.Pairwise (Disjoint on EmbeddedBall.body) l

lemma body_subset (a : Ball) (l) (i : a ∈ l) : a.body ⊆ Configuration.bodies l :=
  fun _ h => mem_iUnion₂.mpr ⟨a, i, h⟩

lemma disjoint_head {a l} (i : PairwiseDisjoint (a::l)) :
    Disjoint a.body (Configuration.bodies l) := by
 rw [Configuration.bodies, disjoint_iUnion_right]; exact fun i' => disjoint_iUnion_right.mpr (fun m => (List.pairwise_cons.mp i).1 i' m)

lemma shrink (u : IsOpen U) (l : List Ball) (a : PairwiseDisjoint l)
    (i : Configuration.bodies l ⊆ U) (j : ∀ p ∈ l, V ∈ 𝓝 (p.center ℬ)) :
    ∃ β : SelfDiffeomorph AmbientSpace, CompactlyIsotopic β U ∧ β '' Configuration.bodies l ⊆
      V := by
 induction l generalizing U with
 | nil=> exact ⟨_,CompactlyIsotopic.id U,by simp⟩
 | cons s l ih=>
   rw [Configuration.bodies_cons] at i ⊢; obtain ⟨e, f⟩ := union_subset_iff.mp i; have m := disjoint_head a
   obtain ⟨c, w, v⟩ := ih (U := U \ s.body) (u.sdiff s.body_closed) (List.pairwise_cons.mp a).2
     (subset_inter f (Set.disjoint_right.mp m)) (fun p t => j p (List.mem_cons_of_mem s t))
   obtain ⟨d, b, k⟩ := IsotopySupport.shrink_ball s (u.sdiff (isCompact_bodies l).isClosed)
     (subset_inter e (Set.disjoint_left.mp m)) (j _ List.mem_cons_self)
   refine ⟨d.trans c, (b.mono sdiff_subset).comp (w.mono sdiff_subset), image_subset_iff.mpr ?_⟩
   intro x i; change c (d x)∈ V; rcases i with p|p
   · have e := k (mem_image_of_mem d p); rw [w.fixed (fun g => g.2 e.2)]; exact e.1
   rw [b.fixed (fun g => g.2 p)]; exact v (mem_image_of_mem _ p)

lemma isPreconnected_punctured (u : IsOpen U) (c : IsPreconnected U) (l : List Ball)
    (a : PairwiseDisjoint l) (w : Configuration.bodies l ⊆ U) :
    IsPreconnected (U \ Configuration.bodies l) := by
 induction l with
 | nil=> simpa using c
 | cons s l ih=>
   rw [Configuration.bodies_cons] at w ⊢; obtain ⟨e, f⟩ := union_subset_iff.mp w
   have d :=
     (s.isPreconnected_diff_ball (W := U\Configuration.bodies l)
         (subset_inter e (Set.disjoint_left.mp (disjoint_head a)))
         (u.sdiff (isCompact_bodies l).isClosed) (ih (List.pairwise_cons.mp a).2 f))
   rw [union_comm, ←Set.sdiff_sdiff]; exact d

/-- Start with a *diffeomorphism* as port chart at radius 1. -/
lemma exists_small_ball (u : IsOpen V) (v : V.Nonempty) :
    ∃ β : SelfDiffeomorph AmbientSpace, ℬ.PreservesOrientation ℬ β.toPartialDiffeomorph ∧
      β '' closedDisk 4 ⊆ V := by
 obtain ⟨x, v⟩ := v; let c := ProductCharts.translate AmbientSpace x
 have t : ℬ.PreservesOrientation ℬ c.toPartialDiffeomorph :=
   ℬ.chart_preservesOrientation _ (fun t i => by
   change 0 < (c.toPartialDiffeomorph.tangent _).det; rw [tangent, mfderiv_eq_fderiv, show (c.toPartialDiffeomorph : AmbientSpace→AmbientSpace) = (fun y => id y+x) from rfl, fderiv_add_const, fderiv_id, show (ContinuousLinearMap.id ℝ AmbientSpace).det = 1 from LinearMap.det_id]; norm_num)
 obtain ⟨ε, e, d⟩ :=
   Metric.mem_nhds_iff.mp (c.continuous.continuousAt (x := 0)
       (u.mem_nhds (show c 0 ∈ V from (show c 0 = x from zero_add _).symm ▸ v)))
 obtain ⟨l, a, b⟩ := exists_between e
 let R := Real.log l; let β := (radialDilation R).toDiffeomorph
 refine ⟨β.trans c, ?_, ?_⟩
 · exact preservesOrientation_trans β c (by exact dilation_positive R) t
 rintro y ⟨s, b', rfl⟩; refine (d ?_ : β s ∈ c ⁻¹' V)
 have h : β s ∈ (roundPort R).body := mem_image_of_mem (roundPort R).chart b'; rw [body_roundPort, show Real.exp R = l from Real.exp_log a] at h
 exact Metric.closedBall_subset_ball b h

lemma exists_enclosing_ball (u : IsOpen U) (c : IsConnected U) (l : List Ball)
    (a : PairwiseDisjoint l) (w : Configuration.bodies l ⊆ U) :
    ∃ β : SelfDiffeomorph AmbientSpace, ℬ.PreservesOrientation ℬ β.toPartialDiffeomorph ∧
      β '' closedDisk 4 ⊆ U ∧ Configuration.bodies l ⊆ β '' disk 4 := by
 classical
 obtain ⟨β, d, v⟩ := exists_small_ball u c.1; let V := β '' disk 4
 have j : IsOpen V := β.toHomeomorph.isOpenMap _ Metric.isOpen_ball
 have h : V ⊆ U :=
   (image_mono (show disk 4 ⊆ closedDisk 4 from Metric.ball_subset_closedBall)).trans v
 let S := l.toFinset.image (EmbeddedBall.center ℬ)
 obtain ⟨g, i, k⟩ :=
   move_finset u c.2 j ⟨β 0, mem_image_of_mem _ (by simp [disk])⟩ h S (fun x z => by
   obtain ⟨x,y,rfl⟩:= Finset.mem_image.mp z; exact w (body_subset x _ (by simpa using y) (x.center_body ℬ)))
 obtain ⟨f, m, e⟩ :=
   shrink (V := g ⁻¹' V) u l a w (fun p v => (j.preimage g.continuous).mem_nhds
       (show g (p.center ℬ) ∈ _ from k (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr v))))
 let γ := (f.trans g).symm; have b := (m.comp i).inv
 refine ⟨β.trans γ, preservesOrientation_trans β γ d (b.preserves_orientation ℬ), ?_ ,
     fun x h => ⟨β.symm (γ.symm x), ?_, ?_⟩⟩
 · rintro x ⟨x, i, rfl⟩; exact (b.within Subset.rfl).mpr (v (mem_image_of_mem _ i))
 · have d : γ.symm x ∈ V := e (mem_image_of_mem _ h); obtain ⟨y, b, t⟩ := d; rwa [← t, β.symm_apply_apply]
 exact (congrArg γ (β.apply_symm_apply _)).trans (γ.apply_symm_apply x)

end

end OAI.Geometry.Skein.BallContraction.Configuration

namespace OAI.Geometry.Skein.BallContraction.Configuration.RadialSlicing

open scoped ContDiff _root_.Topology _root_.Manifold Function ENNReal
open Function Set Filter Manifold.PartialDiffeomorph
open Skein CompactIsotopy
open DiskReading BallSplitting
noncomputable section

open SeparatingCut RadialCoordinates
open SeparatingCut.Straightening
open _root_.OAI.Geometry.Skein.IsotopySupport (SelfDiffeomorph)

abbrev sheet := FramedSubmanifold AmbientSpace AmbientSpace 2

variable (H : BallOperations) {K : FramedLink} (F : DiskReading.Filling H K)
variable (T : Manifold.SmoothPartialEquiv CylinderModel AmbientSpace SphereCylinder AmbientSpace)
  (j : T.source = univ)
variable (x y t : ℝ)

variable {T} {x y t}

private lemma exists_regularLevel (p : FramedSubmanifold CylinderModel SphereCylinder 2)
    (u : IsCompact (Icc x y ×ˢ univ ∩ p.support)) (h : x < y) :
    ∃ c ∈ Ioo x y, RegularSlice p c := by
 let d := (Icc x y ×ˢ univ) ∩ p.support
 have g :=
   Straightening.critical_values_bound Prod.fst (E := CylinderModel) Straightening.TimeSpace.sm_fst
     (K := d) u (p := p) inter_subset_right
 have a : (2: ENNReal)/3< Module.finrank ℝ ℝ := by rw [Module.finrank_self,ENNReal.div_lt_iff] <;> norm_num
 obtain ⟨t, s, h⟩ :=
   (dense_compl_of_dimH_lt_finrank (g.trans_lt a)).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
 refine ⟨t, h, ⟨fun w p => ?_, fun w p => ?_⟩⟩
 · by_contra i; exact s ⟨(t, w), ⟨⟨⟨Ioo_subset_Icc_self h, trivial⟩, p⟩, p, i⟩, rfl⟩
 filter_upwards [u.isClosed.isOpen_compl.mem_nhds (show (t, w) ∈ dᶜ from fun s => p s.2),
   (continuousAt_fst (p := (t, w))).eventually (isOpen_Ioo.mem_nhds h)] with z w v
 exact fun s => w ⟨⟨Ioo_subset_Icc_self v, trivial⟩, s⟩

open SeparatingCut.FrameField
include j
private lemma product_frame (p : sheet) (k : RegularSlice (p.pushforward T.symm) t)
    (l : t ∈ Ioo x y) :
    ∃ α : SelfDiffeomorph AmbientSpace, CompactlyIsotopic α (T '' (Icc x y ×ˢ univ)) ∧
      ∀ z : ThreeSphere, FrameField.pull CylinderModel T
        (p.pushforward α.symm.toPartialDiffeomorph).frame =ᶠ[𝓝 (t, z)] Straightening.TimeSpace.prod
        k.strand.frame := by
 obtain ⟨f, L, g, l', c, e⟩ := k.exists_straightening k.closed.isCompact isOpen_univ (subset_univ _); let u := fun z => (g z).toSmoothIdentityGerm
 obtain ⟨v, c', w, i⟩ := Straightening.SmoothIdentityGerm.inverse u c e; obtain ⟨σ, h⟩ := schedule (Icc_mem_nhds l.1 l.2) i
 let Q := shift_inverse (σ := σ) h

 have j' : Icc x y ×ˢ L ⊆ T.source := j.symm ▸ subset_univ _
 obtain ⟨α, γ, c0, a⟩ :=
   CompactIsotopy.exists_chart_isotopy T j' Q (fun t x k => outerSupport (σ := σ) e u x k t)
     (isCompact_Icc.prod c) (shift_zero u)
 have y' := fun (z : ThreeSphere) => (g z).pull
 have atVertex (z : ThreeSphere) : (α ∘ T) =ᶠ[𝓝 (t, z)] (T ∘ Straightening.TimeSpace.tag f) := by
    filter_upwards [(continuousAt_fst (p := (t, z))).eventually σ.finish] with x d
    change α (T x) = _; rw [← γ.ends, c0, CompactIsotopy.ChartTransport.carries T (x := x) (by rw [j]; exact trivial)]
    exact congrArg T (Prod.ext rfl (congrArg (fun p : ℝ => f (p, x.2)) d))
 refine ⟨α, ⟨_, γ, (isCompact_Icc.prod c).image_of_continuousOn (T.continuousOn.mono j'),
       image_mono (prod_mono Subset.rfl l'), a⟩, fun z => ?_⟩
 have S :
     (p.pushforward α.symm.toPartialDiffeomorph).frame = FrameField.pull AmbientSpace α p.frame :=
   funext fun z => p.pushforward_frame _ (by trivial)
 have G := (show (t, z) ∈ T.source by rw [j]; exact trivial); rw [S]
 calc
   _ =ᶠ[𝓝 (t, z)] FrameField.pull CylinderModel (α∘T) p.frame := pull_comp _ (.of α.contMDiff) (chartSM _ G)
   _ =ᶠ[𝓝 (t, z)] FrameField.pull CylinderModel (T∘Straightening.TimeSpace.tag f) p.frame := pull_congr _ _ (atVertex z)
   _ =ᶠ[𝓝 (t, z)] FrameField.pull CylinderModel (Straightening.TimeSpace.tag f) (FrameField.pull CylinderModel T p.frame) :=
     (through _ (chartSM _ G) (Straightening.TimeSpace.smooth_tag (g z).smoothNear) (g z).tag_id).symm
   _ =ᶠ[𝓝 (t, z)] FrameField.pull CylinderModel (Straightening.TimeSpace.tag f) (p.pushforward T.symm).frame := FrameField.pull_eventuallyEq _ (g z).tendsto
     (Eventually.of_forall fun s => (p.pushforward_frame T.symm (show s ∈ T.source from (by rw [j]; exact trivial))).symm)
   _ =ᶠ[𝓝 (t, z)] _ := y' z

omit j
variable (β : SelfDiffeomorph AmbientSpace) (p : ℬ.PreservesOrientation ℬ β.toPartialDiffeomorph)

def radialChart := radial.trans β.toPartialDiffeomorph
local notation "ℱ" => radialChart β
private lemma source_eq : (radialChart β).source = univ :=
  Set.eq_univ_of_forall fun _ => ⟨trivial, trivial⟩

open DiskLabels DiskLabels.Puncture
variable {V U : Set AmbientSpace} (h : V ⊆ disk 4) (w : β '' closedDisk 4 ⊆ V)
  (u : (radialChart β) '' (Icc x y×ˢ univ) ⊆ V\holeBodies F.holes)
include u h
private lemma isCompact_restriction :
    IsCompact ((Icc x y ×ˢ univ) ∩ (F.sheet.pushforward (ℱ).symm).support) := by
 have a : Continuous ℱ := continuousOn_univ.mp ((source_eq β) ▸ (ℱ).continuousOn)
 suffices H :
     ∀ z : SphereCylinder, z.1 ∈ Icc x y → (z ∈ (F.sheet.pushforward (ℱ).symm).support ↔ ℱ z ∈
         F.body) by
   rw [show (Icc x y ×ˢ univ) ∩ (F.sheet.pushforward (ℱ).symm).support =
       ((Icc x y ×ˢ univ) ∩ (ℱ ⁻¹' F.body)) from (Set.ext (fun z => and_congr_right
           (fun k => H z k.1)))]
   exact (isCompact_Icc.prod isCompact_univ).inter_right (F.body_compact.isClosed.preimage a)
 intro z k; rw [F.sheet.mem_pushforward (ℱ).symm (show z ∈ (radialChart β).source from (source_eq β).symm ▸ mem_univ z)]; refine ⟨fun s => ?_, fun s => s.1.1⟩
 have i := u (mem_image_of_mem ℱ (show z ∈ Icc x y×ˢ univ from ⟨k, trivial⟩)); exact ⟨⟨s, mt (fun q => Puncture.interiors_subset_bodies _ q) i.2⟩, Metric.ball_subset_closedBall (h i.1)⟩
omit u h

private def radialBall (β : SelfDiffeomorph AmbientSpace)
    (p : ℬ.PreservesOrientation ℬ β.toPartialDiffeomorph) (t : ℝ) :=
  (roundPort t).place β.toPartialDiffeomorph p (fun _ _ => trivial)

variable (t)

lemma body_eq : (radialBall β p t).body = β '' (roundPort t).body := EmbeddedBall.place_body ..

lemma inside_eq : (radialBall β p t).inside = β '' (roundPort t).inside :=
  EmbeddedBall.place_inside ..

lemma cone_eq_cylinder (L : FramedLink) :
    L.cone.pushforward (radialBall β p t).chart = L.cylinder.pushforward ℱ := by
  change L.cone.pushforward ((ofLinearEquiv (radialDilation t)).trans _) = _; rw [←FramedSubmanifold.pushforward_pushforward, cone_invariant_under_scaling, radialChart, ← FramedSubmanifold.pushforward_pushforward]; rfl

private lemma frame_on_rim (a : sheet) {t} (k : RegularSlice (a.pushforward (ℱ).symm) t)
    {α : SelfDiffeomorph AmbientSpace}
    (l : ∀ z : ThreeSphere, FrameField.pull CylinderModel ℱ
        (a.pushforward α.symm.toPartialDiffeomorph).frame =ᶠ[𝓝 (t, z)] Straightening.TimeSpace.prod
        k.strand.frame) :
    ∀ z ∈ (radialBall β p t).boundary, (a.pushforward α.symm.toPartialDiffeomorph).frame =ᶠ[𝓝 z]
      ((⟨k.strand, k.closed⟩ : FramedLink).cone.pushforward (radialBall β p t).chart).frame := by
 rintro _ ⟨z, i, rfl⟩
 let L : FramedLink := ⟨k.strand, k.closed⟩
 rw [cone_eq_cylinder]
 change _=ᶠ[𝓝 (ℱ (t, ⟨z, i⟩))] _; apply ((ℱ).eventually_iff_comp (x := (t, ⟨z, i⟩)) (by simp [source_eq])).mpr
 filter_upwards [l ⟨z, i⟩] with x t'; apply ContinuousLinearMap.ext; intro r
 obtain ⟨v, rfl⟩ := ((ℱ).tangentIso (x := x) (by simp [source_eq])).surjective r; rw [Straightening.TimeSpace.prod_formula] at t'
 exact (DFunLike.congr_fun t' v).trans (L.cylinder.pushforward_frame_apply _
     (show x ∈ _ from (source_eq β).symm ▸ mem_univ _) v).symm

lemma frame_pushforward {B : Ball} (K : FramedLink) (α : SelfDiffeomorph AmbientSpace)
    (k : ℬ.PreservesOrientation ℬ α.toPartialDiffeomorph) (p q : sheet)
    (e : p = q.pushforward α.toPartialDiffeomorph)
    (i : ∀ z ∈ B.boundary, q.frame=ᶠ[𝓝 z] (K.cone.pushforward B.chart).frame) :
    ∀ z ∈ (B.place α.toPartialDiffeomorph k (fun _ _ => trivial)).boundary,
      p.frame=ᶠ[𝓝 z] (K.cone.pushforward ((B.place α.toPartialDiffeomorph k
            (fun _ _ => trivial)).chart)).frame := by
 erw [EmbeddedBall.place_boundary]; rintro _ ⟨x, p', rfl⟩
 erw [show K.cone.pushforward _ = (K.cone.pushforward B.chart).pushforward
     α.toPartialDiffeomorph from (FramedSubmanifold.pushforward_pushforward ..).symm, e]
 apply (α.toPartialDiffeomorph.eventually_iff_comp (x := x) trivial).mpr
 filter_upwards [i x p'] with x t; apply ContinuousLinearMap.ext; intro s; obtain ⟨r, rfl⟩ := (α.toPartialDiffeomorph.tangentIso (x := x) trivial).surjective s
 exact (q.pushforward_frame_apply α.toPartialDiffeomorph (x := x) trivial _).trans
   ((DFunLike.congr_fun t r).trans ((K.cone.pushforward B.chart).pushforward_frame_apply
       α.toPartialDiffeomorph (x := x) trivial r).symm)

private lemma exists_inner_radius {U : Set AmbientSpace} (u : IsCompact U) (h : U ⊆ disk 4) :
    ∃ x < 0, U ⊆ (roundPort x).inside := by
 rcases U.eq_empty_or_nonempty with p|p; exact ⟨-1,by norm_num,p.symm ▸ empty_subset _⟩
 obtain ⟨x, d, v⟩ := u.exists_isMaxOn p continuous_norm.continuousOn; obtain ⟨y, r, e⟩ := exists_between (mem_ball_zero_iff.mp (h d))
 let b := (norm_nonneg x).trans_lt r; refine ⟨Real.log y, Real.log_neg b e, ?_⟩
 rw [inside_roundPort, Real.exp_log b]; exact fun x p => mem_ball_zero_iff.mpr ((v p).trans_lt r)
include w p

lemma exists_collared_enclosure (k : IsCompact U) (i : U ⊆ β '' disk 4) (h : V ⊆ disk 4)
    (j : V∩ holeBodies F.holes ⊆ U) :
    ∃ (B : Ball) (L : FramedLink), B.body ⊆ V ∧ U ⊆ B.inside ∧
      ∀ z ∈ B.boundary, F.sheet.frame=ᶠ[𝓝 z] (L.cone.pushforward B.chart).frame := by
 have g : β.symm '' U ⊆ disk 4 := by
   rintro _ ⟨x, p, rfl⟩; obtain ⟨y, k, rfl⟩ := i p; rw [β.symm_apply_apply]; exact k
 obtain ⟨x, i', t⟩ := exists_inner_radius (k.image β.symm.continuous) g; let D := ℱ '' (Icc x 0 ×ˢ univ)
 have a : D ⊆ V\U := by
   rintro _ ⟨z, k, rfl⟩; refine ⟨w (mem_image_of_mem _ (radial_mem_closedDisk.mpr k.1.2)), fun p => (not_lt.mpr k.1.1) (radial_mem_inside.mp ?_)⟩
   have e := t (mem_image_of_mem β.symm p); change β.symm (β (radial z)) ∈ _ at e; rwa [β.symm_apply_apply] at e
 have u : D ⊆ V \ holeBodies F.holes := fun x p => ⟨(a p).1, fun t => (a p).2 (j ⟨(a p).1, t⟩)⟩
 obtain ⟨t', b, c⟩ := exists_regularLevel _ (x := x) (isCompact_restriction H F _ h u) i'
 obtain ⟨α, z, l⟩ := product_frame (source_eq β) F.sheet c b; let B := radialBall β p t'; let C := α.toPartialDiffeomorph
 have d : ℬ.PreservesOrientation ℬ C := z.preserves_orientation ℬ
 refine ⟨B.place C d (fun _ _ => trivial), ⟨c.strand, c.closed⟩, ?_ , ?_,
     frame_pushforward _ _ d F.sheet _ ?_ (frame_on_rim β p F.sheet c l)⟩
 · erw [EmbeddedBall.place_body]; rintro _ ⟨x, i, rfl⟩; rw [show B.body = _ from body_eq t' β p] at i; exact (z.within (a.trans sdiff_subset)).mpr
     (w (image_mono ((body_roundPort t').symm ▸ Metric.closedBall_subset_closedBall (ε₁ := Real.exp t') (Real.exp_le_one_iff.mpr b.2.le)) i))
 · erw [EmbeddedBall.place_inside]; intro y p; refine ⟨y, ?_, z.fixed (fun b => (a b).2 p)⟩
   rw [show B.inside = _ from inside_eq t' β _]; have p := t (mem_image_of_mem β.symm p)
   refine ⟨_, ?_ , β.apply_symm_apply y⟩; rw [inside_roundPort] at p ⊢; exact Metric.ball_subset_ball (Real.exp_le_exp.mpr b.1.le) p
 exact (F.sheet.pushforward_diff_symm α.symm).symm

end

end OAI.Geometry.Skein.BallContraction.Configuration.RadialSlicing
