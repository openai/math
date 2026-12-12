import OAI.Geometry.Skein.DiskUnit
import OAI.Geometry.Skein.HemisphereCharts

/-!
Two framed balls cover the test disks of the unlink. Restricting a filling to a smaller ball
preserves the boundary framing needed for gluing.
-/

/-! Construct the testing surface, framed literally over both components with collars. -/

namespace OAI.Geometry.Skein.Unlink

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates
open Sector Sector.Meridian

noncomputable section

open DiskLabels.Compression DiskLabels.ChartPath DiskLabels.SphereCharts Sector.Meridian.Arc
  Sector.Meridian.Transport
variable {A : AxisChart.OrthogonalMap} {b : Bool} {R : ℝ} {e : OppositeFramings.outRadius < R}

lemma HalfBall.opposite (A) (b) : Disjoint (halfSpace A b) (halfSpace A (!b)) := by
 apply Set.disjoint_left.mpr; intro x i j; change 0 < side (!b) * signedHeight A x at j; rw [show side (!b)=-side b from (by cases b <;> simp [side]), neg_mul] at j
 exact (asymm (neg_pos.mp j) (show 0 < side b * signedHeight A x from i))

lemma HalfBall.isOpen_halfSpace (A) (b) : IsOpen (halfSpace A b) :=
  isOpen_Ioi.preimage (side b • signedHeight A).continuous

lemma HalfBall.mem_halfSpace {x} : x ∈ halfSpace A b ↔ 0 < side b* signedHeight A x := Iff.rfl

lemma HalfBall.radial_mem_halfSpace_iff (A) (b) (z : ThreeSphere) (p : ℝ) :
    radial (p, z) ∈ halfSpace A b ↔ ↑z ∈ halfSpace A b := by
 rw [mem_halfSpace, mem_halfSpace]; change 0 < side b* signedHeight A (Real.exp p • z.val) ↔ _; rw [map_smul, smul_eq_mul, mul_left_comm]; exact mul_pos_iff_of_pos_left (Real.exp_pos p)

lemma HalfBall.support_mem_halves {x} (p : x ∈ (rimLink A e).cone.support) :
    x ∈ halfSpace A true ∪ halfSpace A false := by
 have d : x ≠ 0 := fun h => (rimLink A e).zero_not_mem_cone (h ▸ p)
 rw [← radial.apply_symm_apply (show x ∈ _ from d)] at p ⊢
 generalize radial.symm x = t at *
 obtain ⟨t, z⟩ := t
 rw [(rimLink A e).cone_radial] at p
 rw [rimLink, (tiltedAxis _).support_corePair] at p
 rw [mem_union, radial_mem_halfSpace_iff, radial_mem_halfSpace_iff]
 rcases p with ⟨z,v⟩|⟨z,v⟩; subst_vars; exact Or.inl (signedHeight_pos A _ z); subst_vars; exact Or.inr (signedHeight_pos A _ z)

namespace HalfBall.DiskChart
variable (V : DiskChart A b e)

def surface := DiskLabels.framedPlane.pushforward V.chart

lemma mem_halfBall (x) (p : x ∈ V.surface.support) : x ∈ halfBall A b :=
  V.target_eq ▸ (DiskLabels.framedPlane.pushforward_sub_target _ p)

lemma frame_eq_cone (x) (p : x ∈ halfBall A b) (s : Real.exp logThreshold < ‖x‖) :
    V.surface.frame x = (rimLink A e).cone.frame x := by
 have h : x ∈ V.chart.target := V.target_eq.symm ▸ p
 obtain ⟨y, i, m⟩ :=
   (show ∃ y ∈ V.chart.source, V.chart y = x from ⟨_, V.chart.mem_source h,
         V.chart.apply_symm_apply h⟩)
 subst x
 apply ContinuousLinearMap.ext; intro v
 obtain ⟨u, rfl⟩ := (V.chart.tangentIso i).surjective v
 exact (DiskLabels.framedPlane.pushforward_frame_apply _ i u).trans
   (DFunLike.congr_fun (V.pulls_frame _ s) u).symm

lemma compact_truncated_surface :
    IsCompact (V.surface.support∩ Metric.closedBall 0 cutoffRadius) := by
 change IsCompact ((V.chart '' (V.chart.source ∩ DiskLabels.framedPlane.support)) ∩ Metric.closedBall 0 cutoffRadius); rw [V.source_eq, univ_inter]; exact V.compact_truncated_image

end HalfBall.DiskChart
namespace PairedDisks
open Unlink.HalfBall

open DiskLabels.Puncture

abbrev DiskCharts (A : AxisChart.OrthogonalMap) (e : OppositeFramings.outRadius < R) :=
  (b : Bool)→ DiskChart A b e

variable (V : DiskCharts A e)

private def combinedFrame (x : AmbientSpace) := (V true).surface.frame x + (V false).surface.frame x

private lemma combinedFrame_eq {b x} (p : x ∈ halfSpace A b) :
    combinedFrame V x = (V b).surface.frame x := by
 have i : (V (!b)).surface.frame x = 0 :=
   (V _).surface.frame_zero_off_support _ (fun e => Set.disjoint_left.mp (opposite A b) p
       ((V (!b)).mem_halfBall _ e).2)
 have t : combinedFrame V x=(V b).surface.frame x + (V (!b)).surface.frame x := by cases b; exact add_comm ..; rfl
 rw [t, i, add_zero]

private lemma combinedFrame_ne_zero {x} :
    combinedFrame V x ≠ 0 ↔ x ∈ (V true).surface.support ∪ (V false).surface.support := by
 constructor
 · intro h; by_contra r; exact h (by unfold combinedFrame; rw [(V true).surface.frame_zero_off_support _ (mt Or.inl r), (V false).surface.frame_zero_off_support _ (mt Or.inr r), add_zero])
 rintro (i|i)
 · rw [combinedFrame_eq V ((V true).mem_halfBall _ i).2]; exact FramedSubmanifold.frame_ne _ |>.2 i
 rw [combinedFrame_eq V ((V false).mem_halfBall _ i).2]; exact FramedSubmanifold.frame_ne _ |>.2 i

private lemma combinedFrame_eq_cone {x} (t : x ∈ disk 4) (u : Real.exp logThreshold < ‖x‖) :
    combinedFrame V x = (rimLink A e).cone.frame x := by
 have i {b : Bool} (p : x ∈ halfSpace A b) : combinedFrame V x = (rimLink A e).cone.frame x :=
   (combinedFrame_eq V p).trans ((V b).frame_eq_cone x ⟨t, p⟩ u)
 by_cases p : x ∈ halfSpace A true∪ halfSpace A false; exact Or.elim p i i
 have v := not_or.mp p
 refine Eq.trans ?_ ((rimLink A e).cone.frame_zero_off_support _
     (mt (fun h => support_mem_halves h) p)).symm
 by_contra m; exact p (((combinedFrame_ne_zero V).mp m).imp (fun i => ((V true).mem_halfBall _ i).2) (fun i => ((V false).mem_halfBall _ i).2))

private def blend (x : AmbientSpace) :=
  if cutoffRadius < ‖x‖ then (rimLink A e).cone.frame x else combinedFrame V x

private lemma blend_near {x} (u : Real.exp logThreshold < ‖x‖) :
    blend V=ᶠ[𝓝 x] (rimLink A e).cone.frame := by
 filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds u)] with y l
 unfold blend; split_ifs with j; rfl
 exact combinedFrame_eq_cone V (mem_ball_zero_iff.mpr (lt_of_le_of_lt
       (le_of_not_gt j) cutoffRadius_lt_one)) l

private lemma blend_core {x} (u : x ∈ disk 4) : blend V x = combinedFrame V x := by
 unfold blend; split_ifs with p; exact (combinedFrame_eq_cone V u (lt_trans threshold_lt_cutoff p)).symm; rfl

def surface : Surface := FramedSubmanifold.ofLocalFrames (blend V) fun x p => by
 by_cases i : x ∈ disk 4; swap
 · exact ⟨(rimLink A e).cone, blend_near _ (lt_of_lt_of_le
         (threshold_lt_cutoff.trans cutoffRadius_lt_one)
         (le_of_not_gt (mt (fun x => mem_ball_zero_iff.mpr x) i)))⟩
 rw [blend_core V i, combinedFrame_ne_zero] at p
 have t {b : Bool} (p : x ∈ (V b).surface.support) : blend V=ᶠ[𝓝 x] (V b).surface.frame := by
   filter_upwards [(show IsOpen (disk 4) from Metric.isOpen_ball).mem_nhds i,
       (isOpen_halfSpace A b).mem_nhds ((V b).mem_halfBall _ p).2] with y a
     b using (blend_core V a).trans (combinedFrame_eq V b)
 exact p.elim (fun p => ⟨_, t p⟩) (fun p => ⟨_, t p⟩)

lemma frame_on_halfBall {x} (i : x ∈ halfBall A b) : (surface V).frame x = (V b).surface.frame x :=
  (blend_core V i.1).trans (combinedFrame_eq V i.2)

lemma frame_eq_cone {x} (i : Real.exp logThreshold < ‖x‖) :
    (surface V).frame=ᶠ[𝓝 x] (rimLink A e).cone.frame :=
  blend_near V i

lemma support_subset : (surface V).support ⊆ halfSpace A true∪ halfSpace A false := fun x i => by
 have p := FramedSubmanifold.frame_ne (surface V)|>.2 i
 by_cases j : cutoffRadius < ‖x‖
 · exact support_mem_halves ((rimLink A e).cone.frame_ne|>.mp
       ((frame_eq_cone V (lt_trans threshold_lt_cutoff j)).self_of_nhds ▸ p))
 change blend V x ≠ 0 at p
 rw [blend, ite_eq_right j, combinedFrame_ne_zero] at p
 exact p.imp (fun i => ((V true).mem_halfBall _ i).2) (fun i => ((V false).mem_halfBall _ i).2)

lemma compact_surface : IsCompact ((surface V).support∩ DiskLabels.unitBall) := by
 obtain ⟨c, i, j⟩ := exists_between threshold_lt_cutoff
 let U : Set AmbientSpace := norm ⁻¹' Ici c
 have t : IsClosed (U : Set AmbientSpace) := isClosed_Ici.preimage continuous_norm
 have H : (rimLink A e).cone.support∩U = closure (rimLink A e).cone.support∩U := by
   ext x; apply and_congr_left; intro p; have v : c ≤ ‖x‖ := p
   exact ⟨fun z => subset_closure z, (rimLink A e).cone_closed_away_from_zero (x := x)
       (norm_pos_iff.mp (lt_of_lt_of_le ((Real.exp_pos _).trans i) v))⟩
 let σ := fun b : Bool => (V b).surface.support ∩ Metric.closedBall 0 cutoffRadius
 suffices h :
     (surface V).support∩ DiskLabels.unitBall = (σ true ∪ σ false) ∪
       ((rimLink A e).cone.support∩ U∩DiskLabels.unitBall) by
   rw [h, H, inter_comm _ DiskLabels.unitBall]; exact ((V true).compact_truncated_surface.union (V false).compact_truncated_surface).union ((isCompact_closedBall ..).inter_right (isClosed_closure.inter t))
 have v {x : AmbientSpace} (i : x ∈ Metric.closedBall (0 : AmbientSpace) cutoffRadius) :
     (surface V).frame x = combinedFrame V x :=
   blend_core _ (Metric.closedBall_subset_ball cutoffRadius_lt_one i)
 ext x; constructor
 · intro h; by_cases p : ‖x‖ ≤ cutoffRadius
   · have w : x ∈ Metric.closedBall 0 cutoffRadius := mem_closedBall_zero_iff.mpr p
     exact Or.inl (((combinedFrame_ne_zero V).mp ((v w) ▸ ((surface V).frame_ne.mpr h.1))).imp
         (fun a => ⟨a, w⟩) (fun a => ⟨a, w⟩))
   have z := lt_of_not_ge p
   refine Or.inr ⟨⟨?_, show c ≤ ‖x‖ from (lt_trans j z).le⟩, h.2⟩
   rw [← FramedSubmanifold.frame_ne, ← (frame_eq_cone V (threshold_lt_cutoff.trans z)).self_of_nhds]; exact (surface V).frame_ne.mpr h.1
 have k (p : x ∈ (rimLink A e).cone.support∩ U∩DiskLabels.unitBall) :
     x ∈ (surface V).support∩DiskLabels.unitBall := by
    refine ⟨?_, p.2⟩; rw [←FramedSubmanifold.frame_ne, (frame_eq_cone V (lt_of_lt_of_le i (show c ≤ ‖x‖ from p.1.2))).self_of_nhds, FramedSubmanifold.frame_ne]; exact p.1.1
 intro t; rcases t with t|t; swap; exact k t
 have Hx : x ∈ Metric.closedBall 0 cutoffRadius := t.elim And.right And.right; exact ⟨ (surface V).frame_ne.mp ( (show (surface V).frame x ≠ 0 from (v Hx).symm ▸ ((combinedFrame_ne_zero V).mpr (t.imp And.left And.left))) ), Metric.closedBall_subset_closedBall cutoffRadius_lt_one.le Hx⟩

variable (H : BallOperations)

def emptyDiagram : DiskReading.Filling H (rimLink A e) := { holes := [], sheet := surface V, valid := {
   apart := .nil
   fits:=by simp
   matching:=by simp
   outerCollar := fun _ k => frame_eq_cone _ (lt_of_lt_of_le (threshold_lt_cutoff.trans cutoffRadius_lt_one) (not_lt.mp (fun x => k (mem_ball_zero_iff.mpr x))))
   compact:=by simp [slotInteriors]; exact compact_surface V } }

-- Pole ports filling this surface.
structure InnerBall (b : Bool) where
  port : EmbeddedBall ℬ
  target_eq : port.chart.target = halfBall A b
  source_eq : port.chart.source = univ
  pull_in (x : AmbientSpace) : DiskLabels.PullsFrame port.chart (surface V) x

namespace InnerBall
variable {V} (f : InnerBall V b)

lemma mem_halfBall (x : AmbientSpace) : f.port.chart x ∈ halfBall A b :=
  f.target_eq ▸ (f.port.chart.mem_target (f.source_eq.symm ▸ mem_univ _))

lemma body_subset_halfBall : f.port.body ⊆ halfBall A b := f.target_eq ▸ f.port.body_sub_target

lemma framedBall : DiskLabels.FramedBall (surface V) (disk 4) f.port :=
  ⟨f.body_subset_halfBall.trans inter_subset_left, fun _ _ => Eventually.of_forall f.pull_in⟩

lemma mem_surface_iff (x : AmbientSpace) :
    f.port.chart x ∈ (surface V).support ↔ x ∈ DiskLabels.framedPlane.support := by
 have i : f.port.chart x ∈ halfBall A b := mem_halfBall f x
 have k :
     (surface V).frame (f.port.chart x) = (DiskLabels.framedPlane.pushforward f.port.chart).frame
       (f.port.chart x) := by
   apply ContinuousLinearMap.ext; intro v; have a : f.port.chart.source = univ := f.source_eq
   have k : x ∈ f.port.chart.source := a.symm ▸ mem_univ _
   obtain ⟨w, rfl⟩ := (f.port.chart.tangentIso k).surjective v
   exact (DFunLike.congr_fun (f.pull_in x) w).trans (DiskLabels.framedPlane.pushforward_frame_apply
       _ k _).symm
 rw [←FramedSubmanifold.frame_ne, k, FramedSubmanifold.frame_ne]; exact (DiskLabels.framedPlane.mem_pushforward_apply f.port.chart (f.source_eq.symm ▸ mem_univ _))

variable (V)

private def expandedBall (b : Bool) (s : ℝ) (p : s ∈ rate) : InnerBall V b := by
 let g := DiskLabels.Compression.compress s p; let P := g.symm.toPartialDiffeomorph
 let Q := (V b).chart; let J := P.trans Q
 have i:J.source=univ:=by simp [J,Q,P,(V b).source_eq]
 have u : J.target=halfBall A b := by simp [J,P,Q,(V b).target_eq]
 refine ⟨⟨J, fun _ _ => i.symm ▸ mem_univ _, ℬ.preservesOrientation_comp
       (ℬ.preservesOrientation_symm (DiskLabels.compress_positive s p)) (V b).positive⟩, u, i,
     fun x => ?_⟩
 have k : x ∈ J.source := i.symm ▸ mem_univ _
 apply ContinuousLinearMap.ext; intro v
 change (surface V).frame (J x) ((J.tangent x) v) = _
 rw [frame_on_halfBall V (u ▸ J.mem_target k), show J.tangent x = _ from tangent_trans P Q k]
 have h : DiskLabels.framedPlane.pushforward P=DiskLabels.framedPlane := by change DiskLabels.framedPlane.pushforward (DiskLabels.Compression.compress s p).symm.toPartialDiffeomorph=DiskLabels.framedPlane; nth_rw 1 [← compress_preserves_plane s p]; exact DiskLabels.framedPlane.pushforward_diff_symm g
 exact (DiskLabels.framedPlane.pushforward_frame_apply Q k.2 (P.tangent x v)).trans
   (DFunLike.congr_fun (DiskLabels.pullsFrame_of_preserves g.symm h x) v)

lemma exists_covering (b : Bool) (K : Set AmbientSpace) (k : IsCompact K) (h : K ⊆ halfBall A b) :
    ∃ J : InnerBall V b, K ⊆ J.port.inside := by
 let Q := (V b).chart
 have t : K ⊆ Q.target := (V b).target_eq.symm ▸ h
 obtain ⟨s, p, u⟩ :=
   exists_compression (Metric.ball_mem_nhds (0 : AmbientSpace) (by norm_num : (0 : ℝ) < 1))
     (k.image_of_continuousOn (Q.symm.continuousOn.mono t))
 refine ⟨expandedBall V b s p, fun x i => ⟨ (DiskLabels.Compression.compress s p) (Q.symm x),
       u (mem_image_of_mem _ (mem_image_of_mem _ i)), ?_⟩⟩
 change Q ((DiskLabels.Compression.compress s p).symm _) = _
 rw [(DiskLabels.Compression.compress s p).symm_apply_apply]; exact Q.apply_symm_apply (t i)

end InnerBall
end PairedDisks

end

end OAI.Geometry.Skein.Unlink

namespace OAI.Geometry.Skein.Unlink.PairedDisks

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates
open Sector Sector.Meridian
noncomputable section

open Unlink.HalfBall
open Sector.Meridian.Arc Sector.Meridian.Transport DiskLabels.SphereCharts DiskLabels.Puncture
variable {A : AxisChart.OrthogonalMap} {R : ℝ} {e : OppositeFramings.outRadius < R}
  {V : DiskCharts A e}

abbrev InnerBalls (V : DiskCharts A e) := (b : Bool)→ InnerBall V b

variable (u : InnerBalls V)

lemma disjoint_balls (b : Bool) : Disjoint (u b).port.body (u (!b)).port.body :=
  (opposite A b).mono ((u b).body_subset_halfBall.trans inter_subset_right)
    ((u (!b)).body_subset_halfBall.trans inter_subset_right)

variable {j i : Skein.Bidegree} {H : BallOperations} (x : H.Label DiskLabels.unknot j)
  (y : H.Label DiskLabels.unknot i)
local notation "f" => (emptyDiagram V H)
lemma framedBall_empty (b : Bool) : DiskLabels.FramedBall (f).sheet (usable f) (u b).port := by
 rw [usable]; change DiskLabels.FramedBall _ (_ \ holeBodies ([] : List (DiskReading.Slot H))) _; simp only [holeBodies, List.not_mem_nil, iUnion_false, iUnion_empty, sdiff_empty]; exact (u b).framedBall

abbrev singleInsertion := insertLabel f (framedBall_empty (H := H) u false) y

lemma framedBall_after_insert :
    DiskLabels.FramedBall (singleInsertion u y).sheet (usable (singleInsertion u y))
      (u true).port := by
 let v := framedBall_empty (H := H) u false; refine ⟨?_, fun x k => ?_⟩
 · change (u true).port.body ⊆ disk 4 \ holeBodies [Slot.mk (u false).port DiskLabels.unknot i y]; rw [holeBodies_singleton]; exact subset_inter ((u true).framedBall.body_subset) (fun x h => Set.disjoint_left.mp (disjoint_balls u true) h)
 have p := (u true).port.disk_subset_source k
 have s : (u true).port.chart x ∉ (u false).port.inside :=
   mt (fun z => (u false).port.inside_sub z) (Set.disjoint_left.mp (disjoint_balls u true)
       (mem_image_of_mem _ k))
 filter_upwards [((u true).port.chart.continuousAt p).eventually (v.patch_out s)] with z q
 unfold DiskLabels.PullsFrame; change (v.puncturedSurface.frame _).comp _ = _
 rw [show v.puncturedSurface.frame _ = _ from (show v.puncturedSurface.frame ((u true).port.chart z) = _ from q)]; exact (u true).pull_in z

def doubleInsertion := insertLabel (singleInsertion u y) (framedBall_after_insert u y) x

lemma body_doubleInsertion :
    (doubleInsertion u x y).body = ((surface V).support∩ DiskLabels.unitBall) \
      ((u false).port.inside ∪ (u true).port.inside) := by
 rw [doubleInsertion, body_insertLabel, singleInsertion, body_insertLabel]; simp [Filling.body, slotInteriors, emptyDiagram, sdiff_sdiff]

lemma body_doubleInsertion_diff (b : Bool) :
    (doubleInsertion u x y).body = ((surface V).support ∩ DiskLabels.unitBall) \
      ((u b).port.inside ∪ (u (!b)).port.inside) := by
  cases b <;> rw [body_doubleInsertion]; rfl; rw [union_comm]; rfl

lemma frame_doubleInsertion {x : AmbientSpace} (m : x ∉ (u false).port.inside)
    (t : x ∉ (u true).port.inside) (p : H.Label DiskLabels.unknot j)
    (q : H.Label DiskLabels.unknot i) :
    (doubleInsertion u p q).sheet.frame =ᶠ[𝓝 x] (surface V).frame :=
  ((framedBall_after_insert u q).patch_out t).trans ((framedBall_empty (H := H) u false).patch_out
      m)

open DiskLabels.Compression DiskLabels.UnknotLabels

private lemma isPreconnected_plane_complement :
    IsPreconnected (DiskLabels.framedPlane.support \ disk 4) := by
 let q : ℝ×Circle→AmbientSpace :=
   fun x => DiskLabels.splitCoordinates.symm (planeToComplex.symm (x.1 • (x.2.val : ℂ)), 0)
 have v : Continuous q:= by unfold q; fun_prop
 have t :
     DiskLabels.framedPlane.support \ disk 4 = q '' (Ici (1 : ℝ) ×ˢ (Set.univ : Set Circle)) := by
   have p (x : ℝ×Circle) : DiskLabels.axial (q x) = _ :=
     (show DiskLabels.axial (q x) = planeToComplex.symm
         (x.1 • x.2.val) from DiskLabels.axial_split_symm _ )
   have j(x) : DiskLabels.normal (q x) = 0 := DiskLabels.normal_split_symm _
   ext x; constructor
   · rintro ⟨w, i⟩
     rw [DiskLabels.framedPlane_on] at w
     have a : 1≤‖DiskLabels.axial x‖:= by rw [←DiskLabels.norm_axial x w]; exact not_lt.mp fun v=> i (mem_ball_zero_iff.mpr v)
     have b : 0 < ‖DiskLabels.axial x‖ := lt_of_lt_of_le zero_lt_one a
     let z : Circle :=
       ⟨ (‖DiskLabels.axial x‖)⁻¹ • planeToComplex (DiskLabels.axial x),
           mem_sphere_zero_iff_norm.mpr
           (by rw [norm_smul_of_nonneg (inv_nonneg.mpr b.le), planeToComplex.norm_map, inv_mul_cancel₀ b.ne'])⟩
     refine ⟨(‖DiskLabels.axial x‖, z), ⟨a, trivial⟩, DiskLabels.splitCoordinates.injective ?_⟩
     simp only [q, z, w, DiskLabels.splitCoordinates.apply_symm_apply, smul_inv_smul₀ b.ne',
         LinearIsometryEquiv.symm_apply_apply, DiskLabels.splitCoordinates_apply]
   rintro ⟨y, i, rfl⟩; refine ⟨DiskLabels.framedPlane_on.mpr (j _), ?_⟩
   have k : 1 ≤ y.1 := i.1
   rw [show q y ∈ disk 4 ↔ ‖q y‖ < 1 from mem_ball_zero_iff, DiskLabels.norm_axial _ (j _), p, planeToComplex.symm.norm_map, norm_smul_of_nonneg (by linarith : 0 ≤ y.1), Circle.norm_coe, mul_one]; linarith
 rw [t]; exact (isPreconnected_Ici.prod isPreconnected_univ).image _ v.continuousOn

def puncturedDisk (b : Bool) := (u b).port.chart '' (DiskLabels.framedPlane.support \ disk 4)

lemma puncturedDisk_eq_inter (b : Bool) :
    puncturedDisk u b = ( (doubleInsertion u x y).body)∩ halfBall A b := by
 let J := u b
 have H (x : AmbientSpace) : x ∈ disk 4 ↔ J.port.chart x ∈ J.port.inside :=
   ((J.port.chart.injOn_source.mem_image_iff (Metric.ball_subset_closedBall.trans
           J.port.disk_subset_source) (J.source_eq.symm ▸ mem_univ x))).symm
 ext z; rw [body_doubleInsertion_diff u x y b]; constructor
 · rintro ⟨z, h, rfl⟩; have p := J.mem_halfBall z; refine ⟨⟨⟨ (J.mem_surface_iff _).mpr h.1, Metric.ball_subset_closedBall p.1⟩, fun t => ?_⟩, p⟩
   refine t.elim (mt (H z).mpr h.2) (fun i => ?_)
   exact disjoint_left.mp (opposite A b) p.2 ((u (!b)).body_subset_halfBall
       ((u (!b)).port.inside_sub i)).2
 rintro ⟨p, k⟩
 obtain ⟨w, r, m⟩ :=
   (show ∃ x ∈ J.port.chart.source, J.port.chart x = z from ⟨_, J.port.chart.mem_source
         (J.target_eq.symm ▸ k), J.port.chart.apply_symm_apply (J.target_eq.symm ▸ k)⟩)
 subst_vars; exact ⟨w, ⟨ (J.mem_surface_iff _).1 p.1.1, mt (fun i => Or.inl ((H w).1 i)) p.2⟩, rfl⟩

lemma isPreconnected_puncturedDisk (b : Bool) : IsPreconnected (puncturedDisk u b) :=
  isPreconnected_plane_complement.image _ ((continuousOn_univ.mp
        ((u b).source_eq ▸ (u b).port.chart.continuousOn)).continuousOn)

lemma closure_subset_body (b : Bool) : closure (puncturedDisk u b) ⊆ (doubleInsertion u x y).body :=
  closure_minimal (by rw [puncturedDisk_eq_inter u x y b]; exact inter_subset_left)
    (doubleInsertion u x y).body_compact.isClosed

lemma inner_rim_mem_closure (b : Bool) (v : ThreeSphere) (k : v ∈ DiskLabels.unknot.sheet.support) :
    (u b).port.chart v.val ∈ closure (puncturedDisk u b) :=
  subset_closure (mem_image_of_mem _ ⟨DiskLabels.framedPlane_on.mpr (DiskLabels.unknot_on.mp k),
        fun t => ne_of_lt (show _ < _ from t) v.prop⟩)
include x y
lemma outer_rim_mem_closure (b : Bool) (z : Circle) :
    ((tiltedAxis A).corePoint b z).val ∈ closure (puncturedDisk u b) := by
 let R := (tiltedAxis A).corePoint b z; let T (p : ℝ) := radial (p, R); let q := doubleInsertion u x y
 have t : T 0=R.val:= by simp [T]
 have w:Continuous T:= by simp only [T, RadialCoordinates.radial_apply]; fun_prop
 have r : ∀ c, T c ∈ halfSpace A b :=
   fun c => (radial_mem_halfSpace_iff A b R c).2 (signedHeight_pos A b z)
 have s : R ∈ (rimLink A e).sheet.support := (tiltedAxis A).core_subset e b (mem_range_self _)
 have j : q.sheet.frame =ᶠ[𝓝 (R.val)] (rimLink A e).cone.frame :=
   q.valid.outerCollar R.val (fun u => ne_of_lt (show _ < _ from u) R.prop)
 have m:T 0∉holeBodies q.holes := by rw [t]; intro u; exact ne_of_lt (show _<_ from DiskLabels.Substitution.bodies_subset_disk q u) R.prop
 have p : ∀ᶠ v in 𝓝[<] (0 : ℝ), T v ∈ puncturedDisk u b := by
   rw [puncturedDisk_eq_inter u x y b]
   filter_upwards [self_mem_nhdsWithin, w.continuousAt.continuousWithinAt
       (show (holeBodies q.holes)ᶜ ∈ 𝓝 (T 0) from (isClosed_holeBodies _).isOpen_compl.mem_nhds m),
       (w.continuousAt.continuousWithinAt.eventually (show q.sheet.frame=ᶠ[𝓝 (T 0)]
           (rimLink A e).cone.frame from t.symm ▸ j))] with y k i l
   have w : T y ∈ disk 4 := radial_mem_disk.mpr k
   refine ⟨(show T y ∈ q.body from ⟨⟨?_, mt (fun x => interiors_subset_bodies _ x) i⟩,
           Metric.ball_subset_closedBall w⟩), w, r y⟩
   rw [← FramedSubmanifold.frame_ne, show q.sheet.frame (T y) = _ from (show _ = _ from l), FramedSubmanifold.frame_ne]; exact ((rimLink A e).cone_radial ..).2 s
 rw [show _ = T 0 from t.symm]
 exact mem_closure_of_tendsto w.continuousAt.continuousWithinAt p

variable (d : DotAction H) (p : d.SlideLaws)
include p
private lemma dot_eq_evaluation (b : Bool) (z v : ThreeSphere)
    (l : z = (tiltedAxis A).corePoint b 1) (t : v ∈ DiskLabels.unknot.sheet.support)
    (q : DiskReading.Filling H (rimLink A e)) (i0 : Skein.Bidegree)
    (a : H.Label DiskLabels.unknot i0) (s : (doubleInsertion u x y).ReplaceLabel q (u b).port a
      (d.dot DiskLabels.unknot v i0 a)) :
    d.onTotal (rimLink A e) z (doubleInsertion u x y).evaluation = q.evaluation := by
 subst z; obtain ⟨W, g, r, k⟩ := p.extends_over_filling (doubleInsertion u x y)
 refine (r _ ((tiltedAxis A).core_subset e b (mem_range_self _))).symm.trans
   ((g _ (closure_subset_body u x y b) (isPreconnected_puncturedDisk u b).closure _
       (outer_rim_mem_closure u x y b 1) _ (inner_rim_mem_closure u b v t)).trans (k _ _ v t a s))

lemma dot_first :
    d.onTotal _ ((tiltedAxis A).corePoint true 1) (doubleInsertion u x y).evaluation =
      (doubleInsertion u (d.dot _ basePoint j x) y).evaluation :=
  dot_eq_evaluation u x y d p true _ basePoint rfl basePoint_mem _ j x {
   l := []
   r := (singleInsertion u y).holes
   small := rfl
   large := rfl
   sheet := rfl }

lemma dot_second :
    d.onTotal _ ((tiltedAxis A).corePoint false 1) (doubleInsertion u x y).evaluation =
      (doubleInsertion u x (d.dot _ basePoint i y)).evaluation :=
  dot_eq_evaluation u x y d p false _ basePoint rfl basePoint_mem _ i y {
   l := [⟨(u true).port, DiskLabels.unknot, j, x⟩]
   r := []
   small := rfl
   large := rfl
   sheet := rfl }

end

end OAI.Geometry.Skein.Unlink.PairedDisks

namespace OAI.Geometry.Skein.DiskLabels.Restriction

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates
open Sector Sector.Meridian
noncomputable section

open Puncture Substitution
variable {K L : FramedLink} {H : BallOperations} {f : DiskReading.Filling H L} {B : EmbeddedBall ℬ}
  {l r : List (DiskReading.Slot H)}

structure Within (B : EmbeddedBall ℬ) (K : FramedLink) (l r : List (DiskReading.Slot H))
    (f : DiskReading.Filling H L) :
    Prop where
  in_disk : B.body ⊆ disk 4
  holes : f.holes.Perm (l++r)
  holes_subset_inside : holeBodies l ⊆ B.inside
  apart : Disjoint B.body (holeBodies r)
  on_rim : ∀ x ∈ B.boundary, f.sheet.frame=ᶠ[𝓝 x] (K.cone.pushforward B.chart).frame

namespace Within

variable (j : Within B K l r f)
include j
lemma body_subset_target {s} (p : s ∈ l) : s.port.body ⊆ B.chart.target :=
  (subset_holeBodies p).trans (j.holes_subset_inside.trans (B.inside_sub.trans B.body_sub_target))

def shrink (i : Fin l.length) : DiskReading.Slot H :=
  (l.get i).rechart ((l.get i).port.place B.chart.symm
      (ℬ.preservesOrientation_symm B.preserves_orientation) (j.body_subset_target
        (List.get_mem ..)))

lemma body_shrink_subset (i) : (j.shrink i).port.body ⊆ disk 4 := by
 erw [shrink, Slot.rechart_port, EmbeddedBall.place_body]
 rintro _ ⟨x, m, rfl⟩; obtain ⟨y, h, rfl⟩ := j.holes_subset_inside (subset_holeBodies (List.get_mem l i) m); rw [B.chart.symm_apply_apply (B.disk_subset_source (Metric.ball_subset_closedBall h))]; exact h

lemma mem_holes_iff {x : AmbientSpace} (p : x ∈ unitBall) :
    B.chart x ∈ slotInteriors l ↔ x ∈ slotInteriors (List.ofFn j.shrink) := by
 have h (i : Fin l.length) : x ∈ (j.shrink i).port.inside ↔ B.chart x ∈ (l.get i).port.inside := by
   erw [Within.shrink, Slot.rechart_port, EmbeddedBall.place_inside]; constructor
   · rintro ⟨y, v, z⟩; rw [←z, show B.chart _ = _ from B.chart.apply_symm_apply (j.body_subset_target (List.get_mem l i) ((l.get i).port.inside_sub v))]; exact v
   exact fun v => ⟨_, v, B.chart.symm_apply_apply (B.disk_subset_source p)⟩
 rw [slotInteriors_ofFn, mem_iUnion]
 simp_rw [h]; rw [slotInteriors_mem]; refine ⟨fun ⟨s, v, h⟩ => ?_, fun ⟨i, t⟩ => ⟨_, List.get_mem l i, t⟩⟩
 obtain ⟨i, rfl⟩ := List.mem_iff_get.mp v; exact ⟨i, h⟩

private lemma inner (x : AmbientSpace) (p : x ∈ unitBall\disk 4) :
    (f.sheet.pushforward B.chart.symm).frame=ᶠ[𝓝 x] K.cone.frame := by
 have i : x ∈ unitSphere 4 :=
   (show x ∈ disk 4∪ unitSphere
       4 by simpa only [closedDisk, unitBall, disk, unitSphere, Metric.ball_union_sphere] using p.1).resolve_left
     p.2
 have h := B.disk_subset_source p.1
 filter_upwards [B.chart.open_source.mem_nhds h, (B.chart.continuousAt h).eventually
     (j.on_rim (B.chart x) (mem_image_of_mem _ i))] with y m t
 apply ContinuousLinearMap.ext; intro z
 rw [FramedSubmanifold.pushforward_frame f.sheet B.chart.symm (show y ∈ _ from m)]; change f.sheet.frame (B.chart y) (B.chart.tangent y z) = _
 rw [show f.sheet.frame _ = _ from (show f.sheet.frame (B.chart y) = _ from t)]; exact K.cone.pushforward_frame_apply _ m _

def restrictedSurface :=
  BallSplitting.SheetGluing.sheet Metric.isOpen_ball Metric.isClosed_closedBall
    Metric.ball_subset_closedBall j.inner

private lemma agrees {x : AmbientSpace} (p : x ∈ unitBall) :
    j.restrictedSurface.frame=ᶠ[𝓝 x] (f.sheet.pushforward B.chart.symm).frame :=
  BallSplitting.SheetGluing.inside _ _ _ _ p

private lemma mem_support_iff {x : AmbientSpace} (p : x ∈ unitBall) :
    x ∈ j.restrictedSurface.support ↔ B.chart x ∈ f.sheet.support := by
 rw [← FramedSubmanifold.frame_ne, (j.agrees p).self_of_nhds, FramedSubmanifold.frame_ne]; exact f.sheet.mem_pushforward B.chart.symm (B.disk_subset_source p)

private lemma mem_body_iff {x : AmbientSpace} (p : x ∈ unitBall) :
    x ∈ j.restrictedSurface.support∩(slotInteriors (List.ofFn j.shrink))ᶜ ↔ B.chart x ∈ f.body := by
 have s := ((f.perm (l++r) j.holes)).body
 change _ ↔ B.chart x ∈ f.sheet.support∩(slotInteriors f.holes)ᶜ∩unitBall
 have v : slotInteriors f.holes=slotInteriors l∪slotInteriors r := by rw [←slotInteriors_append,slotInteriors,slotInteriors]; simp only [j.holes.mem_iff]
 have k : B.chart x ∈ B.body := mem_image_of_mem _ p
 simp only [Set.mem_inter_iff, j.mem_support_iff p, Set.mem_compl_iff, ← j.mem_holes_iff p, v,
     mem_union, or_iff_left (disjoint_left.mp (j.apart.mono_right
         (Puncture.interiors_subset_bodies r)) k), and_iff_left (Metric.ball_subset_closedBall
       (j.in_disk k) : B.chart x ∈ unitBall)]

lemma shrink_matches (i : Fin l.length) : (j.shrink i).Matches j.restrictedSurface := by
 have h :=
   f.valid.matching (l.get i) (j.holes.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.get_mem ..))))
 have d : (j.shrink i).Matches (f.sheet.pushforward B.chart.symm) :=
   ⟨mt ((f.sheet.mem_pushforward_apply B.chart.symm (j.body_subset_target (List.get_mem ..)
           ((l.get i).port.center_body ℬ))).mp) h.omitted,
   fun z k v => by
    filter_upwards [(j.shrink i).port.chart.open_source.mem_nhds
        ((j.shrink i).port.disk_subset_source k), h.collar z k v] with y s t
    exact (PuncturedSurface.ball_comp B.chart.symm (l.get i).port.chart f.sheet s).trans t ⟩
 exact DiskReading.Slot.Matches.congr _ d (fun x k => (j.agrees (Metric.ball_subset_closedBall
         (j.body_shrink_subset i k))).symm)

set_option backward.isDefEq.respectTransparency false in
lemma compatible : IsFilling K (List.ofFn j.shrink) j.restrictedSurface := by
 refine { apart := ?_, fits := fun x p => ?_, matching := fun x i => ?_, outerCollar := fun x i => BallSplitting.SheetGluing.outside _ _ _ j.inner i, compact := ?_ }
 · have f : List.Pairwise DiskReading.Slot.Apart l :=
     (List.pairwise_append.mp (f.valid.perm j.holes).apart).1
   rw [List.pairwise_iff_get] at f
   refine List.pairwise_ofFn.mpr fun i u h => (?_)
   obtain p := f i u h
   simp only [Within.shrink, DiskReading.Slot.Apart, Slot.rechart_port, EmbeddedBall.place_body]
   rw [Set.disjoint_left]; rintro _ ⟨x, m, rfl⟩ ⟨y, k, e⟩; exact disjoint_left.mp p m (B.chart.symm.injOn_source (j.body_subset_target (List.get_mem l u) k) (j.body_subset_target (List.get_mem l i) m) e ▸ k)
 · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp p; exact j.body_shrink_subset i
 · obtain ⟨w, rfl⟩ := List.mem_ofFn.mp i; exact j.shrink_matches w
 suffices H :
     j.restrictedSurface.support∩(slotInteriors (List.ofFn j.shrink))ᶜ∩ closedDisk 4 =
       B.chart.symm '' (f.body∩B.body) by
   rw [H]; exact (f.body_compact.inter_right B.body_closed).image_of_continuousOn (B.chart.symm.continuousOn.mono (inter_subset_right.trans B.body_sub_target))
 ext x; constructor
 · rintro ⟨i, v⟩; have p := (j.mem_body_iff v).1 i; exact ⟨_, ⟨p, mem_image_of_mem _ v⟩, B.chart.symm_apply_apply (B.disk_subset_source v)⟩
 rintro ⟨_, ⟨q, z, h, rfl⟩, rfl⟩; rw [B.chart.symm_apply_apply (B.disk_subset_source h)]; exact ⟨(j.mem_body_iff h).2 q, h⟩

def restrictedDiagram : DiskReading.Filling H K :=
  ⟨List.ofFn j.shrink, j.restrictedSurface, j.compatible⟩

lemma children_match : List.Forall₂ Slot.Same (j.restrictedDiagram.toIndexed.children B) l := by
 rw [children_eq_map]; change List.Forall₂ _ ((List.ofFn j.shrink).map _) l; rw [List.map_ofFn]
 have a (i : Fin l.length) : Slot.Same (includeHole B (j.shrink i)) (l.get i) := by
   rw [includeHole_eq_rechart B _ (j.body_shrink_subset i)]; refine ⟨rfl, fun x k => ?_⟩
   let P := (includeHole B (j.shrink i)).port
   have q := (P.chart).open_source.mem_nhds (P.disk_subset_source k)
   unfold P at q; rw [includeHole_eq_rechart B _ (j.body_shrink_subset i)] at q
   filter_upwards [q] with y v; exact B.chart.apply_symm_apply (show (l.get i).port.chart y ∈ B.chart.target from v.1.2)
 exact List.forall₂_iff_get.mpr ⟨by simp, fun k v p => by simpa using a ⟨k, p⟩⟩

lemma frame_eq_near (x) (s : x ∈ B.body) :
    (j.restrictedDiagram.sheet.pushforward B.chart).frame=ᶠ[𝓝 x] f.sheet.frame := by
 obtain ⟨x, i, rfl⟩ := s; apply (B.chart.eventually_iff_comp (B.disk_subset_source i)).mpr
 filter_upwards [B.chart.open_source.mem_nhds (B.disk_subset_source i), j.agrees i] with y p t
 apply ContinuousLinearMap.ext; intro r; obtain ⟨w, rfl⟩ := (B.chart.tangentIso p).surjective r
 refine (j.restrictedSurface.pushforward_frame_apply _ p w).trans ((DFunLike.congr_fun (t.trans (FramedSubmanifold.pushforward_frame f.sheet B.chart.symm p)) w).trans ?_); rfl

end Within

end

end OAI.Geometry.Skein.DiskLabels.Restriction
