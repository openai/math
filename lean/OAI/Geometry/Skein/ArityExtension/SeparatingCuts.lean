import OAI.Geometry.Skein.ArityExtension.SubballCut
import OAI.Geometry.Skein.EnclosingCut

/-!
Radial charts avoiding the remaining slots give an enclosing cut for any initial group of slots and
common refinements for cuts enclosing the same pair.
-/

/-! ## Avoiding finite segment trees -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

namespace SegmentAvoidance

def IsThin (K : Set AmbientSpace) := ∀ x ∈ Kᶜ, ∀ O, IsOpen O → O.Nonempty →
  ∃ U ⊆ O, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, segment ℝ x y ⊆ Kᶜ

variable {K J : Set AmbientSpace}

lemma isThin_union (a : IsThin K) (b : IsThin J) : IsThin (K∪J) := by
  intro x m O o p
  obtain ⟨U, t, u, g, q⟩ := a x (mt Or.inl m) O o p
  obtain ⟨V, n, v, y, r⟩ := b x (mt Or.inr m) U u g
  rw [compl_union]
  exact ⟨V, n.trans t, v, y, fun z i => subset_inter (q z (n i)) (r z i)⟩

lemma isThin_segment (p q : AmbientSpace) : IsThin (segment ℝ p q) := by
  classical
  intro x t O o v
  let s : Finset AmbientSpace := {x, p, q}
  let A := Submodule.span ℝ (s : Set AmbientSpace)
  have h : A≠⊤ := by
    intro y
    have w : Module.finrank ℝ A ≤ 3 :=
      (finrank_span_finset_le_card (R := ℝ) s).trans
        ((Finset.card_insert_le x _).trans ((Nat.add_le_add_right (Finset.card_insert_le p _) 1).trans (by simp)))

    rw [y, finrank_top, finrank_euclideanSpace_fin] at w; norm_num at w
  have d : Dense (A : Set AmbientSpace)ᶜ := interior_eq_empty_iff_dense_compl.mp
    (not_nonempty_iff_eq_empty.mp (mt (Submodule.eq_top_of_nonempty_interior' A) h))
  obtain ⟨y, n, m⟩ := d.exists_mem_open o v
  refine ⟨_, inter_subset_left, o.inter A.closed_of_finiteDimensional.isOpen_compl, ⟨y, m, n⟩, ?_⟩
  intro z i a u y
  obtain ⟨b, r, hr, p', v, f⟩ := u
  have w : r ≠ 0 := by
    intro h; subst r; have b1:b=1:= by simpa using v
    subst b a
    exact t (by simpa using y)
  have g : a ∈ A := by
    obtain ⟨b, r, -, -, -, h⟩ := y; rw [←h]; exact A.add_mem
      (A.smul_mem _ (Submodule.subset_span (by simp [s])))
      (A.smul_mem _ (Submodule.subset_span (by simp [s])))
  have u := A.smul_mem r⁻¹ (A.sub_mem g
    (A.smul_mem b (Submodule.subset_span (by exact (by simp [s]:x∈(s:Set AmbientSpace))))))
  rw [← f, add_sub_cancel_left, inv_smul_smul₀ w] at u
  exact i.2 u

lemma isPreconnected_compl (k : IsThin K) : IsPreconnected Kᶜ := by
  rcases Kᶜ.eq_empty_or_nonempty with h|⟨x,i⟩
  · rw [h]; exact isPreconnected_empty
  refine isPreconnected_of_forall x (fun y t => ?_)
  obtain ⟨U, -, o, n, g⟩ := k x i _ isOpen_univ univ_nonempty
  obtain ⟨V, s, -, ⟨z, r⟩, h⟩ := k y t U o n
  exact ⟨_, union_subset (g z (s r)) (h z r), Or.inl (left_mem_segment ..),
      Or.inr (left_mem_segment ..),
    (convex_segment x z (𝕜 := ℝ)).isPreconnected.union z (right_mem_segment ..) (right_mem_segment ..)
      (convex_segment y z (𝕜 := ℝ)).isPreconnected⟩

def Joinable (U : Set AmbientSpace) (x y : AmbientSpace) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ IsPreconnected K ∧ IsThin K ∧ x ∈ K ∧ y ∈ K

variable {U : Set AmbientSpace} {x y z : AmbientSpace}

lemma trans (i : Joinable U x y) (j : Joinable U y z) : Joinable U x z := by
  obtain ⟨P, a, b, c, d, e, h⟩ := i; obtain ⟨Q, t, u, v, r, s, g⟩ := j
  exact ⟨_, union_subset a t, b.union u, c.union y h s v, isThin_union d r, Or.inl e, Or.inr g⟩

lemma joinable_of_segment_subset (p : segment ℝ x y ⊆ U) : Joinable U x y :=
  ⟨_,p,(segment_eq_image ℝ x y).symm ▸ (isCompact_Icc.image (by fun_prop :
    Continuous fun θ : ℝ => (1-θ) • x + θ • y)), (convex_segment ..).isPreconnected, isThin_segment x y, left_mem_segment .., right_mem_segment ..⟩

lemma joinable_of_isPreconnected (o : IsOpen U) (p : IsPreconnected U) (a : x ∈ U) (b : y ∈ U) :
    Joinable U x y := by
  let r := Joinable U x
  have c : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, w ∈ U ∧ (r w ↔ r z) := by
    intro z h
    obtain ⟨d, e, j⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds h)

    filter_upwards [Metric.ball_mem_nhds z e] with w v
    have g : z ∈ Metric.ball z d := Metric.mem_ball_self e
    exact ⟨j v, fun q => trans q (joinable_of_segment_subset
          (((convex_ball z d).segment_subset v g).trans j)),
      fun q => trans q (joinable_of_segment_subset (((convex_ball z d).segment_subset g v).trans j))⟩
  have e:IsOpen {w|w∈U ∧ r w} :=
    isOpen_iff_mem_nhds.mpr fun z m => (c z m.1).mono fun _ t => ⟨t.1, t.2.mpr m.2⟩
  have g:IsOpen {w|w∈U ∧ ¬r w} :=
    isOpen_iff_mem_nhds.mpr fun z m => (c z m.1).mono fun _ t => ⟨t.1, mt t.2.mp m.2⟩
  by_contra m
  have u:U⊆{w|w∈U ∧ r w}∪{w|w∈U ∧ ¬r w} := by intro z t; by_cases h:r z; exacts [Or.inl ⟨t,h⟩,Or.inr ⟨t,h⟩]
  obtain ⟨q, -, i, w⟩ := p _ _ e g u ⟨x, a, a, joinable_of_segment_subset (by simpa)⟩ ⟨y, b, b, m⟩
  exact w.2 i.2

end SegmentAvoidance

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy

/-- Find a presentation of the open interior as a star. -/
lemma exists_chart_interior (f : AmbientBall S) :
    ∃ D : GlobalRadialChart S, D.region = f.inside := by
  let p := AngularChart.ballChart (0 : AmbientSpace) 1 zero_lt_one
  have a : p.source = univ := AngularChart.ballChart_source ..
  have t : p.target = disk 4 := AngularChart.ballChart_target ..
  let b := p.trans f.chart
  have v : b.source = univ := eq_univ_of_forall fun y =>
    have z : y ∈ p.source := a ▸ trivial
    ⟨z, f.disk_subset_source (Metric.ball_subset_closedBall ((t ▸ p.mem_target z : p y ∈ disk 4)))⟩
  obtain ⟨d, h⟩ := exists_negative_det AmbientSpace
  obtain ⟨g, k, l, w⟩ := S.orientation.exists_positive_chart b.symm v d h
  refine ⟨⟨g.symm, l.trans v, by rw [free_fullPiece];exact subset_univ _, S.orientation.preservesOrientation_symm w⟩, ?_⟩
  change g.source = _
  rw [k]
  ext x

  constructor
  · intro i; exact ⟨_, t ▸ i.2, f.chart.apply_symm_apply i.1⟩
  rintro ⟨y, s, rfl⟩
  have z := f.disk_subset_source (Metric.ball_subset_closedBall s)
  exact And.intro (f.chart.mem_target z)
    ((f.chart.symm_apply_apply z).symm ▸ (t.symm ▸ s : y ∈ p.target) : f.chart.symm (f.chart y) ∈ p.target)

variable (D : GlobalRadialChart S)

lemma body_subset_region (x : ℝ) : (D.ball x).body ⊆ D.region := by
  rw [D.body]; exact image_subset_iff.mpr fun _ _ => D.chart.mem_target (D.source_eq.symm ▸ trivial)

lemma exists_ball_covering_compact {K : Set S.X} (k : IsCompact K) (h : K ⊆ D.region) :
    ∃ f : AmbientBall S, K ⊆ f.inside ∧ f.body ⊆ D.region := by
  obtain ⟨x, g⟩ := D.enclose h k
  exact ⟨_, g, body_subset_region ..⟩

lemma not_isCompact_region : ¬ IsCompact D.region := by
  intro h
  have v : IsCompact (Set.univ : Set AmbientSpace) := by
    rw [←D.source_eq]
    change IsCompact D.chart.symm.target
    rw [show D.chart.symm.target = _ from D.chart.toPartialEquiv.symm.image_source_eq_target.symm]
    exact h.image_of_continuousOn D.chart.symm.continuousOn
  exact (@NoncompactSpace.noncompact_univ AmbientSpace _ _) v

lemma exists_chart_covering_finite {U K : Set S.X} (o : IsOpen U) (c : IsConnected U) (h : K ⊆ U)
    (k : K.Finite) :
    ∃ D : GlobalRadialChart S, K ⊆ D.region ∧ closure D.region ⊆ U := by
  obtain ⟨W, w⟩ := exists_chart_subset o c.nonempty
  obtain ⟨m, p, g⟩ :=
    exists_move_finite_into o c.isPreconnected W.isOpen_region (empty_subset _) isClosed_empty h k
    (W.isConnected_region.nonempty.mono (subset_inter Subset.rfl w))
  obtain ⟨E, y⟩ := GlobalRadialChart.exists_chart_preimage m W
  obtain ⟨f, x, z⟩ := exists_ball_covering_compact E k.isCompact (y ▸ g)
  obtain ⟨C, q⟩ := exists_chart_interior f
  have t := z.trans (y ▸ preimage_mono w)
  exact ⟨C, q ▸ x, (closure_minimal (q ▸ f.inside_sub) f.body_closed).trans
    (t.trans fun a i => m.f.symm_apply_apply a ▸ p.symm.within.mapsTo sdiff_subset i)⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable {a z : SeparatingCut.Slot S} {r l : List (SeparatingCut.Slot S)} {f : AmbientBall S}
  {L : FramedLink}

private lemma disjoint_bodies (u : (r++l).Pairwise SeparatingCut.Slot.Apart) :
    Disjoint (bodies r) (bodies l) := by
  apply Set.disjoint_left.mpr
  intro x m t
  obtain ⟨i, h, k⟩ := (mem_bodies _).mp m
  obtain ⟨j, p, v⟩ := (mem_bodies _).mp t
  exact Set.disjoint_left.mp ((List.pairwise_append.mp u).2.2 i h j p) k v

lemma exists_separating_chart (F : BallFilling f L) (e : F.slots = r++l) :
    ∃ D : GlobalRadialChart S, bodies r ⊆ D.region ∧ D.region ⊆ f.inside ∧
      Disjoint D.region (bodies l) := by
  have h : bodies (r++l) ⊆ f.inside := e ▸ F.bodies
  have q := List.pairwise_append.mp (e ▸ F.apart)
  rw [bodies_append, union_subset_iff] at h
  have d : Disjoint (bodies r) (bodies l) := disjoint_bodies (e ▸ F.apart)
  obtain ⟨U, s⟩ := exists_chart_interior f
  have i := s ▸ U.isConnected_region
  have t := finite_centers l

  obtain ⟨B, v, z⟩ := exists_chart_covering_finite (f.inside_open.sdiff t.isClosed)
    (And.intro (nonempty_diff_finite f.inside_open i.nonempty t)
      (isPreconnected_diff_finite f.inside_open i.isPreconnected t))
    (K := centers r)
    (fun x a => ⟨h.1 (centers_subset_bodies _ a), mt (fun y => centers_subset_bodies _ y)
      (Set.disjoint_left.mp d (centers_subset_bodies _ a))⟩) (finite_centers r)
  have r' : bodies r ⊆ f.inside\bodies l := fun x k => ⟨h.1 k, Set.disjoint_left.mp d k⟩
  have l' : bodies l ⊆ f.inside\bodies r := fun x k => ⟨h.2 k, Set.disjoint_right.mp d k⟩

  obtain ⟨n, u, y⟩ := exists_shrink q.1 (f.inside_open.sdiff (bodies_closed _)) r' B.isOpen_region v
  let K := n.f ⁻¹' closure B.region
  have w : centers l ⊆ Kᶜ := by
    intro x p e
    have r :=
      u.within.apply (show x ∉ f.inside\bodies l from fun i => i.2 (centers_subset_bodies _ p))
    exact (z (r ▸ (show n.f x ∈ _ from e))).2 p

  obtain ⟨m, a, g⟩ := exists_shrink q.2.1 (f.inside_open.sdiff (bodies_closed _)) l'
    ((isClosed_closure.preimage n.f.continuous).isOpen_compl) w
  let b := m.trans n
  obtain ⟨D, j⟩ := GlobalRadialChart.exists_chart_preimage b B
  refine ⟨D, j ▸ (fun x p => ?_), j ▸ ?_, j ▸ Set.disjoint_right.mpr
      (fun x i e => g (mem_image_of_mem _ i) (subset_closure e))⟩
  · rw [mem_preimage, PositiveDiffeomorph.trans_apply, a.within.apply (fun h => h.2 p)]
    exact y (mem_image_of_mem _ p)
  intro x q
  exact b.f.symm_apply_apply x ▸
    ((a.mono (B := f.inside) sdiff_subset).trans (u.mono sdiff_subset)).symm.within.mapsTo Subset.rfl
      (z (subset_closure q)).1

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable (D : GlobalRadialChart S)

lemma region_eq_image : D.region = D.chart '' univ :=
  D.source_eq ▸ D.chart.toPartialEquiv.image_source_eq_target.symm

lemma chart_injective : Injective D.chart :=
  fun _ _ e => D.chart.injOn_source (D.source_eq ▸ trivial) (D.source_eq ▸ trivial) e

lemma chart_continuous : Continuous D.chart :=
  continuous_iff_continuousAt.mpr fun _x => D.chart.continuousAt (D.source_eq ▸ trivial)

variable {P Q H R T : Set AmbientSpace}
    {U E : Set S.X} {x y : S.X}
/-- Wires in prescribed open connected U in D, connecting x and y. -/
def ConnectsInChart (U : Set S.X) (x y : S.X) (P : Set AmbientSpace) :=
  SegmentAvoidance.IsThin P ∧ IsCompact P ∧ IsPreconnected P ∧ (D.chart '' P ⊆ U) ∧ x ∈
    D.chart '' P ∧ y ∈ D.chart '' P

lemma exists_connection_in_chart (v : IsOpen U) (s : IsPreconnected U) (h : U ⊆ D.region)
    (i : x ∈ U) (j : y ∈ U) :
    ∃ P, ConnectsInChart D U x y P := by
  obtain ⟨P, o, k, t, p, a, b⟩ := SegmentAvoidance.joinable_of_isPreconnected
    (D.chart.symm.isOpen_image v h) (s.image _ (D.chart.symm.continuousOn.mono h))
    (mem_image_of_mem _ i) (mem_image_of_mem _ j)

  refine ⟨P, p, k, t, ?_, ⟨_, a, D.chart.apply_symm_apply (h i)⟩, _, b, D.chart.apply_symm_apply
      (h j)⟩
  rintro _ ⟨u, l, rfl⟩; obtain ⟨z, n, rfl⟩ := o l; simpa only [D.chart.apply_symm_apply (h n)]

variable {l : List (SeparatingCut.Slot S)}

lemma exists_chart_avoiding_slots (v : SegmentAvoidance.IsThin P) (k : IsCompact P)
    (p : bodies l ⊆ D.region) (d : l.Pairwise SeparatingCut.Slot.Apart)
    (h : Disjoint (D.chart '' P) (bodies l)) :
    ∃ V : GlobalRadialChart S, D.chart '' P ⊆ V.region ∧ V.region ⊆ D.region ∧
      Disjoint V.region (bodies l) := by
  let K := D.chart '' P
  have t : IsCompact K := k.image (chart_continuous D)
  have a : K ⊆ D.region := (region_eq_image D) ▸ image_mono (subset_univ _)
  have c : IsPreconnected (D.region\K) := by
    rw [region_eq_image]
    unfold K
    rw [← image_sdiff (chart_injective D)]
    rw [show univ \ P = Pᶜ by ext; simp]
    exact (SegmentAvoidance.isPreconnected_compl v).image _ (chart_continuous D).continuousOn
  obtain ⟨b, i, j⟩ := exists_ball_covering_compact D t a
  have o := b.body_closed
  have u : (D.region\b.body).Nonempty := by
    by_contra y; exact not_isCompact_region D ((Subset.antisymm (fun x h => of_not_not
      (fun g => y ⟨x, h, g⟩)) j).symm ▸ b.body_compact)

  obtain ⟨m, s, g⟩ := exists_move_slots_into d (D.isOpen_region.sdiff t.isClosed) c
    (fun x q => And.intro (p q) (Set.disjoint_right.mp h q)) o.isOpen_compl
    (u.mono fun x e => ⟨e.2, e.1, fun h => e.2 (b.inside_sub (i h))⟩)
  obtain ⟨B, w⟩ := exists_chart_interior b
  obtain ⟨V, z⟩ := GlobalRadialChart.exists_chart_preimage m B
  rw [w] at z
  refine ⟨V, z ▸ ?_, z ▸ ?_, z ▸ Set.disjoint_right.mpr (fun x k a => g (mem_image_of_mem _ k)
        (b.inside_sub a))⟩
  · intro x k; rw [mem_preimage, s.within.apply (fun y => y.2 k)]; exact i k
  intro x t; exact m.f.symm_apply_apply x ▸ s.symm.within.mapsTo sdiff_subset (j (b.inside_sub t))

lemma exists_subchart_containing_pair {V : GlobalRadialChart S} (p : ConnectsInChart D U x y P)
    (f : IsOpen U) (q : D.chart '' P ⊆ V.region) :
    ∃ W : GlobalRadialChart S, x ∈ W.region ∧ y ∈ W.region ∧ W.region ⊆ U∩V.region := by
  obtain ⟨_, _, g, k, a, b⟩ := p
  let I := connectedComponentIn (U∩V.region) x
  have v :=
    (g.image _ (chart_continuous D).continuousOn).subset_connectedComponentIn a (subset_inter k q)

  let : LocallyConnectedSpace S.X:=by exact ChartedSpace.locallyConnectedSpace AmbientSpace S.X
  obtain ⟨W, e, j⟩ :=
    exists_chart_covering_finite ((f.inter V.isOpen_region).connectedComponentIn (x := x))
    (And.intro (show I.Nonempty from ⟨x, v a⟩) isPreconnected_connectedComponentIn)
    (show {x, y} ⊆ I by rw [insert_subset_iff, singleton_subset_iff];exact ⟨v a, v b⟩) (by simp)
  exact ⟨_, e (by simp), e (by simp), subset_closure.trans
      (j.trans (connectedComponentIn_subset ..))⟩

end

end OAI.Geometry.Skein.ArityExtension

/-! ## Ranging between neighborhoods of two balls -/

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable {s t : SeparatingCut.Slot S} {l : List (SeparatingCut.Slot S)}
    {f a b : AmbientBall S} {F E : Set S.X} {L : FramedLink}

section pull

lemma exists_chart_pullback (m : PositiveDiffeomorph S) (D : GlobalRadialChart S) :
    ∃ B : GlobalRadialChart S, B.region = m.f ⁻¹' D.region :=
  GlobalRadialChart.exists_chart_preimage m D

lemma preimage_subset {U : Set S.X} {m : PositiveDiffeomorph S} (d : F ⊆ E) (h : m.IsotopicIn F)
    (p : U ⊆ E) :
    m.f ⁻¹' U ⊆ E := fun x i => m.f.symm_apply_apply x ▸ h.symm.within.mapsTo d (p i)

lemma disjoint_preimage {U : Set S.X} {m : PositiveDiffeomorph S}
    (d : Disjoint F E) (h : m.IsotopicIn F) (p : Disjoint U E) :
    Disjoint (m.f ⁻¹' U) E :=
  Set.disjoint_right.mpr fun x i j => Set.disjoint_right.mp p i
    (h.within.apply (Set.disjoint_right.mp d i) ▸ (mem_preimage.mp j) :
      x ∈ U)

end pull

variable (u : a.body ⊆ f.inside)
    (d : Disjoint a.body (bodies l))
    (x : bodies [s, t] ⊆ a.inside)
    (v : b.body ⊆ f.inside)
    (h : Disjoint b.body (bodies l))
    (y : bodies [s, t] ⊆ b.inside)
    (g : l.Pairwise SeparatingCut.Slot.Apart) (w : bodies l ⊆ f.inside)
    (k : s.Apart t)

private lemma centers_pair :
    centers [s, t] = {s.port.center S.orientation, t.port.center S.orientation} := by
  simp [centers]
  change (fun z : SeparatingCut.Slot S => z.port.center S.orientation) ''
    ({s, t} : Set (SeparatingCut.Slot S)) = _
  rw [Set.image_insert_eq, Set.image_singleton]

include u d x v h y g w k

lemma exists_common_chart_for_pair :
    ∃ (C U V : GlobalRadialChart S), C.region ⊆ f.inside ∧ Disjoint C.region (bodies l) ∧
    bodies [s, t] ⊆ U.region ∧ bodies [s, t] ⊆ V.region ∧
    U.region ⊆ a.inside ∩ C.region ∧ V.region ⊆ b.inside ∩ C.region := by
  obtain ⟨D, z⟩ := exists_chart_interior f
  have r :=
    insert_subset_iff.mp (centers_pair ▸ (centers_subset_bodies [s, t]).trans (subset_inter x y))
  have n := singleton_subset_iff.mp r.2
  obtain ⟨P, p⟩ := exists_connection_in_chart D a.inside_open
    (by obtain ⟨A, i⟩ := exists_chart_interior a; rw [←i]; exact A.isConnected_region.2)
    (z ▸ a.inside_sub.trans u) r.1.1 n.1
  obtain ⟨Q, q⟩ := exists_connection_in_chart D b.inside_open
    (by obtain ⟨A, i⟩ := exists_chart_interior b; rw [←i]; exact A.isConnected_region.2)
    (z ▸ b.inside_sub.trans v) r.1.2 n.2
  obtain ⟨T, j, fits, safe⟩ :=
    exists_chart_avoiding_slots D (SegmentAvoidance.isThin_union p.1 q.1) (p.2.1.union q.2.1)
    (z ▸ w) g
    ((image_union D.chart P Q) ▸ disjoint_union_left.mpr ⟨d.mono_left (p.2.2.2.1.trans a.inside_sub),
       h.mono_left (q.2.2.2.1.trans b.inside_sub)⟩)

  obtain ⟨U, xx, xx', xb⟩ :=
    exists_subchart_containing_pair D p a.inside_open ((image_mono subset_union_left).trans j)
  obtain ⟨V, yy, yy', yb⟩ :=
    exists_subchart_containing_pair D q b.inside_open ((image_mono subset_union_right).trans j)
  obtain ⟨m, e, t⟩ :=
    exists_shrink (show [s, t].Pairwise SeparatingCut.Slot.Apart from by simpa using k)
    (a.inside_open.inter b.inside_open) (subset_inter x y) (U.isOpen_region.inter V.isOpen_region)
    (by rw[centers_pair, insert_subset_iff, singleton_subset_iff]; exact ⟨⟨xx, yy⟩, xx', yy'⟩)
  obtain ⟨T', i⟩ := exists_chart_pullback m T
  obtain ⟨U', j⟩ := exists_chart_pullback m U
  obtain ⟨V', o⟩ := exists_chart_pullback m V
  refine ⟨T', U', V', i ▸ preimage_subset (inter_subset_left.trans (a.inside_sub.trans u)) e
      (z ▸ fits),
    i ▸ disjoint_preimage (d.mono_left (inter_subset_left.trans a.inside_sub)) e safe,
    j ▸ image_subset_iff.mp (t.trans inter_subset_left),
    o ▸ image_subset_iff.mp (t.trans inter_subset_right), ?_, ?_⟩
  · rw [j, i]
    exact subset_inter (preimage_subset inter_subset_left e (xb.trans inter_subset_left))
      (preimage_mono (xb.trans inter_subset_right))
  rw [o, i]; exact subset_inter (preimage_subset inter_subset_right e (yb.trans inter_subset_left))
    (preimage_mono (yb.trans inter_subset_right))

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy
variable {f₀ : AmbientBall S} {L₀ : FramedLink} {F : BallFilling f₀ L₀}
    {r l : List (SeparatingCut.Slot S)} (U : GlobalRadialChart S) {K : Set S.X}
    (Fits : U.region ⊆ f₀.inside) (ex : F.slots = r++l)
    (safe : Disjoint U.region (bodies l))

include Fits ex safe in
lemma exists_enclosing_cut (k : IsClosed K) (p : K ⊆ U.region) (q : bodies r ⊆ K) :
    ∃ f : AmbientBall S, ∃ L, f.body ⊆ U.region ∧ K ⊆ f.inside ∧ SubballCut F r l f L := by
  let D : RadialChart S (ballPiece f₀ L₀) := ⟨U.chart, U.source_eq, Fits, U.preserves_orientation⟩

  obtain ⟨t, i⟩ := D.enclose p k.isCompact
  let V : Set SphereCylinder := Icc t (t+1) ×ˢ univ
  have a : Disjoint (D.cylinderChart '' V) (D.ball t).inside := by
    apply disjoint_left.mpr; rintro _ ⟨x, k, rfl⟩
    exact D.not_mem_interior_of_ge k.1.1
  have n : D.cylinderChart '' V ⊆ U.region := by
    rintro _ ⟨z, p, rfl⟩; exact D.chart.mem_target (x := RadialCoordinates.radial z) (D.source_eq.symm ▸ trivial)
  obtain ⟨τ, j, w⟩ := D.exists_straight_slice F (x := t) (y := t+1) (by
                                                           rw [ex, bodies_append]
                                                           exact disjoint_union_right.mpr
                                                             ⟨a.mono_right (q.trans i),
                                                              safe.mono_left n⟩) (lt_add_one t)
  obtain ⟨γ, b, h, l, g⟩ :=
    Straightening.realize_by_isotopy (P := Euclidean 3) D.cylinderChart w (show V ⊆
        D.cylinderChart.source from D.cylinderChart_source.symm ▸ subset_univ _)
    (Icc_mem_nhds j.1 j.2) isCompact_Icc w.closed.isCompact isOpen_univ (subset_univ _)
  have m : γ.SupportedIn U.region := b.within.mono (by
    rintro _ ⟨z, p, rfl⟩; exact D.chart.mem_target (x := RadialCoordinates.radial z) (D.source_eq.symm ▸ trivial))
  have s : γ.SupportedIn (ballPiece f₀ L₀).freeRegion := m.mono Fits
  have z := RadialChart.Straighten.aligned D F w h s l (fun i => g i (by simp))
  let f := D.ball τ
  let r := pushPort γ.symm f
  have t' : f.body ⊆ U.region := by
    change (D.ball τ).body ⊆ _
    rw [D.body]; exact image_subset_iff.mpr fun _ _ => D.chart.mem_target (D.source_eq.symm ▸ trivial)
  have u : K ⊆ r.inside := by
    rw [pushPort_inside]
    intro x n
    refine ⟨x, (D.ball_mono j.1.le).1 (i n), b.within.symm.apply (disjoint_right.mp a (i n))⟩
  have g : r.body ⊆ U.region := by
    rw [pushPort_body]; exact image_subset_iff.mpr ((m.symm.mapsTo Subset.rfl).mono t' Subset.rfl)
  refine ⟨r, RadialChart.Straighten.link D F w, g, u, ⟨g.trans Fits, ex, q.trans u,
        safe.mono_left g, fun x p => ?_⟩⟩
  let L := RadialChart.Straighten.link D F w
  have k : γ.f x ∈ f.boundary := by
    obtain ⟨t, r', rfl⟩ := p
    change γ.f (γ.f.symm _) ∈ _
    rw [γ.f.apply_symm_apply]; exact ⟨t, r', rfl⟩
  change F.frame =ᶠ[𝓝 x] (L.cone.pushforward (f.chart.trans γ.symm.chart)).frame
  rw [← FramedSubmanifold.pushforward_pushforward]
  filter_upwards [(γ.f.continuous.tendsto _).eventually (z _ k)] with y e
  change (F.sheet.pushforward γ.chart).frame (γ.f y) = (L.cone.pushforward f.chart).frame _ at e
  rw [FramedSubmanifold.pushforward_frame _ _ (show y ∈ γ.symm.chart.target from trivial)]
  change _ = ((L.cone.pushforward f.chart).frame (γ.f y)).comp (γ.chart.tangent y)
  rw [←e]; ext v : 1; exact (F.sheet.pushforward_frame_apply _ (show y ∈ γ.chart.source from trivial) _).symm

include ex in
lemma exists_cut_prefix :
    ∃ f : AmbientBall S, ∃ L, SubballCut F r l f L := by
  obtain ⟨D, a, b, c⟩ := exists_separating_chart F ex
  obtain ⟨f, L, -, -, w⟩ := exists_enclosing_cut D b ex c (bodies_closed _) a Subset.rfl
  exact ⟨_, _, w⟩

variable {s t : SeparatingCut.Slot S} {a b : AmbientBall S} {A B : FramedLink}
    (v : SubballCut F [s, t] l a A) (w : SubballCut F [s, t] l b B)

include v w

lemma exists_common_cut_refinement :
    ∃ p P q Q r R, SubballCut F [s, t] l p P ∧ SubballCut F [s, t] l q Q ∧
      SubballCut F [s, t] l r R ∧
      (show AmbientBall S from p).body ⊆ a.inside ∧ q.body ⊆ b.inside ∧
      p.body ⊆ r.inside ∧ q.body ⊆ r.inside := by

  have pa := List.pairwise_append.mp (v.slots_eq ▸ F.apart)
  have h := F.bodies; rw [v.slots_eq, bodies_append, union_subset_iff] at h
  obtain ⟨C, D, E, n, i, y, z, g, j⟩ :=
    exists_common_chart_for_pair v.ball_subset v.outside_disjoint v.inside_subset w.ball_subset
      w.outside_disjoint w.inside_subset pa.2.1 h.2
    (by simpa using pa.1)
  obtain ⟨p, P, o, t, v⟩ := exists_enclosing_cut D ((g.trans inter_subset_right).trans n) v.slots_eq
    (i.mono_left (g.trans inter_subset_right)) (bodies_closed _) y Subset.rfl
  obtain ⟨q, Q, l, -, u⟩ := exists_enclosing_cut E ((j.trans inter_subset_right).trans n) w.slots_eq
    (i.mono_left (j.trans inter_subset_right)) (bodies_closed _) z Subset.rfl
  obtain ⟨r, R, -, k, a⟩ :=
    exists_enclosing_cut C n v.slots_eq i (p.body_closed.union q.body_closed)
    (union_subset (o.trans (g.trans inter_subset_right)) (l.trans (j.trans inter_subset_right)))
    ((t.trans p.inside_sub).trans subset_union_left)
  exact ⟨p, P, q, Q, r, R, v, u, a, o.trans (g.trans inter_subset_left),
      l.trans (j.trans inter_subset_left),
    subset_union_left.trans k, subset_union_right.trans k⟩

end

end OAI.Geometry.Skein.ArityExtension

namespace OAI.Geometry.Skein.ArityExtension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open DiskReading BallSplitting BallSplitting.Substitution
variable {S : Ambient}

open BallIsotopy

abbrev Normal := AmbientSpace →L[ℝ] ℝ

def height (a : AmbientBall S) (q : Normal) : S.X→ℝ := q ∘ a.chart.symm

def wall (a:AmbientBall S) (q:Normal) := a.body ∩ {x|height a q x=0}

def negativeHalf (a:AmbientBall S) (q:Normal) := a.inside ∩ {x|height a q x<0}

def halfDisk (q:Normal) := disk 4 ∩ {x|q x<0}

variable {a b : AmbientBall S} {q : Normal} {x : S.X} {D : Set S.X} {m : PositiveDiffeomorph S}

lemma body_subset_target (a : AmbientBall S) : a.body ⊆ a.chart.target := by
  rintro _ ⟨y, i, rfl⟩; exact a.chart.mem_target (a.disk_subset_source i)

lemma continuousOn_height : ContinuousOn (height a q) a.body :=
  q.continuous.comp_continuousOn (a.chart.symm.continuousOn.mono (body_subset_target _))

lemma height_neg : height a (-q) x = -height a q x := rfl

lemma wall_neg : wall a (-q) = wall a q := by ext; simp [wall, height_neg]

lemma mem_negativeHalf_neg : x ∈ negativeHalf a (-q) ↔ x ∈ a.inside ∧ 0 < height a q x := by
  simp [negativeHalf, height_neg]

lemma negativeHalf_subset_slit : negativeHalf a q ⊆ a.inside \ wall a q :=
  fun _ k => ⟨k.1, fun i => k.2.ne i.2⟩

lemma positiveHalf_subset_slit : negativeHalf a (-q) ⊆ a.inside \ wall a q := by
  simpa only [wall_neg] using negativeHalf_subset_slit (S := S) (a := a) (q := -q)

lemma isClosed_wall : IsClosed (wall a q) :=
  continuousOn_height.preimage_isClosed_of_isClosed a.body_closed isClosed_singleton

lemma negativeHalf_eq_image : negativeHalf a q = a.chart '' halfDisk q := by
  ext x; constructor
  · rintro ⟨⟨x, h, rfl⟩, p⟩; exact ⟨x, ⟨h, a.chart.symm_apply_apply (a.disk_subset_source (Metric.ball_subset_closedBall h)) ▸ p⟩, rfl⟩
  rintro ⟨x, h, rfl⟩; exact ⟨⟨x, h.1, rfl⟩, by change q (a.chart.symm _) < 0; rw [a.chart.symm_apply_apply (a.disk_subset_source (Metric.ball_subset_closedBall h.1))]; exact h.2⟩

lemma isOpen_halfDisk : IsOpen (halfDisk q) :=
  Metric.isOpen_ball.inter (isOpen_Iio.preimage q.continuous)

lemma isOpen_negativeHalf : IsOpen (negativeHalf a q) :=
  negativeHalf_eq_image ▸ a.chart.isOpen_image isOpen_halfDisk (inter_subset_left.trans
      (Metric.ball_subset_closedBall.trans a.disk_subset_source))

lemma isPreconnected_negativeHalf : IsPreconnected (negativeHalf a q) := by
  rw [negativeHalf_eq_image]
  exact ((convex_ball (0 : AmbientSpace) 1).inter
    (convex_halfSpace_lt q.isLinear 0)).isPreconnected.image _
      (a.chart.continuousOn.mono (inter_subset_left.trans (Metric.ball_subset_closedBall.trans a.disk_subset_source)))

lemma height_move_neg (h : m.IsotopicIn (a.inside\wall a q)) (p : x ∈ a.body)
    (k : height a q x < 0) :
    height a q (m.f x) < 0 := by
  obtain ⟨γ, s⟩ := h
  let d := a.inside\wall a q
  have u (t : ℝ) : γ.step t x ∈ a.body := by
    by_contra i

    exact i ((((γ.step t).injective ((s _ (fun n => i (a.inside_sub n.1))).self_of_nhds t)).symm ▸
          p) : γ.step t x ∈ _)
  let f := fun t => height a q (γ.step t x)
  by_contra! i
  obtain ⟨t, -, j⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ 1)
    (f := f) (continuousOn_height.comp (γ.smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _=>u t)) ⟨by simpa [f,γ.starts] using k.le,γ.ends.symm ▸ i⟩
  have e := (γ.step t).injective ((s _ (fun v => v.2 ⟨u t, j⟩)).self_of_nhds t)
  exact k.ne ((show height a q (γ.step t x) = 0 from j).symm.trans (congrArg (height a q) e)).symm

def Aligned (q : Normal) (a b : AmbientBall S) :=
  ∀ x ∈ a.body, (height a q x < 0 ↔ height b q x < 0) ∧
  (height a (-q) x < 0 ↔ height b (-q) x < 0)

namespace Aligned

lemma wall_subset (h : Aligned q a b) (p : a.body ⊆ b.body) : wall a q ⊆ wall b q := by
  intro x k; obtain ⟨i, s⟩ := h x k.1
  refine ⟨p k.1, ?_⟩
  rcases lt_trichotomy (height b q x) 0 with g|g|g
  · exact False.elim ((i.mpr g).ne k.2)
  · exact g

  rw [height_neg, height_neg, k.2, neg_zero] at s; exact False.elim (lt_irrefl _ (s.mpr (neg_neg_of_pos g)))

lemma nested {c} (h : Aligned q a b) (i : Aligned q c b) (p : a.body ⊆ c.body) :
    Aligned q a c := fun x r => ⟨(h x r).1.trans ((i x (p r)).1.symm),
        (h x r).2.trans ((i x (p r)).2.symm)⟩

lemma trans {c} (h : Aligned q a b) (p : a.body ⊆ b.body) (i : Aligned q b c) :
    Aligned q a c := fun x r => ⟨(h x r).1.trans ((i x (p r)).1), (h x r).2.trans ((i x (p r)).2)⟩

lemma neg (h : Aligned q a b) : Aligned (-q) a b := by intro x p; rw[neg_neg]; exact (h x p).symm

lemma subset_negativeHalf (h : Aligned q a b) (i : D ⊆ a.inside) (v : D ⊆ negativeHalf b q) :
    D ⊆ negativeHalf a q := fun x t => ⟨i t, (h x (a.inside_sub (i t))).1.mpr (v t).2⟩

lemma of_chart (h : ∀ x ∈ closedDisk 4,
    (q x < 0 ↔ height b q (a.chart x) < 0) ∧ ((-q) x < 0 ↔ height b (-q) (a.chart x) < 0)) :
    Aligned q a b := by
  rintro _ ⟨x, h', rfl⟩
  simpa only [height, Function.comp_apply, a.chart.symm_apply_apply
      (a.disk_subset_source h')] using h x h'

lemma move (h : Aligned q a b) (d : a.body ⊆ b.body) (p : m.IsotopicIn (b.inside\wall b q)) :
    Aligned q (pushPort m a) b := by
  apply of_chart; intro x i
  let y := a.chart x
  have g : y ∈ a.body := ⟨_, i, rfl⟩
  have aux (q : Normal) (u : Aligned q a b) (p : m.IsotopicIn (b.inside\wall b q)) :
      q x < 0 ↔ height b q (m.f y) < 0 := by
    have r := (u _ g).1
    unfold y height at r; rw [Function.comp_apply, a.chart.symm_apply_apply (a.disk_subset_source i)] at r
    exact r.trans ⟨height_move_neg p (d g), fun k => (show height b q y <
          0 from m.f.symm_apply_apply y ▸ height_move_neg p.symm
      (p.within.mapsTo (sdiff_subset.trans b.inside_sub) (d g)) k)⟩
  exact ⟨aux q h p, aux (-q) h.neg (by rw[wall_neg];exact p)⟩

end Aligned

end

end OAI.Geometry.Skein.ArityExtension
