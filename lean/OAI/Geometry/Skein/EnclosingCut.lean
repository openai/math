import OAI.Geometry.Skein.BallIsotopy
import OAI.Geometry.Skein.CoreLoop

/-!
By shrinking disjoint marked balls and moving their centers, one can fit them into a single chart.
An enclosing cut then evaluates the filling in disk coordinates.
-/

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region
open DiskReading CoreLoop BallSplitting
open CoreLoop.ClosedEvaluation BallSplitting.Substitution
variable {S : Ambient}

abbrev fullPiece (S : Ambient) : Region S := (fullSlice S).piece

abbrev ClosedFilling (S : Ambient) := Region.Filling (fullPiece S)

abbrev GlobalRadialChart (S : Ambient) := RadialChart S (fullPiece S)

def GlobalRadialChart.region (D : GlobalRadialChart S) := D.chart.target

@[simp] lemma carrier_fullPiece (S) : (fullPiece S).carrier = univ := full_carrier

@[simp] lemma free_fullPiece (S) : (fullPiece S).freeRegion = univ := full_free

lemma GlobalRadialChart.isOpen_region (D : GlobalRadialChart S) : IsOpen D.region :=
  D.chart.open_target

lemma GlobalRadialChart.isConnected_region (D : GlobalRadialChart S) : IsConnected D.region := by
  rw [region, show D.chart.target = D.chart '' univ from ?_]
  · exact isConnected_univ.image _ (D.source_eq ▸ D.chart.continuousOn)
  conv => rhs; rw [←D.source_eq]
  exact (D.chart.toPartialEquiv.image_source_eq_target).symm

abbrev EnclosingCut (F : BallIsotopy.ClosedFilling S) (f : EmbeddedBall S.orientation)
    (L : FramedLink) :=
  BallCut F [] F.slots f L

end

end OAI.Geometry.Skein.BallIsotopy

/-! ## Open regions minus finitely many points -/

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

variable {S : Ambient} {W : Set S.X} {x y : S.X}

private lemma exists_connected_punctured_nhds (o : IsOpen W) (i : x ∈ W) :
    ∃ V, x ∈ V ∧ V ⊆ W ∧ IsOpen V ∧ IsConnected (V \ {x}) := by
  let c := ofChartAt AmbientSpace S.X x
  have u : x ∈ c.source := mem_ofChartAt_source ..
  have v : c.symm (c x) ∈ W := (c.symm_apply_apply u).symm ▸ i
  obtain ⟨r, p, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds (c.mem_target u))
    ((c.symm.continuousAt (c.mem_target u)) (o.mem_nhds v)))

  let a : OpenPartialHomeomorph AmbientSpace AmbientSpace := OpenPartialHomeomorph.univBall (c x) r
  have d : a.source = univ := OpenPartialHomeomorph.univBall_source ..
  have t : a.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target (c x) p
  have e : a 0 = c x := OpenPartialHomeomorph.univBall_apply_zero ..
  let f := a.trans c.symm.toOpenPartialHomeomorph
  have all (y : AmbientSpace) : y ∈ f.source :=
    have z : y ∈ a.source := d ▸ trivial
    ⟨z, (h (t ▸ a.mapsTo z)).1⟩
  have z : f 0 = x := Eq.trans (congrArg c.symm e) (c.symm_apply_apply u)
  refine ⟨f.target, z ▸ f.mapsTo (all _), fun y m => ?_, f.open_target, ?_⟩
  · rw [← f.right_inv m]; exact (h (t ▸ a.mapsTo (d.symm ▸ trivial))).2
  have j : f.target \ {x} = f '' {0}ᶜ := by
    ext y; constructor
    · rintro ⟨l, g⟩; refine ⟨_, fun (r : f.symm y = 0) => ?_, f.right_inv l⟩
      exact g ((f.right_inv l).symm.trans ((congrArg f r).trans z))
    rintro ⟨y, l, rfl⟩
    exact ⟨f.mapsTo (all _), fun n => l (f.injOn (all _) (all _)
          ((show f y = x from n).trans z.symm))⟩
  rw [j]
  exact (isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank
    (by norm_num [AmbientSpace,Euclidean])) _).image _
    (f.continuousOn.mono fun _ _ => all _)

private lemma isPreconnected_diff_singleton (o : IsOpen W) (c : IsPreconnected W) (x : S.X) :
    IsPreconnected (W \ {x}) := by
  classical
  by_cases m : x ∈ W; swap
  · rwa [show W \ {x} = W from Subset.antisymm sdiff_subset fun y j => ⟨j,
          fun (e : y = x) => m (e ▸ j)⟩]
  obtain ⟨V, i, s, h, z⟩ := exists_connected_punctured_nhds o m
  have a : V \ {x} ⊆ W \ {x} := sdiff_subset_sdiff_left s
  intro u v p q l b d
  by_contra r
  have g : W ⊆ V ∪ u ∪ v := fun y m =>
    if e : y = x then Or.inl (Or.inl (e.symm ▸ i)) else Or.imp_left Or.inr (l ⟨m, e⟩)
  let w : V \ {x} ⊆ u ∪ v := a.trans l
  have e : V \ {x} ∩ (u∩v)=∅ :=
    eq_empty_of_subset_empty (subset_empty_iff.mpr (not_nonempty_iff_eq_empty.mp (fun i => r
        (i.mono (inter_subset_inter_left _ a)))))
  rcases isPreconnected_iff_subset_of_disjoint.mp z.isPreconnected _ _ p q w e with t|t
  · have sub : W ⊆ (V∪u) ∪ (v \ {x}) := fun y m =>
      if e : y = x then Or.inl (Or.inl (e.symm ▸ i)) else Or.imp_right (fun j => ⟨j, e⟩) (g m)
    obtain ⟨y, n, l, s, a⟩ := c _ _ (h.union p) (q.sdiff isClosed_singleton) sub
      (b.mono fun _ x => ⟨x.1.1, Or.inr x.2⟩) (d.mono fun _ x => ⟨x.1.1, x.2, x.1.2⟩)
    exact r ⟨y, ⟨n, a⟩, l.elim (fun i => t ⟨i, a⟩) id, s⟩
  have sub : W ⊆ (u \ {x}) ∪ (V∪v) := fun y m =>
    if e : y = x then Or.inr (Or.inl (e.symm ▸ i)) else Or.imp (fun j => ⟨j, e⟩) Or.inr (l ⟨m, e⟩)
  obtain ⟨y, n, ⟨s, a⟩, l⟩ := c _ _ (p.sdiff isClosed_singleton) (h.union q) sub
    (b.mono fun _ x => ⟨x.1.1, x.2, x.1.2⟩) (d.mono fun _ x => ⟨x.1.1, Or.inr x.2⟩)
  exact r ⟨y, ⟨n, a⟩, s, l.elim (fun i => t ⟨i, a⟩) id⟩

lemma isPreconnected_diff_finite (o : IsOpen W) (c : IsPreconnected W) {A : Set S.X}
    (q : A.Finite) :
    IsPreconnected (W \ A) := by
  induction A, q using Set.Finite.induction_on with
  | empty => simpa
  | @insert y B _ f ih =>
     rw [insert_eq, union_comm, ←sdiff_sdiff]
     exact isPreconnected_diff_singleton (o.sdiff f.isClosed) ih y

lemma nonempty_diff_finite (o : IsOpen W) (h : W.Nonempty) {A : Set S.X} (q : A.Finite) :
    (W \ A).Nonempty := by
  induction A, q using Set.Finite.induction_on with
  | empty => simpa
  | @insert y B _ f ih =>
    by_cases n : y ∈ W \ B
    · obtain ⟨V, -, w, -, g⟩ := exists_connected_punctured_nhds (o.sdiff f.isClosed) n
      exact g.nonempty.mono fun z p => ⟨(w p.1).1, fun i => i.elim p.2 (w p.1).2⟩
    exact ih.mono fun z p => ⟨p.1, fun i => i.elim (fun (e : z = y) => n (e ▸ p)) p.2⟩

private lemma exists_move_into {E D : Set S.X} (o : IsOpen W) (c : IsPreconnected W) (a : IsOpen D)
    (p : E ⊆ D) (q : IsClosed E) ⦃x : S.X⦄ (u : x ∈ W) (n : (D∩W).Nonempty) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (W \ E) ∧ m.f x ∈ D := by
  let f : W → Prop := fun x => ∃ m : PositiveDiffeomorph S, m.IsotopicIn (W \ E) ∧ m.f x ∈ D
  suffices h : IsLocallyConstant f by
    let := Subtype.preconnectedSpace c; obtain ⟨y, t, v⟩ := n
    change f ⟨x, u⟩; rw [h.apply_eq_of_preconnectedSpace _ ⟨y, v⟩]
    exact ⟨PositiveDiffeomorph.refl S, PositiveDiffeomorph.isotopicIn_refl, t⟩
  have g : IsOpen (W \ E) := o.sdiff q
  rw [IsLocallyConstant.iff_eventually_eq]; intro z
  by_cases h : z.val ∈ D
  · filter_upwards [continuous_subtype_val.continuousAt.eventually (a.eventually_mem h)] with y v
    exact propext (iff_of_true ⟨_, PositiveDiffeomorph.isotopicIn_refl, v⟩
        ⟨_, PositiveDiffeomorph.isotopicIn_refl, h⟩)
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_exists_move g ⟨z.prop, fun i => h (p i)⟩)] with y v
  obtain ⟨m, w, s⟩ := v; apply propext; constructor
  · rintro ⟨l, b, k⟩; exact ⟨_, w.trans b, (show l.f (m.f z) ∈ _ by rw [s]; exact k)⟩
  rintro ⟨l, b, k⟩; exact ⟨_, w.symm.trans b, (show l.f (m.f.symm y) ∈ _ by
    rw [←s, Diffeomorph.symm_apply_apply]; exact k)⟩

theorem exists_move_finite_into {E D K : Set S.X} (o : IsOpen W) (c : IsPreconnected W)
    (a : IsOpen D)
    (p : E ⊆ D) (q : IsClosed E) (u : K ⊆ W) (h : K.Finite) (n : (D∩W).Nonempty) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (W \ E) ∧ MapsTo m.f K D := by
  induction K, h using Set.Finite.induction_on with
  | empty => exact ⟨_,PositiveDiffeomorph.isotopicIn_refl,fun _=>False.elim⟩
  | @insert x B _ v ih =>
    obtain ⟨m, s, t⟩ := ih ((subset_insert _ _).trans u)
    obtain ⟨g, r, e⟩ := exists_move_into o c a (union_subset p (mapsTo_iff_image_subset.mp t))
      (q.union (v.image _).isClosed)
      (s.within.mapsTo sdiff_subset (u (mem_insert ..))) n
    refine ⟨_, s.trans (r.mono (sdiff_subset_sdiff_right subset_union_left)), ?_⟩
    intro y h; rcases h with rfl|w
    · exact e
    rw [PositiveDiffeomorph.trans_apply, r.within.apply (x := m.f y)
        (fun e => e.2 (Or.inr (mem_image_of_mem _ w)))]
    exact t w

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open Fragmentation
variable {S : Ambient} {ι : Type*}

inductive Fragmented (D : Set S.X) (U : ι→Set S.X) : Set S.X→PositiveDiffeomorph S→Prop
  | refl {A} (start:A⊆D) : Fragmented D U A (PositiveDiffeomorph.refl S)
  | step {A} {m:PositiveDiffeomorph S} (start:A⊆D) (stop:MapsTo m.f A D)
      (small : m.IsotopicIn D ∨ ∃ i, m.IsotopicIn (U i)) :
      Fragmented D U A m
  | join {A} {m n} : Fragmented D U A m → Fragmented D U (m.f '' A) n → Fragmented D U A (m.trans n)

namespace Fragmented
variable {m : PositiveDiffeomorph S} {P D A B E W : Set S.X} {U : ι→Set S.X}

lemma mono (h : Fragmented D U A m) (i : B ⊆ A) : Fragmented D U B m := by
  induction h generalizing B with
  | refl d => exact Fragmented.refl (i.trans d)
  | step d g x => exact step (i.trans d) (g.mono i Subset.rfl) x
  | join _ _ a b => exact join (a i) (b (image_mono i))

lemma mapsTo (h : Fragmented D U A m) : MapsTo m.f A D := by
  induction h with
  | refl d => exact d
  | step _ g _ => exact g
  | join _ _ _ b => exact fun _ x=>b (mem_image_of_mem _ x)

lemma subset (h : Fragmented D U A m) : A ⊆ D := by
  induction h with
  | refl d => exact d
  | step d _ _ => exact d
  | join _ _ a _ => exact a

end Fragmented
variable {m n : PositiveDiffeomorph S} {K D A B E W : Set S.X}

def centers (l : List (Slot S)) : Set S.X := (fun (s:Slot S)=>s.port.center S.orientation) '' {x|x∈l}

lemma finite_centers (l : List (Slot S)) : (centers l).Finite := l.finite_toSet.image _

lemma centers_subset_bodies (l : List (Slot S)) : centers l ⊆ bodies l := by
  rintro _ ⟨s, h, rfl⟩
  exact (mem_bodies _).mpr ⟨_, h, s.port.center_body⟩

lemma exists_shrink {l : List (Slot S)} (i : l.Pairwise Slot.Apart)
    (k : IsOpen K) (p : bodies l ⊆ K) (o : IsOpen D) (d : centers l ⊆ D) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn K ∧ m.f '' bodies l ⊆ D := by
  obtain ⟨γ, z, v, -, t⟩ := compress_slots _ k.isClosed_compl (disjoint_compl_left.mono_right p)
    i (fun s h => o.mem_nhds (d ⟨s, h, rfl⟩))
  refine ⟨_, SmoothFamily.isotopicIn z v, ?_⟩
  rintro _ ⟨x, h, rfl⟩
  obtain ⟨s, a, u⟩ := (mem_bodies _).mp h
  exact t s a u

theorem exists_move_slots_into {l : List (Slot S)} (i : l.Pairwise Slot.Apart) (k : IsOpen K)
    (p : IsPreconnected K)
    (c : bodies l ⊆ K) (o : IsOpen D) (d : (D∩K).Nonempty) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn K ∧ m.f '' bodies l ⊆ D := by
  obtain ⟨m, s, e⟩ := exists_move_finite_into k p o (empty_subset D) isClosed_empty
    ((centers_subset_bodies l).trans c) (finite_centers _) d
  obtain ⟨n, u, h⟩ := exists_shrink i k c (o.preimage m.f.continuous) e
  exact ⟨_, u.trans (s.mono sdiff_subset), fun _ ⟨y, q, r⟩ => r ▸ (h (mem_image_of_mem _ q) :
    (n.trans m).f y ∈ D)⟩

def conjugateMove (m n : PositiveDiffeomorph S) := (m.symm.trans n).trans m

lemma compactlyIsotopic_conjugate (v : n.IsotopicIn (m.f ⁻¹' D)) :
    (conjugateMove m n).IsotopicIn D := by
  obtain ⟨γ, h, g, t⟩ := exists_supported_isotopy v
  let ζ := ((SmoothFamily.still m.symm).trans γ).trans (.still m)
  have e : ζ.step 1=conjugateMove m n := by unfold ζ SmoothFamily.trans; dsimp only; rw [g]; rfl
  rw [←e]
  refine SmoothFamily.isotopicIn ?_ ?_
  · unfold ζ SmoothFamily.trans SmoothFamily.still; dsimp only; rw [h]; simp
  intro x q
  have u : m.f.symm x∉m.f ⁻¹' D := by simpa
  filter_upwards [(m.f.symm.continuous.tendsto x).eventually (t _ u)] with y l z
  exact (congrArg m.f (l z)).trans (Diffeomorph.apply_symm_apply ..)

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region
open DiskReading CoreLoop BallSplitting
open CoreLoop.ClosedEvaluation BallSplitting.Substitution
variable {S : Ambient}

variable {E W K : Set S.X} {D U : GlobalRadialChart S}

lemma exists_chart_subset (o : IsOpen W) (n : W.Nonempty) :
    ∃ D : GlobalRadialChart S, D.region ⊆ W := by
  obtain ⟨x, l⟩ := n
  let c := ofChartAt AmbientSpace S.X x
  have u : x ∈ c.source := mem_ofChartAt_source ..
  have v : c.symm (c x) ∈ W := (c.symm_apply_apply u).symm ▸ l
  obtain ⟨r, p, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds (c.mem_target u))
    ((c.symm.continuousAt (c.mem_target u)) (o.mem_nhds v)))
  let a := AngularChart.ballChart (c x) r p
  have d := AngularChart.ballChart_source (c x) r p
  have t := AngularChart.ballChart_target (c x) r p
  let f := a.trans c.symm
  have A : f.source = univ := eq_univ_of_forall fun y =>
    have z : y ∈ a.source := d ▸ trivial
    ⟨z, (h (t ▸ a.mem_target z)).1⟩
  obtain ⟨b, y⟩ := exists_negative_det AmbientSpace
  obtain ⟨g, k, z, e⟩ := S.orientation.exists_positive_chart f.symm A b y

  refine ⟨⟨g.symm, z.trans A, by rw [free_fullPiece]; exact subset_univ _, S.orientation.preservesOrientation_symm e⟩, ?_⟩
  change g.source ⊆ W
  rw [k]
  intro x m; rw [← f.apply_symm_apply m]
  exact (h (t ▸ a.mem_target (d.symm ▸ trivial))).2

lemma GlobalRadialChart.exists_chart_preimage (m : PositiveDiffeomorph S)
    (V : GlobalRadialChart S) :
    ∃ U : GlobalRadialChart S, U.region = m.f ⁻¹' V.region := by

  refine ⟨⟨V.chart.trans m.symm.chart, eq_univ_of_forall fun _ => ⟨show _ ∈
          V.chart.source from V.source_eq.symm ▸ trivial, trivial⟩,
    free_fullPiece S |>.symm ▸ subset_univ _, ℬ.preservesOrientation_comp V.preserves_orientation m.symm.2⟩, ?_⟩
  ext x; exact and_iff_right trivial

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region
open DiskReading CoreLoop BallSplitting
open CoreLoop.ClosedEvaluation BallSplitting.Substitution
variable {S : Ambient}

namespace EnclosingCut

variable {F G : BallIsotopy.ClosedFilling S} {f : EmbeddedBall S.orientation} {L : FramedLink}
    (v : EnclosingCut F f L)

abbrev filling : DiskReading.Filling S.ballData L := v.innerFilling.list

abbrev evaluation : Fiber S.ballData L := (filling v).evaluation

include v in
lemma slots_subset_interior {s} (i : s ∈ F.slots) : s.port.body ⊆ f.inside :=
  ball_subset_interior v.inside_subset i

lemma frame_inside {x} (h : x ∈ closedDisk 4) :
    (filling v).sheet.frame x = (F.frame (f.chart x)).comp (f.chart.tangent x) :=
  (SheetGluing.inside (C := disk 4) (D := closedDisk 4) Metric.isOpen_ball
      Metric.isClosed_closedBall Metric.ball_subset_closedBall
      v.pull_matches_cone h).self_of_nhds.trans (F.sheet.pushforward_frame f.chart.symm (f.disk_subset_source h))

lemma frame_outside {x} (h : x ∉ disk 4) :
    (filling v).sheet.frame x = L.cone.frame x := ((filling v).valid.outerCollar _ h).self_of_nhds

lemma mem_holes_iff {x} (h : x ∈ closedDisk 4) :
    x ∈ slotInteriors (filling v).holes ↔ f.chart x ∈ holes F.slots :=
  v.beyond_hole h

open Classical in
noncomputable def pullBall (f g : EmbeddedBall S.orientation) : EmbeddedBall ℬ :=
  if e : g.body ⊆ f.inside then g.place f.chart.symm
    ((Manifold.ChartOrientation.standard AmbientSpace).preservesOrientation_symm
      f.preserves_orientation)
      (e.trans (f.inside_sub.trans f.body_sub_target)) else roundPort 0

lemma pullBall_eq {g} (i : g.body ⊆ f.inside) : pullBall f g =
    g.place f.chart.symm ((Manifold.ChartOrientation.standard
          AmbientSpace).preservesOrientation_symm f.preserves_orientation)
      (i.trans (f.inside_sub.trans f.body_sub_target)) :=
  dite_eq_left i

def pullSlot (f : EmbeddedBall S.orientation) (s : SeparatingCut.Slot S) :
    DiskReading.Slot S.ballData :=
  ⟨pullBall f s.port, s.link, s.deg, s.label⟩

lemma holes_eq_map :
    (filling v).holes = F.slots.map (pullSlot f) := by
  change List.ofFn v.innerSlot = _
  conv => rhs; rw [← List.ofFn_get F.slots, List.map_ofFn]
  congr 1
  funext i; rw [Function.comp_apply, pullSlot, pullBall_eq (v.slots_subset_interior (List.get_mem ..))]; rfl

lemma sheet_eq {w : EnclosingCut G f L} (e : F.sheet = G.sheet) :
    (filling v).sheet = (filling w).sheet := by
  apply FramedSubmanifold.ext_frame; funext x
  by_cases i : x ∈ disk 4
  · rw [v.frame_inside (Metric.ball_subset_closedBall i), w.frame_inside
        (Metric.ball_subset_closedBall i)]
    unfold Filling.frame; rw[e]
  rw [v.frame_outside i, w.frame_outside i]

end EnclosingCut

end

end OAI.Geometry.Skein.BallIsotopy

namespace OAI.Geometry.Skein.BallIsotopy

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

noncomputable section

open ExoticSphere.ParallelCore Sector Sector.Region
open DiskReading CoreLoop BallSplitting
open CoreLoop.ClosedEvaluation BallSplitting.Substitution
variable {S : Ambient}

namespace EnclosingCut
variable {f : EmbeddedBall S.orientation} {L : FramedLink} {F G E : BallIsotopy.ClosedFilling S}
    (p : EvaluationLaws S.ballData)

include p

lemma evaluation_linear (x : EnclosingCut F f L) (y : EnclosingCut G f L) (z : EnclosingCut E f L)
    {a b : ℂ} (v : Filling.LinearCombination a b F G E) :
    x.evaluation = a • y.evaluation + b • z.evaluation := by
  apply p.linear; refine
    ⟨v.prefixSlots.map (pullSlot f), v.suffixSlots.map (pullSlot f), pullBall f v.port, v.link, v.deg, v.x, v.y, ?_, ?_, ?_,
       x.sheet_eq (FramedSubmanifold.ext_frame _ _ (funext fun _ => v.left_frame (carrier_fullPiece S |>.symm ▸ trivial))),
       x.sheet_eq (FramedSubmanifold.ext_frame _ _ (funext fun _ => v.right_frame (carrier_fullPiece S |>.symm ▸ trivial)))⟩
  exacts [by rw [x.holes_eq_map,v.combined_slots,List.map_append,List.map_cons];rfl,
    by rw [y.holes_eq_map,v.left_slots,List.map_append,List.map_cons];rfl,
    by rw [z.holes_eq_map,v.right_slots,List.map_append,List.map_cons];rfl]

lemma evaluation_swap (x : EnclosingCut F f L) (y : EnclosingCut G f L) (v : F.Swap G) :
    x.evaluation = v.sign • y.evaluation := by
  refine p.exchange ?_ (x.sheet_eq (FramedSubmanifold.ext_frame _ _ (funext fun _ => v.frame_eq
          (carrier_fullPiece S |>.symm ▸ trivial))))
  rw [x.holes_eq_map, y.holes_eq_map, v.slots_eq, v.slots_swapped]; simp only [List.map_append, List.map_cons]
  exact SignedPerm.swap ..

omit p

private lemma pullSlot_reparam (f : EmbeddedBall S.orientation) (l k : List (SeparatingCut.Slot S))
    (i : bodies l ⊆ f.inside)
    (q : List.Forall₂ SeparatingCut.Slot.Reparam l k) :
    List.Forall₂ DiskReading.Slot.Reparam (l.map (pullSlot f)) (k.map (pullSlot f)) := by
  induction q with
  | nil => exact .nil
  | @cons s t ss tt r _ ih =>
    rw [bodies_cons, union_subset_iff] at i
    refine List.Forall₂.cons ?_ (ih i.2)
    obtain ⟨g, h, v⟩ := r
    refine ⟨g, ?_, ?_⟩
    · change EmbeddedBall.Reparametrization (pullBall f s.port) (pullBall f t.port) _
      rw [pullBall_eq i.1, pullBall_eq (h.body ▸ i.1)]; exact h.place ..
    exact congrArg (pullSlot f) v

include p in
lemma evaluation_reparam (x : EnclosingCut F f L) (y : EnclosingCut G f L)
    (v : F.Reparametrization G) :
    x.evaluation = y.evaluation := by
  apply p.reparam; refine ⟨?_, fun z t => ?_⟩
  · rw [x.holes_eq_map, y.holes_eq_map]
    exact pullSlot_reparam _ _ _ x.inside_subset v.slots
  by_cases i : z ∈ disk 4; swap
  · rw [x.frame_outside i, y.frame_outside i]
  have u := Metric.ball_subset_closedBall i
  rw [x.frame_inside u, y.frame_inside u, v.frame ⟨carrier_fullPiece S |>.symm ▸ trivial,
    mt (x.mem_holes_iff u).mpr t⟩]

private def insertion (P : SeparatingCut.Substitution S) :
    DiskReading.IndexedFilling S.ballData P.output :=
  ⟨_, P.input, P.deg, P.ball, P.labels⟩

private lemma children_insertion (P : SeparatingCut.Substitution S) (i : P.port.body ⊆ f.inside) :
    List.Forall₂ Slot.Same ((insertion P).children (pullBall f P.port))
      (P.children.map (pullSlot f)) := by
  unfold Substitution.children; rw [List.map_ofFn]
  refine List.forall₂_iff_get.mpr ⟨by simp [IndexedFilling.children, insertion], ?_⟩
  have d (k : Fin P.count) :
      ((insertion P).child (pullBall f P.port) k).Same (pullSlot f (P.child k)) := by
    refine ⟨rfl, ?_⟩
    dsimp only [pullSlot, IndexedFilling.child, Slot.rechart]
    rw [pullBall_eq i, pullBall_eq ((P.nests k).trans (P.port.inside_sub.trans i))]
    exact fun _ _ => EventuallyEq.rfl
  intro j p v
  simpa [insertion, IndexedFilling.children] using d
    ⟨j, by simpa [IndexedFilling.children, insertion] using p⟩

include p in
lemma evaluation_fill (x : EnclosingCut F f L) (y : EnclosingCut G f L) (v : F.Substitution G) :
    x.evaluation = y.evaluation := by
  have i : v.substitution.port.body ⊆ f.inside :=
    x.slots_subset_interior (show v.substitution.parent ∈ F.slots by rw [v.parent_slots]; simp)
  have j := i.trans (f.inside_sub.trans f.body_sub_target)
  apply p.substitute
  refine ⟨_, insertion v.substitution, pullBall f v.substitution.port,
      v.prefixSlots.map (pullSlot f), v.suffixSlots.map (pullSlot f), ?_, ?_, ?_, ?_⟩
  · rw [x.holes_eq_map, v.parent_slots, List.map_append, List.map_cons]; rfl
  · rw [y.holes_eq_map, v.child_slots, List.map_append, List.map_append]; exact List.rel_append (List.forall₂_refl _)
      (List.rel_append (children_insertion _ i) (List.forall₂_refl _))
  · erw [pullBall_eq i, EmbeddedBall.place_inside]
    intro z t
    by_cases k : z ∈ disk 4; swap
    · rw [x.frame_outside k, y.frame_outside k]
    have w := Metric.ball_subset_closedBall k
    rw [x.frame_inside w, y.frame_inside w, v.away (x := f.chart z)
        ⟨carrier_fullPiece S |>.symm ▸ trivial, fun u => t ⟨_, u, f.chart.symm_apply_apply (f.disk_subset_source w)⟩⟩]
  · erw [pullBall_eq i, EmbeddedBall.place_inside]
    rintro z ⟨a, u, e⟩
    have k := v.substitution.port.inside_sub u
    have h : z ∈ disk 4 := by
      obtain ⟨b, w, g⟩ := i k
      rw [←e, ←g, f.chart.symm_apply_apply (f.disk_subset_source (Metric.ball_subset_closedBall w))]
      exact w
    have t : f.chart z = a := e ▸ f.chart.apply_symm_apply (j k)
    rw [y.frame_inside (Metric.ball_subset_closedBall h)]
    change (v.substitution.ball.surface.pushforward (v.substitution.port.chart.trans
          f.chart.symm)).frame _ = _
    rw [← FramedSubmanifold.pushforward_pushforward, FramedSubmanifold.pushforward_frame _ _
        (show z ∈ _ from e ▸ f.chart.mem_source (j k))]
    change (v.substitution.insert.frame (f.chart z)).comp _ = _
    rw [v.body (show f.chart z ∈ _ from t.symm ▸ u)];rfl

end EnclosingCut

end

end OAI.Geometry.Skein.BallIsotopy
