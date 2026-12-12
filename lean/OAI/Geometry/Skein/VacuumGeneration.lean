import OAI.Geometry.Skein.BallSplitting
import OAI.Geometry.Skein.Sector.MeridianSections

/-!
Under the splitting and vacuum axioms, the empty diagram spans the skein space of an angular window
with empty boundary data.
-/

/-! ## Actual meridian strip charts -/

namespace OAI.Geometry.Skein.BallSplitting

open scoped ContDiff _root_.Topology _root_.Manifold Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading SeparatingCut Substitution Sector Sector.Region Sector.Region.Filling
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc
open ProductCharts (prod)
namespace AngularChart
variable {S : Ambient} {A : Region S} (T : FramedTube S.X) {R : ℝ} (p : 0 < R) (h : R < 1)
    (U : Arc) (a : ℝ) {L : ℝ} (l : 0 < L) (u : L ≤ π)
    (D E : PhasedBoundaryLink R) (J : Set Circle)
section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def ballChart (x : X) (r : ℝ) (n : 0 < r) : Manifold.SmoothPartialEquiv X X X X where
  __ := (OpenPartialHomeomorph.univBall x r).toPartialEquiv
  open_source := (OpenPartialHomeomorph.univBall x r).open_source
  open_target := (OpenPartialHomeomorph.univBall x r).open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    rw [OpenPartialHomeomorph.univBall_target x n]; exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

@[simp] lemma ballChart_source (x : X) (r : ℝ) (n : 0 < r) : (ballChart x r n).source = univ :=
  OpenPartialHomeomorph.univBall_source x r

@[simp] lemma ballChart_target (x : X) (r : ℝ) (n : 0 < r) :
    (ballChart x r n).target = Metric.ball x r :=
  OpenPartialHomeomorph.univBall_target x n

@[simp] lemma ballChart_zero (x : X) (r : ℝ) (n : 0 < r) : ballChart x r n 0 = x :=
  OpenPartialHomeomorph.univBall_apply_zero x r

end

private lemma ball_eq_interval : Metric.ball U.mid ((U.hi-U.lo)/2) = U.interiorInterval := by
  ext p; simp only [Real.ball_eq_Ioo]; rw [show U.mid-(U.hi-U.lo)/2 = U.lo by unfold mid; ring, show U.mid+(U.hi-U.lo)/2 = U.hi by unfold mid; ring]

private def intervalChart : Manifold.SmoothPartialEquiv ℝ ℝ ℝ ℝ :=
  ballChart U.mid ((U.hi-U.lo)/2) (half_pos (sub_pos.mpr U.pos))

@[simp] lemma intervalChart_source : (intervalChart U).source = univ := ballChart_source ..

@[simp] lemma intervalChart_target : (intervalChart U).target = U.interiorInterval := by
  simp [intervalChart, ball_eq_interval]

include u in
lemma ball_step : Metric.ball a L ⊆ angleDomain a := by
  rw [Real.ball_eq_Ioo]; unfold angleDomain; apply Ioo_subset_Ioo <;> linarith

lemma range_eq_target {B C X Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [TopologicalSpace X] [ChartedSpace B X] [TopologicalSpace Y] [ChartedSpace C Y] (c : Manifold.SmoothPartialEquiv B C X Y) (v : c.source=univ) : range (↑(c.toPartialEquiv))=c.target := by rw [← image_univ,← v]; exact c.toPartialEquiv.image_source_eq_target

def circleArc (a : ℝ) (L : ℝ) := Circle.exp '' Metric.ball a L

def circleChart (_ : L ≤ π) := (ballChart a L l).trans (chart a)

@[simp] lemma circleChart_source : (circleChart a l u).source=univ := eq_univ_of_forall fun x => ⟨by simp,
  ball_step a u (ballChart_target a L l ▸ ((ballChart a L l).mem_target (x:=x) (by simp)))⟩

@[simp] lemma circleChart_target : (circleChart a l u).target = circleArc a L := by
  rw [← range_eq_target _ (circleChart_source ..)]; ext x; constructor
  · rintro ⟨y, rfl⟩; exact mem_image_of_mem _ (ballChart_target a L l ▸ ((ballChart a L l).mem_target (x := y) (by simp)))
  rintro ⟨y, p, rfl⟩; rw [← ballChart_target a L l, ← range_eq_target _ (by simp)] at p; obtain ⟨i, rfl⟩ := p; exact ⟨i, rfl⟩

@[simp] lemma circleChart_zero : circleChart a l u 0 = Circle.exp a := by
  change Circle.exp _ = _; simp

abbrev ProductModel := ℝ × ℝ × Euclidean 2

private noncomputable def productChart :=
  AxisChart.intoProduct (intervalChart U) (AxisChart.intoProduct (circleChart a l u)
      (ballChart (0 : Euclidean 2) R p))

@[simp] lemma productChart_source : (productChart p U a l u).source = univ := by
  change (intervalChart U).source ×ˢ ((circleChart a l u).source ×ˢ (ballChart (0 : Euclidean 2) R p).source) = _; simp

@[simp] lemma productChart_target :
    (productChart p U a l u).target = U.interiorInterval ×ˢ circleArc a L ×ˢ Metric.ball
      (0 : Euclidean 2) R := by
  change (intervalChart U).target ×ˢ ((circleChart a l u).target ×ˢ (ballChart (0 : Euclidean 2) R p).target) = _; simp

private def angularDomain (J : Set Circle) :=
  U.interiorInterval ×ˢ (J ×ˢ Metric.ball (0 : Euclidean 2) R)

def angularRegion := U.path T '' angularDomain (R := R) U J

def angle (x : S.X) : Circle := ((U.path T).symm x).2.1

lemma angle_apply (x : ℝ × OpenSolidTorus) (t : x ∈ (U.path T).source) :
    angle T U (U.path T x) = x.2.1 := by
  rw [angle, (U.path T).symm_apply_apply t]

include h
lemma angularDomain_subset : angularDomain (R := R) U J ⊆ (U.path T).source :=
  Set.prod_mono Ioo_subset_Icc_self
  (fun x k => openTube_subset_closedTube _ (show x ∈ openTube R from k.2))|>.trans
    (U.path_source T h)

lemma angularRegion_eq (w : U.interiorInterval ×ˢ openTube R ⊆ (U.path T).source :=
      (Set.prod_mono Ioo_subset_Icc_self (openTube_subset_closedTube R)).trans
      (U.path_source T h)) :
    angularRegion T (R := R) U J = (U.openSector T R)∩ angle T U ⁻¹' J := by
  unfold angularRegion; rw [AxisChart.floor_charts]; ext x; constructor
  · rintro ⟨p, i, rfl⟩; exact ⟨mem_image_of_mem _ ⟨i.1, i.2.2⟩, (show angle T U (U.path T p) ∈ J from (angle_apply T U p (angularDomain_subset T h U J i)).symm ▸ (show p.2.1 ∈ J from i.2.1))⟩
  rintro ⟨⟨p, i, rfl⟩, k⟩; exact ⟨p, ⟨i.1, (show p.2.1 ∈ J from angle_apply T U p (w i) ▸ k), i.2⟩, rfl⟩

def ambientChart (f : AmbientSpace ≃L[ℝ] ProductModel) :=
  ((ofLinearEquiv f).trans (productChart p U a l u)).trans (U.path T)

@[simp] lemma ambientChart_source (f) : (ambientChart T p U a l u f).source = univ :=
  eq_univ_of_forall fun x =>
    ⟨⟨trivial, by simp⟩, (angularDomain_subset T h U _) (show productChart p U a l u (f x) ∈
          _ from productChart_target p U a l u ▸ ((productChart p U a l u).mem_target (x := f x)
            (by simp)))⟩

@[simp] lemma ambientChart_target (f) :
    (ambientChart T p U a l u f).target = angularRegion T (R := R) U (circleArc a L) := by
  rw [← range_eq_target _ (ambientChart_source T p h ..)]; ext x; constructor
  · rintro ⟨x, rfl⟩; exact mem_image_of_mem (U.path T) (show productChart p U a l u (f x) ∈ U.interiorInterval ×ˢ (circleArc a L ×ˢ Metric.ball (0 : Euclidean 2) R) from productChart_target p U a l u ▸ ((productChart p U a l u).mem_target (x := f x) (by simp)))
  rintro ⟨x, k, rfl⟩
  obtain ⟨z, rfl⟩ :=
    (range_eq_target _ (productChart_source ..)).symm ▸ (show x ∈
        (productChart p U a l u).target from (productChart_target ..).symm ▸ k)
  obtain ⟨y, rfl⟩ := f.surjective z; exact ⟨y, rfl⟩

omit h in
def angularCoordinate (f : AmbientSpace ≃L[ℝ] ProductModel) :=
  (ContinuousLinearMap.fst ℝ ℝ (Euclidean 2)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Euclidean 2)).comp f.toContinuousLinearMap)

omit h in
lemma angularCoordinate_ne_zero (f) : angularCoordinate f ≠ 0 := fun k => by
  have h := DFunLike.congr_fun k (f.symm (0, 1, 0)); simp [angularCoordinate] at h

lemma ambientChart_mem_iff (f z) :
    ambientChart T p U a l u f z ∈ angularRegion T (R := R) U {Circle.exp a} ↔
      angularCoordinate f z = 0 := by
  rw [angularRegion_eq T h]
  have w : (ambientChart T p U a l u f z) ∈ angularRegion T (R := R) U (circleArc a L) :=
    ambientChart_target T p h U a l u f ▸ (ambientChart T p U a l u f).mem_target
      (ambientChart_source T p h U a l u f|>.symm ▸ Set.mem_univ z)
  rw [angularRegion_eq T h U] at w
  rw [mem_inter_iff, and_iff_right w.1]
  change angle T U (U.path T _) = _ ↔ _
  erw [angle_apply T U _ ((show z ∈ (ambientChart T p U a l u f).source from ambientChart_source T p
          h U a l u f|>.symm ▸ Set.mem_univ z).2)]
  change circleChart a l u (f z).2.1 = Circle.exp a ↔ _
  rw [← circleChart_zero a l u]; exact ⟨fun i => (circleChart a l u).injOn_source (by simp) (by simp) i, fun k => congrArg (fun x => circleChart a l u x) k⟩

omit h in
private lemma orient {c : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace S.X}
    (t : c.source = univ) :
    ∃ f : AmbientSpace ≃L[ℝ] AmbientSpace, ℬ.PreservesOrientation S.orientation
      ((ofLinearEquiv f).trans c) := by
  by_cases a : ∀ x ∈ c.target, S.orientation.positive c.symm x
  · use ContinuousLinearEquiv.refl ℝ AmbientSpace;
    refine ℬ.preservesOrientation_comp ?_ (S.orientation.preservesOrientation_symm
        (S.orientation.chart_preservesOrientation c.symm a))
    apply ℬ.chart_preservesOrientation; intro x hx; change 0 < (tangent _ _).det; rw [tangent_ofLinearEquiv]; change 0 < LinearMap.det (LinearMap.id : AmbientSpace →ₗ[ℝ] AmbientSpace); simp
  obtain ⟨d, b⟩ := exists_negative_det AmbientSpace
  push Not at a; obtain ⟨x, s, w⟩ := a
  have r : c '' univ = c.target := by rw [image_univ, range_eq_target _ t]
  have i : IsPreconnected c.target :=
    r ▸ isPreconnected_univ.image c (show ContinuousOn _ _ from c.continuousOn.mono (t.ge))
  use d.symm; exact S.orientation.preservesOrientation_symm (S.orientation.chart_preservesOrientation (c.symm.trans (ofLinearEquiv d)) (fun y q => (S.orientation.positive_trans_negative_det_iff c.symm y q.1 d b).mpr fun p => w ((S.orientation.positive_iff_of_isPreconnected i c.symm Subset.rfl q.1 s).mp p)))

private lemma exists_positive_chart :
    ∃ f, ℬ.PreservesOrientation S.orientation (ambientChart T p U a l u f) := by
  let f : AmbientSpace ≃L[ℝ] ProductModel :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [AmbientSpace, ProductModel, Euclidean])
  obtain ⟨d, e⟩ := orient (ambientChart_source T p h U a l u f)
  use d.trans f
  intro b x hx hy
  exact (ℬ.positive_congr (a := (ambientChart T p U a l u (d.trans f)).trans b)
      (b := ((ofLinearEquiv d).trans (ambientChart T p U a l u f)).trans b) ⟨hx, hy⟩
      ⟨⟨trivial, ambientChart_source T p h U a l u f|>.symm ▸ Set.mem_univ (d x)⟩, hy⟩
      (Eventually.of_forall fun _ => rfl)).trans (e b x ⟨trivial,
        ambientChart_source T p h U a l u f|>.symm ▸ Set.mem_univ (d x)⟩ hy)

include p l u

lemma exists_radialChart (v : A.freeRegion = U.openSector T R) :
    ∃ (t : RadialChart S A) (q : AmbientSpace →L[ℝ] ℝ), t.chart.target = angularRegion T (R := R) U
      (circleArc a L) ∧ q ≠ 0 ∧
      ∀ x, t.chart x ∈ angularRegion T (R := R) U {Circle.exp a} ↔ q x = 0 := by
  let f := (exists_positive_chart T p h U a l u).choose
  exact ⟨⟨ambientChart T p U a l u f, ambientChart_source T p h U a l u f, (by rw [v, ambientChart_target T p h, angularRegion_eq T h]; exact inter_subset_left), (exists_positive_chart T p h U a l u).choose_spec⟩, angularCoordinate f, ambientChart_target T p h U a l u f, angularCoordinate_ne_zero f, ambientChart_mem_iff T p h U a l u f⟩

end AngularChart

end

end OAI.Geometry.Skein.BallSplitting

namespace OAI.Geometry.Skein.BallSplitting

open scoped ContDiff _root_.Topology _root_.Manifold Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open DiskReading SeparatingCut Substitution Substitution.EmptyBoundary Sector Sector.Region
  Sector.Region.Filling
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc AngularChart
open scoped Sector.Meridian Sector.Meridian.Arc
variable {S : Ambient} {A : Region S} (T : FramedTube S.X) {R : ℝ} (p : 0 < R) (h : R < 1) (U : Arc)
    (v : A.freeRegion = U.openSector T R) (F : Region.Filling A)
namespace VacuumGeneration

private abbrev angularSlice (a : Circle) := angularRegion T (R := R) U {a}
include h
lemma continuousAt_angle {x} (w : x ∈ U.openSector T R) : ContinuousAt (angle T U) x := by
  rw [AxisChart.floor_charts] at w; obtain ⟨i, w, rfl⟩ := w
  exact ((U.path T).symm.continuousAt ((U.path T).mem_target (U.path_source T h
          ⟨Ioo_subset_Icc_self w.1, openTube_subset_closedTube _ w.2⟩))).snd.fst

omit h in
lemma compl_subset_circleArc (t : ℝ) :
    ({Circle.exp t}ᶜ : Set Circle) ⊆ AngularChart.circleArc (t-π) π := by

  let z := t-π
  rw [AngularChart.circleArc, Real.ball_eq_Ioo]; intro x s
  obtain ⟨u, h, g⟩ := Circle.surjOn_exp_neg_pi_pi (show x/Circle.exp z ∈ univ from trivial)
  have i : Circle.exp (u+z)=x := by rw [Circle.exp_add,g,div_mul_cancel]
  refine ⟨u+z, ⟨?_, ?_⟩, i⟩; change z-_ < _; linarith [h.1]
  refine lt_of_le_of_ne ?_ ?_
  · change _ ≤ z+_; linarith [h.2]
  intro e; have a : u+z=t := by unfold z at *; linarith [e];
  exact s (i.symm.trans (congrArg Circle.exp a))

variable (W : SplitFillingsSpan S.ballData)
include p v W
lemma mem_avoidanceSpan_of_disjoint (t : ℝ) (q : Disjoint (SeparatingCut.bodies F.slots)
      (angularSlice (R := R) T U (Circle.exp t))) (w : EmptyBoundary A) :
    F.cls ∈ avoidanceSpan (angularSlice (R := R) T U (Circle.exp t)) := by
  let c := angle T U; let a := Circle.exp t; let V := c '' SeparatingCut.bodies F.slots
  have i : IsCompact V :=
    (bodies_compact F.slots).image_of_continuousOn (fun x p => (continuousAt_angle T h U
          (v ▸ F.bodies p)).continuousWithinAt)
  have j : a ∈ Vᶜ := by
    rw [angularSlice, angularRegion_eq T h U] at q; rintro ⟨y, p, g⟩; exact Set.disjoint_left.mp q p ⟨v ▸ F.bodies p, g⟩
  obtain ⟨r, n, b⟩ :=
    Metric.mem_nhds_iff.mp (Circle.exp.continuous.continuousAt.eventually
        (i.isClosed.isOpen_compl.mem_nhds j) :
    Circle.exp ⁻¹' Vᶜ ∈ 𝓝 t)
  let U' := angularRegion T (R := R) U (circleArc t (min r π)); let P := angularSlice (R := R) T U a
  have k := lt_min n Real.pi_pos; have L : P ⊆ U' := by
    unfold P angularSlice U'; rw [angularRegion_eq T h, angularRegion_eq T h]; exact inter_subset_inter Subset.rfl (preimage_mono (singleton_subset_iff.mpr (mem_image_of_mem _ (Metric.mem_ball_self k))))
  have Z : Disjoint U' (SeparatingCut.bodies F.slots) := by
    unfold U'; rw [angularRegion_eq T h]; refine Set.disjoint_left.mpr (fun x s f => ?_); obtain ⟨y, p, g⟩ := (show c x ∈ circleArc t (min r π) from s.2)
    exact b (Metric.ball_subset_ball (min_le_left ..) p) (g.symm ▸ mem_image_of_mem _ f)
  obtain ⟨s, f, y, g, d⟩ := exists_radialChart T p h U t k (min_le_right r π) v
  have cty (K : Set S.X) (l : IsCompact K) (i : K ⊆ A.freeRegion) : IsCompact (K ∩ P) := by
    have g : IsClosed (K ∩ c ⁻¹' {a}) :=
      ContinuousOn.preimage_isClosed_of_isClosed (fun x h' => (continuousAt_angle T h U
            (v ▸ i h')).continuousWithinAt) l.isClosed isClosed_singleton
    unfold P angularSlice; rw [angularRegion_eq T h, ← inter_assoc, inter_eq_left.mpr (show K ⊆ U.openSector T R from v ▸ i)]; exact g.isCompact
  obtain ⟨y', e⟩ :=
    s.enclose (show totalSupport F∩ P ⊆ _ from inter_subset_right.trans (L.trans y.ge))
      (cty _ (totalSupport_compact F) (totalSupport_subset_free w F))
  exact s.exists_cut_avoiding F f d (Set.disjoint_left.mpr fun x z k => z.2 (e ⟨z.1, k⟩)) (Z.mono_left (by rw [s.body]; rintro _ ⟨x, k, rfl⟩; exact (show s.chart.target = U' from y) ▸ (show _ from s.chart.mem_target (x := x) (by simp [s.source_eq])))) (lt_add_one y') g q W

variable (G : S.ballData.VacuumAxioms) (w : EmptyBoundary A)

omit W in
include G w in
lemma avoidanceSpan_le_vacuum_span (t : ℝ) :
    avoidanceSpan (A := A) (angularSlice (R := R) T U (Circle.exp t)) ≤ Submodule.span ℂ
      {w.vacuum.cls} := by
  obtain ⟨s, f, y, -, -⟩ := exists_radialChart T p h U (t-π) Real.pi_pos le_rfl v
  apply Submodule.span_le.mpr; rintro _ ⟨F, p, rfl⟩
  obtain ⟨x, i⟩ := s.enclose (show totalSupport F ⊆ _ from fun x k => by
    have m : x ∈ U.openSector T R := v ▸ w.totalSupport_subset_free F k
    rw [y, angularRegion_eq T h]; refine ⟨m, compl_subset_circleArc t (fun p' => ?_)⟩
    apply Set.disjoint_left.mp p k
    unfold angularSlice; rw [angularRegion_eq T h]; exact ⟨m, p'⟩) (totalSupport_compact F)
  exact w.mem_vacuum_span_of_enclosed G (s.ball_subset x) i

omit p W in
lemma exists_isotopy_off_slice :
    ∃ (m : PositiveDiffeomorph S) (e : m.IsotopicIn A.freeRegion) (t : ℝ),
      Disjoint (SeparatingCut.bodies (F.push m e.within).slots) (angularSlice (R := R) T U
        (Circle.exp t)) := by
  -- Avoid poles first then compress.
  let M := (fun s : SeparatingCut.Slot S=> angle T U (s.port.center S.orientation)) '' {s : SeparatingCut.Slot S| s∈ F.slots}
  have k : M.Finite := F.slots.finite_toSet.image _
  have v' := (Ioo_infinite U.pos).image (U.injOn_exp.mono Ioo_subset_Icc_self)
  obtain ⟨_, ⟨r, i, rfl⟩, z⟩ := not_subset.mp (show ¬ U.openArc ⊆ M from fun p => v' (k.subset p))
  let Y := angularSlice (R := R) T U (Circle.exp r)
  have Q (s) (j : s ∈ F.slots) : Yᶜ ∈ 𝓝 (s.port.center S.orientation) := by
    have u := (continuousAt_angle T h U (v ▸ F.slots_in j (s.port.center_body _))).eventually
      ((isClosed_singleton (x := Circle.exp r)).isOpen_compl.mem_nhds
        (show angle T U (s.port.center S.orientation) ∈ {Circle.exp r}ᶜ from fun p => z ⟨s, j, p⟩))
    filter_upwards [u] with y m; rintro d; unfold Y VacuumGeneration.angularSlice at d; rw [angularRegion_eq T h] at d; exact m d.2
  obtain ⟨δ, Z, L, Q, E⟩ :=
    compress_slots _ A.freeRegion_open.isClosed_compl (disjoint_compl_left.mono_right F.bodies)
      F.apart Q
  use δ.step 1, (show δ.Inside A.freeRegion from L).isotopicIn Z, r
  rw [Filling.push_slots, push_bodies, Set.disjoint_left]; rintro _ ⟨x, k, rfl⟩; obtain ⟨s, u, j⟩ := (mem_bodies _).1 k; exact E s u j

include G
lemma mem_vacuum_span : F.cls ∈ Submodule.span ℂ {w.vacuum.cls} := by
  obtain ⟨m, e, t, k⟩ := exists_isotopy_off_slice T h U v F
  rw [respects.move F m e]; apply avoidanceSpan_le_vacuum_span T p h U v G w t; exact mem_avoidanceSpan_of_disjoint T p h U v _ W t k w

lemma span_vacuum_eq_top : Submodule.span ℂ {w.vacuum.cls}=⊤ := by
  apply top_le_iff.mp; intro x hx
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f t i j => rw [map_add]; exact Submodule.add_mem _ (i (Submodule.mem_top)) (j Submodule.mem_top)
  | single x c => rw [show Finsupp.single x c=c • x.letter from ?_,map_smul]; exact Submodule.smul_mem _ _ (mem_vacuum_span T p h U v x W G w); simp [letter]

end VacuumGeneration

end

end OAI.Geometry.Skein.BallSplitting

namespace OAI.Geometry.Skein.Sector.Region

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut SeparatingCut.PuncturedDisk OAI.Topology.LocalSections SeparatingCut.Phases
  Filling
variable {S : Ambient} {X : Region S}
namespace PhaseLift

variable {F G T : Region.Filling X} {P R : Set S.X} {x : S.X} {b c : S.X → Circle}

-- Frame agreement on the smaller ground.
private lemma safe_interior (F : Region.Filling X) {x} (p : x ∈ F.puncturedRegion)
    (r : x ∈ X.freeRegion) (k : x ∈ F.sheet.support) :
    NormalCompatibleAt F.sheet F.puncturedRegion x := by
  by_cases v : x ∈ SeparatingCut.bodies F.slots
  · obtain ⟨t, g, s⟩ := (mem_bodies _).mp v
    have d : x ∈ t.port.boundary :=
      (t.port.body_eq ▸ s : x ∈ t.port.inside∪t.port.boundary).resolve_left fun w => p.2
        ((mem_holes _).mpr ⟨t, g, w⟩)
    have h := t.radial_product (F.matchSlots t g) d
    apply h.normalCompatibleAt p k (1 ≤ Real.exp ·)
    filter_upwards [X.freeRegion_open.mem_nhds r, holes_near_body F.apart g s,
        t.portTube.open_target.mem_nhds h.located] with y i g j
    exact Iff.trans ⟨fun v k => v.2 (g.mpr k), fun v => ⟨X.freeRegion_subset i, mt g.mp v⟩⟩
      (t.not_inside j)
  apply normalCompatibleAt_interior k
  exact inter_mem (mem_of_superset (X.freeRegion_open.mem_nhds r) X.freeRegion_subset)
    (mem_of_superset ((bodies_closed _).isOpen_compl.mem_nhds v) (compl_subset_compl.mpr (holes_subset _)))

private lemma phaseAt_congr {p q : FramedSubmanifold AmbientSpace S.X 2}
    (e : p.frame=ᶠ[𝓝 x] q.frame) :
    PhaseAt p P b x → PhaseAt q P b x := by
  have m {x} (e : p.frame x=q.frame x) : x∈p.support ↔ x∈q.support := by rw [← p.frame_ne,e,q.frame_ne]
  intro r; refine ⟨fun k => r.off (mt (m e.self_of_nhds).mp k), fun u n h => r.on_sheet ((m e.self_of_nhds).mpr u) ?_⟩
  refine ⟨h.smooth, h.tangent.trans e.self_of_nhds.symm, ?_⟩
  filter_upwards [h.vanish, e.filter_mono nhdsWithin_le_nhds] with y i n
  exact i ∘ (m n).mp

lemma phaseOn_iff (e : EqOn F.frame G.frame F.puncturedRegion) :
    PhaseOn F.sheet F.puncturedRegion b ↔ PhaseOn G.sheet F.puncturedRegion b := by
  have t :
      ∀ (x) (p : x ∈ F.puncturedRegion), PhaseAt F.sheet F.puncturedRegion b x ↔
        PhaseAt G.sheet F.puncturedRegion b x := by
    intro x p
    by_cases i : x ∈ X.freeRegion; swap
    · have a : x ∈ X.edge := ⟨p.1, i⟩
      have b := (F.collar x a).trans (G.collar x a).symm; exact ⟨phaseAt_congr b, phaseAt_congr b.symm⟩
    have w : x∈ F.sheet.support ↔ x∈G.sheet.support := by rw [← FramedSubmanifold.frame_ne,← FramedSubmanifold.frame_ne]; change F.frame x ≠ 0 ↔ G.frame x ≠ 0; rw [e p]
    by_cases k : x ∈ F.sheet.support; swap
    · exact ⟨fun i => .bare (mt w.mpr k) (i.off k), fun i => .bare k (i.off (mt w.mpr k))⟩
    obtain ⟨n, g⟩ := some_normal k
    obtain ⟨m, j⟩ := some_normal (w.mp k)
    have a :=
      safe_interior F p i k (g.mono (subset_univ _)) ((j.mono (subset_univ _)).change p e.symm)
    refine ⟨fun i => .carried (w.mp k) j ?_, fun i => .carried k g ?_⟩
    · have u := (i.on_sheet k g).mul a; rwa [div_mul_div_cancel] at u
    have u := (i.on_sheet (w.mp k) j).div' a
    rwa [div_div_div_cancel_right] at u
  exact ⟨fun r _ x => (t _ x).mp (r x), fun r _ x => (t _ x).mpr (r x)⟩

def transportPhase (D : Region.PhasedFilling X) (F : Region.Filling X)
    (i : F.puncturedRegion ⊆ D.puncturedRegion) (t : EqOn F.frame D.frame F.puncturedRegion) :
    Region.PhasedFilling X where
  underlying := F
  phaseFn := D.phaseFn
  phase := (phaseOn_iff t).mpr (D.phase.mono i)
  boundary_eq := D.boundary_eq

namespace Lift
variable (r : F.Substitution G)
include r

abbrev parentPort := r.substitution.port

private def otherHoles := holes (r.prefixSlots++r.suffixSlots)

def puncturedBall := (parentPort r).body \ holes r.substitution.children

lemma closed_puncturedBall : IsClosed (puncturedBall r) :=
  (parentPort r).body_closed.sdiff (holes_open _)

private lemma disjoint_otherHoles : Disjoint (otherHoles r) r.substitution.port.body := by
  have e := (F.perm (r.substitution.parent :: (r.prefixSlots++r.suffixSlots)) (by rw [r.parent_slots]; exact List.perm_middle)).apart
  apply Set.disjoint_right.mpr; intro x k s; obtain ⟨p, s, m⟩ := (mem_holes _).mp s; exact Set.disjoint_left.mp ((List.pairwise_cons.mp e).1 _ s) k (p.port.inside_sub m)

private lemma holes_place : holes F.slots = (parentPort r).inside∪ otherHoles r := by
  rw [r.parent_slots, otherHoles, holes_append, holes_cons, holes_append, union_left_comm]; rfl

private lemma holes_substitution :
    holes G.slots = holes r.substitution.children ∪ otherHoles r := by
  rw [r.child_slots, otherHoles, holes_append, holes_append, holes_append, union_left_comm]

private lemma children_subset : holes r.substitution.children ⊆ (parentPort r).inside := by
  rw [Substitution.holes_eq]; exact image_mono r.substitution.voids_disk

private lemma parent_subset_freeRegion : (parentPort r).body ⊆ X.freeRegion :=
  F.slots_in (s := r.substitution.parent) (by rw [r.parent_slots]; simp)

lemma region_subset : F.puncturedRegion ⊆ G.puncturedRegion := by
  rw [puncturedRegion, puncturedRegion, holes_place r, holes_substitution r]; apply sdiff_subset_sdiff Subset.rfl; exact union_subset_union_left _ (children_subset r)

lemma frame_eqOn : EqOn F.frame G.frame F.puncturedRegion :=
  r.away.mono (show F.puncturedRegion ⊆ X.carrier \ (parentPort r).inside from fun _ k => ⟨k.1,
        fun x => k.2 ((holes_place r).symm ▸ (show _ ∈ (parentPort r).inside ∪
          otherHoles r from Or.inl x))⟩)

lemma region_union : G.puncturedRegion = F.puncturedRegion∪ puncturedBall r := by
  rw [puncturedRegion, puncturedRegion, holes_place r, holes_substitution r]
  ext x; constructor
  · intro i; by_cases q : x ∈ r.substitution.port.body
    · exact Or.inr ⟨q, mt Or.inl i.2⟩
    exact Or.inl ⟨i.1, fun k => k.elim (mt (fun x => r.substitution.port.inside_sub x) q)
        (mt Or.inr i.2)⟩
  rintro (i|w)
  · exact ⟨i.1, mt (fun k => k.elim (fun x => Or.inl (children_subset r x)) Or.inr) i.2⟩
  exact ⟨X.freeRegion_subset (parent_subset_freeRegion r w.1), fun i => w.2
      (i.resolve_right (Set.disjoint_right.mp (disjoint_otherHoles r) w.1))⟩

lemma inter_eq_rim : F.puncturedRegion∩ puncturedBall r = (parentPort r).boundary := by
  rw [puncturedRegion, holes_place r]; ext x
  constructor
  · intro i; exact ((parentPort r).body_eq ▸ i.2.1 : x ∈ (parentPort r).inside∪(parentPort r).boundary).resolve_left (mt Or.inl i.1.2)
  intro q; let u := (parentPort r).boundary_sub q; let v := Set.disjoint_right.mp (parentPort r).inside_disj_boundary q
  exact ⟨⟨X.freeRegion_subset (parent_subset_freeRegion r u),
        fun i => v (i.resolve_right (Set.disjoint_right.mp (disjoint_otherHoles r) u))⟩,
      ⟨u, mt (fun x => children_subset r x) v⟩⟩

private theorem splits_puncturedBall : CircleCocyclesSplit (puncturedBall r) :=
  (punctured_allTrivial (parentPort r).body_closed
    (port_retract r.substitution.port (closedDisk 4) Subset.rfl closed_disk_allTrivial)
    ((List.pairwise_append.mp (List.pairwise_append.mp (r.child_slots ▸ G.apart)).2.1).1) (fun _ i => r.substitution.under i)).splits

-- Extend phase preserving identity near edge. At port's rim extend a difference, not direct phase.
theorem extend_phase (q : PhaseOn F.sheet F.puncturedRegion b) : ∃ (v : S.X→Circle),
    PhaseOn G.sheet G.puncturedRegion v ∧ EqOn b v F.puncturedRegion ∧ ∀ x ∈ X.edge,
      v=ᶠ[𝓝 x] b := by
  classical
  have a := (phaseOn_iff (frame_eqOn r)).mp q
  obtain ⟨u, w⟩ := phase_of_split (p := G.sheet) (splits_puncturedBall r) (by
    rw [show G.sheet.support ∩ puncturedBall r = (G.sheet.support ∩ G.puncturedRegion)∩
        puncturedBall
        r from by rw [inter_assoc, region_union r, inter_eq_right.mpr subset_union_right]]
    exact G.bound.isClosed.inter (closed_puncturedBall r))
  have x :=
    (a.mono (inter_subset_left (s := F.puncturedRegion) (t := puncturedBall r))).ratio
      (w.mono inter_subset_right)
  obtain ⟨t, d, e⟩ := cut_extension _ _ (inter_eq_rim r ▸ x)
  rw [← inter_eq_rim] at e
  have v : EqOn b (t*u) (F.puncturedRegion ∩ puncturedBall r) :=
    fun x k => div_eq_iff_eq_mul.mp (e k)
  let g := (puncturedBall r).piecewise (t*u) b
  have b' : EqOn b g F.puncturedRegion := fun x p => by
    by_cases s : x ∈ puncturedBall r
    · exact (v (show x ∈ F.puncturedRegion∩puncturedBall r from ⟨p, s⟩)).trans
        (piecewise_eq_of_mem _ _ _ s).symm
    exact (piecewise_eq_of_notMem _ _ _ s).symm
  refine ⟨g, region_union r ▸ (a.congr b').union ((w.twist d.continuousOn).congr
        (Set.piecewise_eqOn ..).symm) F.puncturedRegion_closed (closed_puncturedBall r), b',
      fun x h => ?_⟩
  filter_upwards [(closed_puncturedBall r).isOpen_compl.mem_nhds (show x ∈ (puncturedBall r)ᶜ from fun s => h.2 (parent_subset_freeRegion r s.1))] with y p; exact piecewise_eq_of_notMem _ _ _ p

end Lift

variable {D E : Region.PhasedFilling X} (l : HasCircleLogs (univ : Set S.X))
  (o : IsPreconnected X.edge)
include o l
private theorem exists_phaseChange (e : D.underlying = E.underlying) :
    Nonempty (Region.PhasedFilling.PhaseChange D E) := by
  classical
  -- Complement patch and copies near edge even from outside.
  have t := puncturedRegion_closed D.underlying
  let f := E.phaseFn / D.phaseFn
  have q : ContinuousOn f D.puncturedRegion :=
    ((show PhaseOn D.underlying.sheet D.underlying.puncturedRegion _ from e.symm ▸ E.phase).ratio
        D.phase : ContinuousOn f _)
  let h := D.puncturedRegion.piecewise f 1
  let d := (holes D.slots)ᶜ
  have m : D.puncturedRegion ⊆ d := fun _ p => p.2
  have v : X.freeRegionᶜ ⊆ d := fun _ i p => i (D.underlying.bodies (holes_subset _ p))
  have u : D.puncturedRegion∪ X.freeRegionᶜ = d := by
    refine (union_subset m v).antisymm (fun x p => ?_); by_cases a : x ∈ X.freeRegion; exact Or.inl ⟨X.freeRegion_subset a, p⟩; exact Or.inr a
  have g (x) (k : x ∈ X.edge) : h=ᶠ[𝓝 x] 1 := by
    filter_upwards [(E.boundary_eq x k).trans (D.boundary_eq x k).symm] with y i; unfold h piecewise; split; simp [f, i]; rfl
  have i : EqOn h 1 X.freeRegionᶜ :=
    fun x p => if k : x ∈ D.puncturedRegion then (g x ⟨k.1, p⟩).self_of_nhds else
      piecewise_eq_of_notMem _ _ _ k
  obtain ⟨n, w, a⟩ := logs_of_complement l _ D.underlying.apart h (u ▸
    (q.congr (Set.piecewise_eqOn ..)).union_of_isClosed (continuousOn_const.congr i) t X.freeRegion_open.isClosed_compl : ContinuousOn _ d)
  have z (x) (k : x ∈ X.edge) : n=ᶠ[𝓝 x] (fun _ => n x) := by
    have b : (SeparatingCut.bodies D.slots)ᶜ ∈ 𝓝 x :=
      (bodies_closed _).isOpen_compl.mem_nhds (show _ from fun t => k.2 (D.underlying.bodies t))
    have u' : d∈𝓝 x := mem_of_superset b (compl_subset_compl.mpr (holes_subset _))
    let J : n x ∈ Meridian.Arc.angleDomain (n x) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    filter_upwards [u', (w.continuousAt u').eventually (isOpen_Ioo.mem_nhds J), g _ k] with y p j i
    exact (Meridian.Arc.chart (n x)).injOn_source j J ((a p).symm.trans
        ((i.trans (g _ k).self_of_nhds.symm).trans (a (v (show x ∈ X.freeRegionᶜ from k.2)))))
  have k : ∃ t : ℝ, Circle.exp t = 1 ∧ ∀ x ∈ X.edge, n=ᶠ[𝓝 x] (fun _ => t) := by
    rcases X.edge.eq_empty_or_nonempty with H|⟨x,k⟩
    · exact ⟨0, Circle.exp_zero, fun _ i => (show False by simp [H] at i).elim⟩
    have := isPreconnected_iff_preconnectedSpace.mp o
    have p : IsLocallyConstant fun e : X.edge => n e :=
      (IsLocallyConstant.iff_eventually_eq _).mpr
        fun f => continuous_subtype_val.continuousAt.eventually (z f.val f.prop)
    refine ⟨n x, (a (m (D.underlying.puncturedRegion_edge k))).symm.trans (g _ k).self_of_nhds,
        fun y s => ?_⟩
    exact (z y s).mono fun i h => h.trans (p.apply_eq_of_preconnectedSpace ⟨_, s⟩ ⟨_, k⟩)
  obtain ⟨θ, k, i⟩ := k
  refine ⟨⟨e, fun x => n x-θ, (w.mono m).sub continuousOn_const,
        fun x t => (i x t).mono fun u v => ?_, fun x t => ?_⟩⟩
  · change n _ = θ at v; change n u-_ = (0 : ℝ); rw [v, sub_self]
  have g := (a (m t)); rw [show h x = f x from piecewise_eq_of_mem _ _ _ t] at g
  change E.phaseFn x / D.phaseFn x = Circle.exp _ at g
  change Circle.exp (n x-θ) * D.phaseFn x = E.phaseFn x; rw [Circle.exp_sub, k, div_one, ← g, div_mul_cancel]

omit l o
namespace Obtain

abbrev Liftable (F : Region.Filling X) := ∃ v : Region.PhasedFilling X, v.underlying = F

lemma liftable_iff (s : F.puncturedRegion = G.puncturedRegion)
    (v : EqOn F.frame G.frame F.puncturedRegion) :
    Liftable F ↔ Liftable G := by
  constructor <;> rintro ⟨D, rfl⟩; exact ⟨transportPhase D _ s.ge (v.symm.mono s.ge), rfl⟩; exact ⟨transportPhase D _ s.le v, rfl⟩

private lemma holes_eq {l r : List (Slot S)} (a : List.Forall₂ Slot.Reparam l r) : holes l=holes r := by induction a with | nil => rfl | cons h _ ih => rw [holes_cons,holes_cons,h.inside,ih]

lemma reparametrization_puncturedRegion (v : F.Reparametrization G) :
    F.puncturedRegion = G.puncturedRegion := by
  rw [puncturedRegion, puncturedRegion, holes_eq v.slots]

lemma Reparametrization (v : F.Reparametrization G) : Liftable F ↔ Liftable G :=
  liftable_iff (reparametrization_puncturedRegion v) v.frame

private lemma liftable_push_iff {m : PositiveDiffeomorph S} (v : m.SupportedIn X.freeRegion) :
    Liftable F ↔ Liftable (F.push m v) := by
  constructor; rintro ⟨D, rfl⟩; exact ⟨D.push m v, rfl⟩
  rintro ⟨D, p⟩; refine ⟨D.push m.symm v.symm, ?_⟩
  change D.underlying.push m.symm v.symm = F; rw [p, ← Filling.push_trans]; simp only [PositiveDiffeomorph.trans_symm, Filling.push_refl]

include l o
def liftedClass (w : Liftable F) : Region.PhasedModule X := w.choose.cls

lemma uniqueness {F : Region.Filling X} (u : Liftable F) (p : Region.PhasedFilling X)
    (e : p.underlying = F) :
    liftedClass u = p.cls :=
  (Region.PhasedFilling.respects X).phaseChange (exists_phaseChange l o
      (u.choose_spec.trans e.symm)).some

open Classical in
def liftOrZero (F : Region.Filling X) : Region.PhasedModule X :=
  if w : Liftable F then liftedClass w else 0

omit l o in
lemma liftOrZero_of_not_liftable (F : Region.Filling X) (h : ¬Liftable F) : liftOrZero F = 0 :=
  dite_eq_right h

lemma liftOrZero_of_lift (F : Region.Filling X) (p : Region.PhasedFilling X)
    (e : p.underlying = F) :
    liftOrZero F = p.cls :=
  (dite_eq_left (show Liftable F from ⟨p, e⟩)).trans (uniqueness l o ⟨p, e⟩ p e)

lemma respects' : Filling.Respects (@liftOrZero S X) := by
  classical
  constructor
  · rintro r s F G K m; have i : G.puncturedRegion=F.puncturedRegion := by simp [puncturedRegion,m.combined_slots,m.left_slots]
    have j : K.puncturedRegion=F.puncturedRegion := by simp [puncturedRegion,m.combined_slots,m.right_slots]
    let a := m.left_frame.mono (show F.puncturedRegion ⊆ _ from sdiff_subset); let b := m.right_frame.mono (show F.puncturedRegion ⊆ _ from sdiff_subset)
    by_cases t : Liftable F
    · obtain ⟨p, rfl⟩ := t; let q := transportPhase p G i.le (a.symm.mono i.le); let k := transportPhase p K j.le (b.symm.mono j.le)
      rw [liftOrZero_of_lift l o _ p rfl, liftOrZero_of_lift l o G q rfl, liftOrZero_of_lift l o K k rfl]; exact (Region.PhasedFilling.respects _).linearCombination (F := p) (G := q) (K := k) m (fun _ _ => rfl) (fun _ _ => rfl)
    rw [liftOrZero_of_not_liftable _ t, liftOrZero_of_not_liftable _ (mt (liftable_iff i.symm a).mpr t), liftOrZero_of_not_liftable _ (mt (liftable_iff j.symm b).mpr t)]; simp
  · intro F G w
    have i : F.puncturedRegion=G.puncturedRegion := by rw [puncturedRegion,puncturedRegion,w.slots_eq,w.slots_swapped]; simp only [holes_append,holes_cons, union_left_comm]
    let a := w.frame_eq.mono (show F.puncturedRegion ⊆ _ from sdiff_subset)
    by_cases t : Liftable F
    · obtain ⟨p, rfl⟩ := t; let q := transportPhase p G i.ge (a.symm.mono i.ge)
      rw [liftOrZero_of_lift l o _ p rfl, liftOrZero_of_lift l o G q rfl]; exact (Region.PhasedFilling.respects _).swap (F := p) (G := q) w (fun _ _ => rfl)
    rw [liftOrZero_of_not_liftable _ t, liftOrZero_of_not_liftable _ (mt (liftable_iff i a).mpr t),
        smul_zero]
  · intro F G t; by_cases i : Liftable F
    · obtain ⟨p, rfl⟩ := i; let q := transportPhase p G (reparametrization_puncturedRegion t).ge (t.frame.symm.mono (reparametrization_puncturedRegion t).ge)
      rw [liftOrZero_of_lift l o _ p rfl, liftOrZero_of_lift l o G q rfl]; exact (Region.PhasedFilling.respects _).reparametrization (F := p) (G := q) t (fun _ _ => rfl)
    rw [liftOrZero_of_not_liftable _ i, liftOrZero_of_not_liftable _
        (mt (Obtain.Reparametrization t).mpr i)]
  · intro F G t; by_cases i : Liftable F
    · obtain ⟨p, rfl⟩ := i; obtain ⟨v, a, e, k⟩ := Lift.extend_phase t p.phase; let q : Region.PhasedFilling X := ⟨G, v, a, fun x h => (k x h).trans (p.boundary_eq x h)⟩
      rw [liftOrZero_of_lift l o _ p rfl, liftOrZero_of_lift l o G q rfl]; exact (Region.PhasedFilling.respects _).plug (F := p) (G := q) t e
    rw [liftOrZero_of_not_liftable _ i, liftOrZero_of_not_liftable G]
    rintro ⟨x, rfl⟩; exact i ⟨transportPhase x F (Lift.region_subset t) (Lift.frame_eqOn t), rfl⟩
  intro F m e; by_cases i : Liftable F
  · obtain ⟨p, rfl⟩ := i; rw [liftOrZero_of_lift l o _ p rfl, liftOrZero_of_lift l o (p.underlying.push m e.within) (p.push m e.within) rfl]; exact (Region.PhasedFilling.respects _).move p m e
  rw [liftOrZero_of_not_liftable _ i, liftOrZero_of_not_liftable _
      (mt (liftable_push_iff e.within).mpr i)]

end Obtain

include l o
def liftPhase : SkeinModule X →ₗ[ℂ] Region.PhasedModule X := SkeinModule.lift (Obtain.respects' l o)

@[simp] lemma liftPhase_cls (D : Region.PhasedFilling X) :
    liftPhase l o D.underlying.cls = D.cls := by
  rw [liftPhase, SkeinModule.lift_cls]; exact Obtain.liftOrZero_of_lift l o D.underlying D rfl

lemma left_inverse : (liftPhase l o).comp (Region.PhasedModule.forget X) = LinearMap.id :=
  Region.PhasedModule.linear_ext fun v => by simp

lemma forget_injective : Injective (Region.PhasedModule.forget X) :=
  LeftInverse.injective (show LeftInverse (liftPhase l o)
      (Region.PhasedModule.forget X) from (DFunLike.congr_fun (left_inverse l o) ·))

end PhaseLift

end

end OAI.Geometry.Skein.Sector.Region

namespace OAI.Geometry.Skein.BallSplitting

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SeparatingCut DiskReading Substitution Sector Sector.Region Sector.Region.Filling
open Sector.Meridian.Transport Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc
variable {S : Ambient} {A : Region S} (T : FramedTube S.X) {R : ℝ} (p : 0 < R) (h : R < 1) (U : Arc)
namespace TubeBoundary

abbrev emptyProfile (R : ℝ) := PhasedBoundaryLink.empty R

private abbrev sideBoundary (R : ℝ) := (univ : Set Circle) ×ˢ Metric.sphere (0 : Euclidean 2) R

private lemma sideBoundary_eq : sideBoundary R = closedTube R \ openTube R := by
  ext x; constructor
  · intro p; exact ⟨Metric.sphere_subset_closedBall p.2, not_lt.mpr p.2.ge⟩
  intro i; exact ⟨trivial, i.1.antisymm (not_lt.mp i.2)⟩
include p
private lemma isPreconnected_boundary : IsPreconnected (sideBoundary R) :=
  isPreconnected_univ.prod (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (by simp[Euclidean])) 0 p.le).2
include h
lemma isPreconnected_edge : IsPreconnected (Meridian.tubeRegion T R h).edge := by
  have e : (Meridian.tubeRegion T R h).edge = standard T '' (univ ×ˢ sideBoundary R) := by
    rw [show (Meridian.tubeRegion T R h).edge = closedRegion T R \ openRegion T R from rfl,
        closedRegion_eq_image, openRegion_eq_image, sideBoundary_eq]
    ext x; constructor
    · rintro ⟨⟨q, w, rfl⟩, p⟩; exact mem_image_of_mem _ ⟨trivial, w.2, fun y => p (mem_image_of_mem _ ⟨trivial, y⟩)⟩
    rintro ⟨q, ⟨-, i, p⟩, rfl⟩; refine ⟨mem_image_of_mem _ ⟨trivial, i⟩, ?_⟩; rintro ⟨x, y, c⟩; exact p ((standard T).injOn_source (product_subset_source T h ⟨trivial, openTube_subset_closedTube _ y.2⟩) (product_subset_source T h ⟨trivial, i⟩) c ▸ y.2)
  rw [e]; exact (isPreconnected_univ.prod (isPreconnected_boundary p)).image _ ((standard T).continuousOn.mono
    ((Set.prod_mono Subset.rfl (by rw [sideBoundary_eq]; exact sdiff_subset)).trans (product_subset_source T h)))

omit p h in
lemma torus_emptyProfile : (emptyProfile R).torusSheet T = emptySheet S := by
  change (Shape.productLink _).pushforward _ = _; rw [show Shape.productLink (emptyProfile R).link = FramedSubmanifold.empty torusProductModel torusProduct 2 from FramedSubmanifold.ext_frame _ _ rfl]; exact FramedSubmanifold.pushforward_empty _

omit p in
lemma emptyBoundary_of_emptyProfile :
    EmptyBoundary (U.phasedSector T h (emptyProfile R) (emptyProfile R)) := by
  intro x i
  by_cases p : x ∈ openRegion T R; swap; exact (U.phasedSector_off_support T h _ _ (U.closedSector_subset_closedRegion T i.1) p).1
  rcases U.endpoint_of_mem_boundary T h _ _ x i p with u|u
  · rw [(U.phasedSector_at_left T h _ _ _ u).1, torus_emptyProfile]; rfl
  rw [(U.phasedSector_at_right T h _ _ _ u).1, torus_emptyProfile]; rfl

end TubeBoundary

end

end OAI.Geometry.Skein.BallSplitting
