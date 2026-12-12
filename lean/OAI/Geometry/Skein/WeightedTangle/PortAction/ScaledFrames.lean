import OAI.Geometry.Skein.WeightedTangle.PortAction.AxisIsotopy

/-!
Positive rescaling of a collar frame gives axial coordinates for a port insertion.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology FramedFamily PhasedTangle
open TangleCategory (Frame support pullFrame)
open Crossing
open scoped ContDiff

open ArcSubdivision
namespace AxisCoordinates

variable {M N : Manifold.Collars.CollaredPiece 2} {a : WeightedTangle.Boundary M}
  {b : WeightedTangle.Boundary N} {x : DecoratedTangle a} {y : DecoratedTangle b}
variable (C : AxisCoordinates x) (p q : TanglePlacement x y)

lemma near : ∀ᶠ z in 𝓝 (0 : PortCoordinates),
    Manifold.Orientation.PreservesOrientationAt ambientOrientation M.inside.orientation C.inv z ∧
    pullFrame PortSpace (B := Inner M) C.inv (frame x) z = axis z := by
  have e : C.coord ∘ C.inv =ᶠ[𝓝 (0 : PortCoordinates)] id := by
    have o : IsOpen (range C.coord) := by
      rw [show range C.coord = Metric.ball 0 C.rad ×ˢ Band from
        Set.ext fun z => (C.all _).trans (and_congr_left' mem_ball_zero_iff.symm)]
      exact Metric.isOpen_ball.prod isOpen_Ioo
    exact (o.eventually_mem C.zero).mono fun _ h => C.right h
  filter_upwards [eventually_eventually_nhds.mpr e] with z he
  have s :
      Manifold.Orientation.PreservesOrientationAt ambientOrientation M.inside.orientation C.inv z :=
    (C.pos.pointwise _).of_comp_left C.inj (((Manifold.Orientation.PreservesOrientation.identity ambientOrientation).pointwise _).germ
      (EventuallyEq.symm he))
  refine ⟨s, ?_⟩
  rw [← C.exact,
    (LocalDiffeoAt.smoothAt s.regular).pullFrame_comp (C.smoothGerm _), pullFrame_germ axis he, pullFrame_id]

def reflectionMap := p.f ∘ C.inv

lemma reflectionMap_near : ∀ᶠ z in 𝓝 (0 : PortCoordinates),
    Manifold.Orientation.PreservesOrientationAt ambientOrientation N.inside.orientation
      (C.reflectionMap p) z ∧
    pullFrame PortSpace (B := Inner N) (C.reflectionMap p) (frame y) z = axis z := by
  unfold reflectionMap
  filter_upwards [C.near] with z h
  rw [← (LocalDiffeoAt.smoothAt h.1.regular).pullFrame_comp (p.smoothGerm _), p.exact]
  exact ⟨h.1.comp (p.pos.pointwise _), h.2⟩

lemma enumeratedSiteFamily (w) :
    C.reflectionMap p (C.coord w) = p.f w :=
  congrArg p.f (C.inj (C.right (mem_range_self w)))

/-- Transition T via two slot charts. -/
lemma transition (h : p.f (C.axisPreimage 0) = q.f (C.axisPreimage 0)) :
    ∃ f : PortCoordinates → PortCoordinates, Manifold.Orientation.PreservesOrientationAt
      ambientOrientation ambientOrientation f (0 : PortCoordinates) ∧ f 0 = 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), PreservesTransverseFrame f t) ∧
    C.reflectionMap q ∘ f =ᶠ[𝓝 0] C.reflectionMap p := by
  let u := Topology.Prism.unit.point
  let W : Topology.Prism.unit → ℝ → Frame N.inside.toOpenManifold :=
    fun _ d => if 0 = d then frame y else 0
  have safe (g : TanglePlacement x y) :
      OrientedChart N.inside (fun _ => C.reflectionMap g) u 0 ∧
      (∀ᶠ z in 𝓝 (u, (0 : PortCoordinates)), MatchesAxis W 0 (fun _ => C.reflectionMap g) z) := by
    have t := C.reflectionMap_near g
    have e := t.self_of_nhds.1
    refine ⟨⟨.const (LocalDiffeoAt.smoothAt e.regular), e⟩, ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually t] with z m d
    unfold W weightedAxis
    split
    · exact m.2
    rw [pullFrame_zero]

  obtain ⟨k, w, e, j⟩ := (safe p).1.into (t := 0) (u := 0) (safe q).1
    (safe p).2 (safe q).2 h.symm
  have slice {X : Type} [TopologicalSpace X] {x : X} : Tendsto (Prod.mk u) (𝓝 x) (𝓝 (u, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ⟨k u, w.pos, e, slice.eventually w.near_preservesTransverseFrame, slice.eventually j⟩

local notation "I" => Topology.Prism.interval

def LocallyPreservesFrame (y : DecoratedTangle b) (g : ℝ → PortCoordinates → N.inside.X) (s : ℝ)
    (z : PortCoordinates) :
    Prop :=
  Manifold.Orientation.PreservesOrientationAt ambientOrientation N.inside.orientation (g s) z ∧
  SmoothAt (R.prod PortSpace) (Inner N) (uncurry g) (s, z) ∧
  pullFrame PortSpace (B := Inner N) (g s) (frame y) z = axis z

lemma crossing (h : p.f (C.axisPreimage 0) = q.f (C.axisPreimage 0)) :
    ∃ g : ℝ → PortCoordinates → N.inside.X,
      g 0 =ᶠ[𝓝 0] C.reflectionMap p ∧ g 1 =ᶠ[𝓝 0] C.reflectionMap q ∧
      ∀ s : I,
        PlotAt PortSpace (Inner N) (fun t : I => g t.val) s (0 : PortCoordinates) ∧
        ∀ᶠ z in 𝓝 (s, (0 : PortCoordinates)), LocallyPreservesFrame y g z.1.val z.2 := by
  obtain ⟨f, pos, e, a, j⟩ := C.transition p q h
  let g (t : ℝ) (z : PortCoordinates) := mix t (f z) z
  have zero (t : ℝ) : g t 0 = 0 := by simp [g,e,mix_sameGerm]
  refine ⟨fun t => C.reflectionMap q ∘ g t, ?_, ?_, fun s => ?_⟩
  · simpa only [g, mix_zero]
  · exact .of_forall fun z => congrArg (C.reflectionMap q) (mix_one _ _)

  have pa : PlotAt R R (fun (r : I) _ => r.val) s (0 : ℝ) :=
    .of_forall fun _ _ => ⟨_, smoothAt_fst, .of_forall fun _ _ => rfl⟩
  have sf := LocalDiffeoAt.smoothAt pos.regular
  have k : RegularTransition (fun _ => f) s 0 :=
    ⟨.const sf, continuous_snd.continuousAt.eventually a, pos⟩
  have l : RegularTransition (fun _ => id) s 0 :=
    ⟨.identityMap, .of_forall fun _ => ⟨rfl, rfl⟩, (Manifold.Orientation.PreservesOrientation.identity ambientOrientation).pointwise _⟩
  have m : RegularTransition (fun t : I => g t.val) s 0 :=
    k.interpolate l pa s.prop.1 s.prop.2 (by erw [deriv_const, zero_mul])

  have sm : SmoothAt (R.prod PortSpace) PortSpace (uncurry g) (s.val, (0 : PortCoordinates)) := by
    have x :=
      SmoothAt.comp (A := R.prod PortSpace) (f := Prod.snd) (x := (s.val, (0 : PortCoordinates))) sf
        smoothAt_snd
    exact (x.fst.add (smoothAt_fst.smul (smoothAt_snd.fst.sub x.fst))).pair
      (x.snd.add (smoothAt_fst.mul (smoothAt_snd.snd.sub x.snd)))
  have sl := C.reflectionMap_near q
  have n : SmoothAt PortSpace (Inner N) (C.reflectionMap q) (g s.val 0) :=
    by rw [zero]; exact LocalDiffeoAt.smoothAt sl.self_of_nhds.1.regular
  have sm' :=
    SmoothAt.comp (A := R.prod PortSpace) (B := PortSpace) (C := Inner N) (f := uncurry g)
      (x := (s.val, (0 : PortCoordinates))) n sm
  refine ⟨m.plot.then_smoothGerm n, ?_⟩
  have u := m.plot.tendsto
  change Tendsto _ _ (𝓝 (g s.val 0)) at u
  rw [zero] at u

  have a_t :
      Tendsto (fun z : I × PortCoordinates => ((z.1.val : ℝ), z.2)) (𝓝 (s, (0 : PortCoordinates)))
        (𝓝 (s.val, (0 : PortCoordinates))) :=
    (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      continuous_snd).continuousAt
  filter_upwards [m.plot.positive_near m.pos, u.eventually sl, m.through,
    a_t.eventually (eventually_eventually_nhds.mpr sm')] with z p r h smz
  refine ⟨p.comp r.1, smz, ?_⟩
  dsimp only
  erw [← (LocalDiffeoAt.smoothAt p.regular).pullFrame_comp (LocalDiffeoAt.smoothAt r.1.regular),
      pullFrame_mono r.2]
  exact (show pullFrame _ _ axis _ = _ by simpa [weightedAxis] using! h 0 0)

lemma uniformly {X : Type} [TopologicalSpace X] {Q : I → X → Prop}
    {x : X} (h : ∀ s, ∀ᶠ z in 𝓝 (s, x), Q z.1 z.2) :
    ∀ᶠ w in 𝓝 x, ∀ s, Q s w := by
  obtain ⟨u, v, _, o, l, r, s⟩ := generalized_tube_lemma
    (isCompact_univ (X:=(I).Points)) (isCompact_singleton (x:=x)) (isOpen_interior (s:={z | Q z.1 z.2}))
    (by
      rintro ⟨s, w⟩ ⟨_, e⟩
      obtain rfl : w = x := e
      exact mem_interior_iff_mem_nhds.mpr (h s))
  exact (o.eventually_mem (r (mem_singleton x))).mono
    fun w hw t => interior_subset (s:={z : I × X | Q z.1 z.2}) (a:=(t,w)) (s ⟨l (mem_univ t),hw⟩)

lemma share_center (h : p.f (C.axisPreimage 0) = q.f (C.axisPreimage 0)) : Isotopic p q := by
  obtain ⟨g, e, f, k⟩ := C.crossing p q h
  have u : ∀ᶠ z in 𝓝 0, ∀ s : I, LocallyPreservesFrame y g s.val z :=
    uniformly fun s => (k s).2
  have v : ∀ᶠ z : PortCoordinates × PortCoordinates in 𝓝 (0, 0),
      ∀ s : I, g s.val z.1 = g s.val z.2 → z.1 = z.2 := by
    apply uniformly
    intro s
    exact (k s).1.eventually_inj ((k s).2.self_of_nhds.1.regular)
      continuous_fst.continuousAt continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt
  obtain ⟨v₁, h₁, v₂, h₂, hv⟩ := mem_nhds_prod_iff.mp v
  obtain ⟨r, d, good⟩ := C.squeeze _
    (((e.and f).and u).and ((show ∀ᶠ z in 𝓝 0, z ∈ v₁ from h₁).and
      (show ∀ᶠ z in 𝓝 0, z ∈ v₂ from h₂)))

  let m := C.coord ∘ r.f
  have mp := r.pos.comp C.pos

  have k (s : I) (w) : LocallyPreservesFrame y g s.val (m w) := (good w).1.2 s
  let reel (s : I) : TanglePlacement x y := {
    f := g s.val ∘ m
    pos := Manifold.Orientation.positive_of fun w => (mp.pointwise w).comp (k s w).1
    inj := fun {w z} h =>
      C.inj.comp r.inj
        (hv (a := (m w, m z)) ⟨(good w).2.1, (good z).2.2⟩ s h)
    exact := by
      funext w
      rw [← (LocalDiffeoAt.smoothAt (mp.regular w)).pullFrame_comp
          (LocalDiffeoAt.smoothAt (k s w).1.regular)]
      erw [pullFrame_mono (k s w).2.2,
        ← (r.smoothGerm _).pullFrame_comp (C.smoothGerm _), C.exact, r.exact] }
  let dials (t : ℝ) : I :=
    ⟨Real.smoothTransition t, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have dr : Isotopic (reel (dials 0)) (reel (dials 1)) := by
    apply Isotopic.path (reel ∘ dials)
    intro z
    have a : SmoothAt (R.prod (Inner M)) R (fun v => (dials v.1).val) z :=
      smoothAt_fst.post _ Real.smoothTransition.contDiff _
    have l : SmoothAt (R.prod (Inner M)) PortSpace (fun v => m v.2) z :=
      (LocalDiffeoAt.smoothAt (mp.regular _)).comp smoothAt_snd
    exact (k (dials z.1) z.2).2.1.comp (a.pair l)

  have e : reel (dials 0) = p.after r := by
    refine TanglePlacement.ext fun w => ?_
    change g (Real.smoothTransition 0) _ = _
    rw [Real.smoothTransition.zero_iff_nonpos.mpr le_rfl]
    exact (good w).1.1.1.trans (C.enumeratedSiteFamily _ _)
  have f : reel (dials 1) = q.after r := by
    refine TanglePlacement.ext fun w => ?_
    change g (Real.smoothTransition 1) _ = _
    rw [Real.smoothTransition.one_of_one_le le_rfl]
    exact (good w).1.1.2.trans (C.enumeratedSiteFamily _ _)
  rw [e, f] at dr
  exact (d.left p).trans (dr.trans (d.left q).symm)

theorem share (t u : Band) (h : p.f (C.axisPreimage t) = q.f (C.axisPreimage u)) :
    Isotopic p q := by
  obtain ⟨r, i, ir⟩ := C.point t
  obtain ⟨s, j, js⟩ := C.point u
  have k : Isotopic (p.after r) (q.after s) :=
    C.share_center _ _ ((congrArg p.f ir).trans (h.trans (congrArg q.f js.symm)))
  exact (i.left p).trans (k.trans (j.left q).symm)

end AxisCoordinates

lemma tilt_norm (v : Plane) : ‖standardFrame v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖v 1‖^2 + ‖-v 0‖^2 = _
  rw [norm_neg, add_comm]

structure ScaledFrame where
  r : ℝ
  hr : 0 < r
  g : FrameMap
  eq : g = r • standardFrame

namespace ScaledFrame

variable (s : ScaledFrame)

def centralFrame : FramedPoint where
  y := 0
  inPlate := ThroughStrand.centralFrame.inPlate
  frame := s.g
  pos := by
    rw [s.eq]
    change 0 < LinearMap.det (s.r • standardFrame.toLinearMap)
    rw [LinearMap.det_smul]
    erw [show LinearMap.det standardFrame.toLinearMap = 1 from standardFrame_det]
    have := s.hr; positivity

def unitScale : ScaledFrame := ⟨1, zero_lt_one, standardFrame, by simp⟩

abbrev center : Manifold.Collars.DiskPoint := ThroughStrand.centralFrame.pt

lemma norm (v) : ‖s.g v‖ = s.r * ‖v‖ := by
  rw [s.eq, smul_apply, norm_smul, tilt_norm, Real.norm_eq_abs, abs_of_pos s.hr]

lemma bij : Bijective s.g := s.centralFrame.bijective

def spots : TangleCategory.FramedPoints Manifold.Collars.planeDisk.toOpenManifold :=
  ⟨{center}, fun _ _ => s.centralFrame.iso⟩

def parameterProjection : Cylinder.Boundary .bare Manifold.Collars.planeDisk := .unit (unphasedBoundary s.spots)

def verticalArc : DecoratedTangle s.parameterProjection.signature :=
  (Cylinder.ExtendedDecoration.through (unphasedBoundary s.spots)).act

lemma bareSiteFamily_w : s.spots.w center = s.g := by
  rw [TangleCategory.FramedPoints.w, dite_eq_left (show center ∈ s.spots.sites from Finset.mem_singleton_self _)]
  rfl

lemma verticalArc_frame :
    frame s.verticalArc = pullFrame (Inner Manifold.Collars.planeCylinder) Prod.fst s.spots.w :=
  congrArg Field.frame (Cylinder.ExtendedDecoration.act_through (Y := Manifold.Collars.planeDisk)
      (unphasedBoundary s.spots))

def coord : Manifold.Collars.DiskPoint × Band → PortCoordinates :=
  Prod.map (s.g ∘ Subtype.val) Subtype.val

lemma coord_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      ambientOrientation s.coord := by
  have p := s.centralFrame.value_positive
  have e : s.centralFrame.value = s.g := by
    funext v; exact congrArg s.g (sub_zero v)
  rw [e] at p
  rw [show Manifold.Collars.planeCylinder.inside.orientation =
      Manifold.Orientation.rightFirst Manifold.Collars.planeDisk.orientation
      Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
  exact (oval_positive.comp p).prod Manifold.Orientation.positive_band_val

lemma coord_fst_eq_zero (w : Manifold.Collars.DiskPoint × Band) :
    (s.coord w).1 = 0 ↔ w.1 = center := by
  rw [← Subtype.val_inj]
  change s.g w.1.val = 0 ↔ w.1.val = 0
  exact (map_eq_zero_iff _ s.bij.injective)

lemma fiberwiseAspherical (w : Manifold.Collars.DiskPoint × Band) :
    derivAt (Inner Manifold.Collars.planeCylinder) ArcSubdivision.disk (Prod.fst ∘ s.coord) w =
      s.g.comp (.fst ..) := by
  have a := LocalDiffeoAt.smoothAt (oval_here w.1)
  have k : SmoothAt (Inner Manifold.Collars.planeCylinder) DiskManifold Prod.fst w := smoothAt_fst
  erw [(a.comp k).d_post s.g _, a.d_comp k, d_fst, d_oval]
  rfl

lemma exact :
    pullFrame (Inner Manifold.Collars.planeCylinder) (B := PortSpace) s.coord axis =
      frame s.verticalArc := by
  rw [s.verticalArc_frame]
  funext w
  erw [pullFrame_fst]
  by_cases h : w.1 = center
  · rw [pullFrame, span_axis ((s.coord_fst_eq_zero w).mpr h)]
    rw [h, s.bareSiteFamily_w]
    have k := s.fiberwiseAspherical w
    erw [(smoothAt_fst (A := ArcSubdivision.disk) (B := R)).d_comp
        (LocalDiffeoAt.smoothAt (s.coord_positive.regular w)),
      d_fst] at k
    exact k
  rw [pullFrame, not_not.mp (mt axis_support.mp (mt (s.coord_fst_eq_zero w).mp h))]
  rw [TangleCategory.FramedPoints.w, dite_eq_right (by exact mt Finset.mem_singleton.mp h)]
  rfl

def axisCoordinates : AxisCoordinates s.verticalArc where
  coord := s.coord
  pos := s.coord_positive
  inj := (s.bij.injective.comp Subtype.val_injective).prodMap Subtype.val_injective
  rad := s.r
  subdivisionTransport := s.hr
  all z := by
    constructor
    · rintro ⟨⟨y, t⟩, rfl⟩
      refine ⟨?_, t.prop⟩
      rw [show (s.coord (y, t)).1 = s.g y.val from rfl, s.norm]
      exact mul_lt_of_lt_one_right s.hr (ovals_ball.mp y.prop)
    rcases z with ⟨v, t⟩
    obtain ⟨y, rfl⟩ := s.bij.surjective v
    rintro ⟨h, m⟩
    dsimp only at h
    rw [s.norm] at h
    have p := (mul_lt_mul_iff_right₀ s.hr).mp (h.trans_le (mul_one s.r).symm.le)
    exact ⟨(⟨y, ovals_ball.mpr p⟩, ⟨t, m⟩), rfl⟩
  exact := s.exact

lemma toe (t : Band) : s.axisCoordinates.axisPreimage t = (center, t) := by
  apply s.axisCoordinates.inj
  rw [AxisCoordinates.at_toe]
  exact Prod.ext (map_zero s.g).symm rfl

def strandAxisCoordinates : AxisCoordinates ThroughStrand.verticalArc := unitScale.axisCoordinates

end ScaledFrame

end

end OAI.Geometry.Skein.WeightedTangle.PortAction.DotEvaluation
