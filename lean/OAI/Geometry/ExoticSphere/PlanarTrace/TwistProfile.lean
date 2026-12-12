import OAI.Geometry.ExoticSphere.PlanarTrace.AxialGraph

/-!
A twist profile on a single circuit determines the framing and writhe of its colored strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
open Manifold.TangentOrientation Manifold.Surface
open Skein.SeparatingCut.Phases

/-- Rotation profile. -/
structure TwistProfile (k : ℤ) where
  turns : ℝ → ℝ
  smooth (t) : SmoothAt R R turns t
  left {t} : t ≤ -1/2 → turns t = 0
  right {t} : 1/2 ≤ t → turns t = -(k : ℝ)

namespace TwistProfile

variable {k : ℤ} (S : TwistProfile k)

def rotation (t) := spin (S.turns t)

def twistedCoords (x : Solid) := rotationMatrix (S.rotation (axisCoord x)) (radial x)

def untwisted : TwistProfile 0 := ⟨fun _ => 0, fun _ => smoothAt_const _, fun _ => rfl, by simp⟩

lemma untwisted_twistedCoords (x) : untwisted.twistedCoords x = radial x := by
  erw [twistedCoords, TwistProfile.rotation, Winding.spin_zero, rotationMatrix_one]
  rfl

lemma left_rotation {t} (h : t ≤ -1/2) : S.rotation t = 1 := by
  rw [TwistProfile.rotation, S.left h, Winding.spin_zero]

lemma right_rotation {t} (h : 1/2 ≤ t) : S.rotation t = 1 := by
  rw [TwistProfile.rotation, S.right h, ← Int.cast_neg, Winding.spin_int]

lemma rotation_near_end (s) : ∀ᶠ t in 𝓝 (PlanarTrace.sign s), S.rotation t = 1 := by
  cases s
  · exact (eventually_lt_nhds (by norm_num : (-1 : ℝ) < -1/2)).mono fun _ i => S.left_rotation i.le
  exact (eventually_gt_nhds (by norm_num : (1 : ℝ)/2 < 1)).mono fun _ i => S.right_rotation i.le

end TwistProfile

namespace AxialTwist

def twistParam (t : ℝ) := 1/2 + t/4

def phase (t : ℝ) := spin (twistParam t)

lemma phase_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation phase :=
  (Manifold.Orientation.positive_real (f := twistParam) (by unfold twistParam; fun_prop)
    (by unfold twistParam; simp)).comp spin_positive

lemma phase_ct : Continuous phase :=
  continuous_iff_continuousAt.mpr fun _ => LocalDiffeoAt.continuous (phase_pos.regular _)

lemma twistParam_op {t : ℝ} (m : t ∈ axialInterval) : twistParam t ∈ Ioo 0 1 := by
  unfold twistParam
  constructor <;> linarith [m.1, m.2]

lemma inj_phase : InjOn phase axialInterval := by
  intro x hx y hy e
  have l := spin_bij.injOn (Ioo_subset_Ioc_self (twistParam_op hx))
    (Ioo_subset_Ioc_self (twistParam_op hy)) e
  unfold twistParam at l
  linarith

def shortArc := phase '' Icc (-1/2) (1/2)

lemma exists_rotationExtension (S : TwistProfile 1) :
    ∃ u : Circle → Circle, (∀ z, SmoothAt smoothCircle smoothCircle u z) ∧
      (∀ t, twistParam t ∈ seg → u (phase t) = S.rotation t) ∧
      (∀ z ∉ shortArc, u z = 1) ∧ windingNumber u = -1 := by
  let a (t : ℝ) := (t - 1/2) * 4
  have sla :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation a :=
    Manifold.Orientation.positive_real (by unfold a; fun_prop) (by simp [a])
  have si (x) := (LocalDiffeoAt.smoothAt (sla.regular x)).comp_smoothMap (S.smooth _)
  obtain ⟨u, s, m, k⟩ := Winding.rotationMatrix_once si (by
    filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/4)] with _ i using
      S.left (by unfold a; linarith)) (by
    filter_upwards [eventually_gt_nhds (by norm_num : (3 : ℝ)/4 < 1)] with t i
    simpa using S.right (show 1/2 ≤ a t by unfold a; linarith))
  have e (t) (i : twistParam t ∈ seg) : u (phase t) = S.rotation t := by
    rw [phase, m _ i, Function.comp_apply, show a (twistParam t) = t by unfold a twistParam; ring]
    rfl
  refine ⟨u, s, e, fun z n => ?_, k⟩
  obtain ⟨t, i, rfl⟩ := spin_bij.surjOn (mem_univ z)
  have h : phase (a t) = spin t := congrArg spin (by unfold a twistParam; ring)
  rw [m _ (Ioc_subset_Icc_self i)]
  rcases le_total (a t) (-1/2) with l | l
  · exact S.left_rotation l
  rcases le_total (1/2) (a t) with r | r
  · exact S.right_rotation r
  exact (n ⟨a t, ⟨l, r⟩, h⟩).elim

def twistChart (b : ℝ) (x : Solid) : SolidTorusChart.X :=
  (phase (axisCoord x), b • radial x)

lemma twistChart_pos {b} (p : 0 < b) :
    Manifold.Orientation.PreservesOrientation spaceOrientation solidTorusWindingNumber
      (twistChart b) := by
  let scale (x : Solid) := ((axisCoord x, b*x.1.2), b*x.2)
  have sp : Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation scale := by
    have s :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun x : ℝ => b*x) :=
      Manifold.Orientation.positive_real (by fun_prop) (by simp [p])
    rw [xyz_eq, xyWind_eq]
    exact ((Manifold.Orientation.PreservesOrientation.identity _).leftProd s).leftProd s
  have a : twistChart b = Prod.map phase id ∘ (axialCoordinates ∘ scale) := by
    funext x
    refine Prod.ext rfl ?_
    change b • radial x = radial (scale x)
    simp [scale, radial, ← map_smul]
  rw [a]
  exact (sp.comp axisCoordRadial_pos).comp (phase_pos.leftProd (.identity _))

lemma twistChart_inj {b} (p : 0 < b) : InjOn (twistChart b) barrel :=
  fun _ m _ n e => axisCoordRadial_injective
    (Prod.ext (inj_phase (axle_mem m) (axle_mem n) (congrArg Prod.fst e))
      (smul_right_injective _ p.ne' (congrArg Prod.snd e)))

lemma radial_spine (t) : radial (spine t) = 0 := by
  simp [radial, zip2_zero]

variable {M : OpenManifold 3} {o : Orientation.Field M} {w : Frame M}
  {f : Circle → M.X} {a : M.X → Circle} {g : M.X → Skein.Euclidean 2}

lemma exists_twistChart (k : OrientedLoop o w f)
    (r : LeftInverse a f) (s : ∀ t, SmoothAt M smoothCircle a (f t))
    (q : DefiningMap M w g) :
    ∃ b : ℝ, ∃ c : Chart o, 0 < b ∧ c.f ∘ spine = f ∘ phase ∧
      (∀ᶠ x in 𝓝ˢ barrel, (a (c.f x), g (c.f x)) = twistChart b x) := by
  obtain ⟨D, d, L⟩ := k.tubularChart_leftInverse r s q
  have ct : Continuous (uncurry twistChart) :=
    (phase_ct.comp (continuous_axisCoord.comp continuous_snd)).prodMk
      (continuous_fst.smul ((continuous_iff_continuousAt.mpr
        fun _ => (smoothAt_radial _).continuous).comp continuous_snd))
  let Good (b x) := let y := twistChart b x
    Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o D y ∧ (a (D y), g (D y)) = y
  have ok : ∀ᶠ b : ℝ in 𝓝 0, ∀ x ∈ barrel, ∀ᶠ y in 𝓝 x, Good b y := by
    refine eventually_uniform_on compact_barrel fun x _ => ?_
    have h : ∀ᶠ z in 𝓝 ((0 : ℝ), x), Good z.1 z.2 := by
      have j := ct.continuousAt (x := ((0 : ℝ), x)) |>.tendsto
      simp only [uncurry_apply_pair, twistChart, zero_smul] at j
      exact j.eventually ((d.pos _).eventually.and (L _))
    exact h.eventually_nhds.mono fun _ m =>
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually m
  obtain ⟨b, p, h⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    (ok.filter_mono nhdsWithin_le_nhds)).exists
  have here x m := (h x m).self_of_nhds
  have i : InjOn (D ∘ twistChart b) barrel := by
    intro x m y n e
    refine twistChart_inj p m n (((here _ m).2).symm.trans ?_)
    rw [show D _ = _ from e]
    exact (here _ n).2
  refine ⟨b, ⟨_, fun x m => ((twistChart_pos p).pointwise x).comp (here x m).1, i⟩, p,
    funext (fun t => ?_), eventually_nhdsSet_iff_forall.mpr fun x m =>
      (h x m).mono fun _ z => z.2⟩
  change D (twistChart b (spine t)) = f _
  rw [twistChart, radial_spine, smul_zero, d.center]
  rfl

end AxialTwist

open AxialTwist
variable {M : OpenManifold 3} {o : Orientation.Field M} {w v : Frame M}
  {f : Circle → M.X} {c : Chart o} {b : ℝ}
  {g g' : M.X → Skein.Euclidean 2}

structure RealizesTwist {k} (S : TwistProfile k)
    (f : Circle → M.X) (c : Chart o) (b : ℝ)
    (w : Frame M) (g : M.X → Skein.Euclidean 2) : Prop where
  pos : 0 < b
  tidy : CompactFraming M w
  circuit : OrientedLoop o w f
  single : TangleCategory.support w = range f
  axis : c.f ∘ spine = f ∘ phase
  frameFunction : DefiningMap M w g
  eq_scaledTwist : ∀ᶠ x in 𝓝ˢ barrel, g (c.f x) = b • S.twistedCoords x

structure TwistInsertion (S : TwistProfile 1)
    (f : Circle → M.X) (c : Chart o) (b : ℝ)
    (w v : Frame M) (g g' : M.X → Skein.Euclidean 2) : Prop where
  before : RealizesTwist TwistProfile.untwisted f c b w g
  after : RealizesTwist S f c b v g'
  reframing_one : Reframing o f w v 1
  out : v =ᶠ[𝓝ˢ c.slotᶜ] w
  share : ∀ x ∈ c.slotᶜ, x ∈ TangleCategory.support v → g' =ᶠ[𝓝 x] g

lemma short_interior (axis : c.f ∘ spine = f ∘ phase) :
    MapsTo f shortArc c.slot := by
  rintro _ ⟨t, i, rfl⟩
  have h : |t| < 1 := by rw [abs_lt]; constructor <;> linarith [i.1,i.2]
  exact ⟨spine t, ⟨h, narrow_zero⟩, congrFun axis t⟩

lemma twistInsertion_slot [T2Space M.X] [SecondCountableTopology M.X]
    (S : TwistProfile 1) (t : CompactFraming M w) (k : OrientedLoop o w f) (e : TangleCategory.support w =
        range f) :
    ∃ (c : Chart o), ∃ b v g g', TwistInsertion S f c b w v g g' := by
  obtain ⟨g, q⟩ := t.definingMap
  obtain ⟨a, r, s⟩ := k.exists_smooth_leftInverse t
  obtain ⟨b, c, p, axis, reads⟩ := exists_twistChart k r s q
  obtain ⟨u, su, hue, off, wind⟩ := exists_rotationExtension S
  let N := rotationMatrix ∘ u
  let v := adjust w (normalMap f N)
  have fee := k.reframing t (.spins su)
  rw [rotation_rotationMatrix, wind, neg_neg] at fee
  have ev : TangleCategory.support v = range f := fee.like.supp.symm.trans e
  let j (x) := N (a x) (g x)
  refine ⟨c, b, v, g, j, ⟨p, t, k, e, axis, q, ?_⟩, ⟨p, fee.after, fee.axis', ev, axis, ?_, ?_⟩,
      fee, ?_, ?_⟩
  · filter_upwards [reads] with x h
    rw [TwistProfile.untwisted_twistedCoords]
    exact congrArg Prod.snd h
  · rw [DefiningMap, ev]
    rintro _ ⟨z, rfl⟩
    have i := q _ (k.mem z)
    have l := (s z).comp_smoothMap ((su _).comp_smoothMap (smoothAt_rotationMatrix _))
    refine ⟨smoothAt_action l i.smoothAt, by simp [j, i.zero], ?_⟩
    erw [d_action l i.smoothAt i.zero, i.jet]
    change (N (a (f z))).comp _ = adjust w _ _
    rw [adjust, normalMap_at k, r z]
  · refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
    have ca : Continuous (twistParam ∘ axisCoord) :=
      (show Continuous twistParam by unfold twistParam; fun_prop).comp continuous_axisCoord
    filter_upwards [reads.filter_mono (nhds_le_nhdsSet m),
      ca.continuousAt.eventually (isOpen_Ioo.eventually_mem (twistParam_op (axle_mem m)))]
        with y h i
    obtain ⟨l, n⟩ := Prod.mk.inj h
    simp only [j, N, Function.comp_apply, l, n, hue _ (Ioo_subset_Icc_self i),
      map_smul, TwistProfile.twistedCoords]
  · refine eventually_nhdsSet_iff_forall.mpr fun x n => ?_
    have K : IsCompact (f '' shortArc) := (isCompact_Icc.image phase_ct).image k.ct
    filter_upwards [K.isClosed.isOpen_compl.eventually_mem
      (show x ∉ f '' shortArc from fun i => n ((short_interior axis).image_subset i))] with y h
    by_cases i : y ∈ range f
    · obtain ⟨z, rfl⟩ := i
      have l := off z (fun i => h ⟨z, i, rfl⟩)
      unfold v N
      rw [adjust, normalMap_at k, Function.comp_apply, l, rotationMatrix_one]
      rfl
    exact (fee.off i).symm
  intro x n m
  obtain ⟨z, rfl⟩ := ev.subset m
  have K : IsCompact shortArc := isCompact_Icc.image phase_ct
  have i : a (f z) ∈ shortArcᶜ := by
    rw [r z]; exact fun h => n (short_interior axis h)
  filter_upwards [(s z).continuous.eventually
    (K.isClosed.isOpen_compl.eventually_mem i)] with y h
  unfold j N
  rw [Function.comp_apply, off _ h, rotationMatrix_one]
  rfl

namespace TwistProfile

lemma smooth_mirror {k} (S : TwistProfile k) (x) :
    SmoothAt ambientSpace planeEndSpace (fun y => rotationMatrix (S.rotation (axisCoord y))) x :=
  (smoothAt_axisCoord _).comp_smoothMap ((S.smooth _).comp_smoothMap
    ((spin_here _).smoothAt.comp_smoothMap (smoothAt_rotationMatrix _)))

lemma derivAt_scaledTwist {k} (S : TwistProfile k) (b t v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) (fun x => b • S.twistedCoords x) (spine t) v =
      (b : ℝ) • rotationMatrix (S.rotation t) (radial v) := by
  have e :
      (fun x => b • S.twistedCoords x) = fun x => rotationMatrix (S.rotation (axisCoord x))
        (b • radial x) :=
    funext fun _ => (map_smul ..).symm
  erw [e, d_action (S.smooth_mirror (spine t))
      ((smoothAt_const (B := R) b).smul (smoothAt_radial _)) (by simp [radial_spine]),
    ContinuousLinearMap.comp_apply, d_radial_scaled, map_smul]
  rfl

end TwistProfile

namespace RealizesTwist
variable {k} {S : TwistProfile k} (h : RealizesTwist S f c b w g)
include h

lemma axis_mem (t) : c.f (spine t) ∈ TangleCategory.support w := by
  rw [show c.f (spine t) = _ from congrFun h.axis t]
  exact h.circuit.mem _

lemma supportedOnGraph : SupportedOnGraph axisGraph (c.read w) := by
  refine SupportedOnGraph.read h.tidy ?_
  filter_upwards [h.eq_scaledTwist] with x p
  refine ⟨fun m => ?_, fun r => (axisGraph.onGraph_eq r).symm ▸ h.axis_mem _⟩
  have a := (smul_eq_zero.mp (p.symm.trans (h.frameFunction _ m).zero)).resolve_left h.pos.ne'
  have r : radial x = 0 :=
    (PositiveDet.spinny _).bij.1 (a.trans (map_zero _).symm)
  have e : x = axisGraph.axis (axisCoord x) :=
    axisCoordRadial_injective (Prod.ext rfl (r.trans (radial_spine _).symm))
  rw [e]; exact axisGraph.axis_onGraph _

lemma axisGraph_shape (x : Solid) (m : x ∈ barrel) :
    x ∈ TangleCategory.support (c.read w) ↔ x = spine (axisCoord x) :=
  (h.supportedOnGraph.at_point m).trans ⟨axisGraph.onGraph_eq,
      fun e => e.symm ▸ axisGraph.axis_onGraph _⟩

lemma frame {t} (m : t ∈ axialInterval) :
    ∀ᶠ t' in 𝓝 t, ∀ v, c.read w (spine t') v = b • rotationMatrix (S.rotation t') (radial v) := by
  have i : spine t ∈ barrel := narrow_zero.mem_cylinder m
  have ct : ContinuousAt spine t := (axisGraph.smooth m).continuous
  filter_upwards [ct.eventually ((c.regular i).near.and
    (h.eq_scaledTwist.filter_mono (nhds_le_nhdsSet i)).eventually_nhds)] with u ⟨a, p⟩ v
  rw [read_frameFunction a (a.supp_iff.mpr (h.axis_mem u)) h.frameFunction p]
  exact S.derivAt_scaledTwist ..

lemma frame_rotation {t} (m : t ∈ axialInterval) :
    unitDirection (c.read w (spine t) Diagram.vertical) = S.rotation t := by
  rw [(h.frame m).self_of_nhds Diagram.vertical, direction_posSMul h.pos,
    show radial Diagram.vertical = firstUnit by simp [radial,Diagram.vertical,firstUnit]]
  exact pointDir_rotationMatrix _

lemma writheShift : WindingTurn (c.read w) k := by
  refine ⟨S.turns, fun _ _ => (S.smooth _).continuous.continuousWithinAt,
    S.left (by norm_num), S.right (by norm_num), fun x m => ?_⟩
  conv_lhs => rw [(h.axisGraph_shape _ m.1).mp m.2]
  exact h.frame_rotation (axle_mem m.1)

lemma helix (d : Solid → ℤ) :
    TwistWritheCount (c.read w) d (k * (d (spine 0))^2) := by
  refine ⟨h.supportedOnGraph.straightAtEnds (fun _ => Eventually.of_forall fun _ => rfl),
      h.axisGraph_shape,
    k, S.turns, fun _ _ => (S.smooth _).continuous.continuousWithinAt,
    S.left (by norm_num), S.right (by norm_num),
    fun x i => ⟨tangent_rises ?_ (derivative_spine x), h.frame_rotation i⟩, rfl⟩
  apply (CompatibleOrientation.post_iff _ _ (show SmoothAt R ambientSpace spine
        x from axisGraph.smooth i)
    (c.pos _ (narrow_zero.mem_cylinder i))).mp
  rw [h.axis]
  exact (h.circuit.head _).pre (h.circuit.smoothAt _) (phase_pos.pointwise _)

lemma blue_evaluation : WritheCount c (.blueLink w h.tidy) k := by
  let m := ColoredLink.blueLink w h.tidy
  have i : weight m (c.f (spine 0)) = 1 := by
    rw [weight, ite_eq_right (show _ ∉ TangleCategory.support m.red from not_not.mpr rfl)]
  right
  rw [show combinedFrame m = w from add_zero w]
  simpa [i] using h.helix (weight m ∘ c.f)

lemma red_evaluation : WritheCount c (.redLink w h.tidy) (k * (2 : ℤ)^2) := by
  let m := ColoredLink.redLink w h.tidy
  have i : weight m (c.f (spine 0)) = 2 :=
    ite_eq_left (show _ ∈ TangleCategory.support m.red from h.axis_mem 0)
  right
  rw [show combinedFrame m = w from zero_add w]
  simpa only [Function.comp_apply, i] using h.helix (weight m ∘ c.f)

end RealizesTwist

def singlePort {b : ℝ} (h : 0 < b) : Boundary :=
  Boundary.make (fun _ : Fin 1 => 0) (fun _ => by norm_num)
    (fun _ _ p => False.elim (p.ne (Subsingleton.elim ..)))
    (fun _ => scaledAxis true h) (fun _ => batonScale_bb ..)

lemma singlePort_frame (h : 0 < b) (i) :
    (singlePort h).frame i = scaledAxis true h := Boundary.make_frame ..

lemma singlePort_signs (h : 0 < b) : (singlePort h).signs = [true] := by
  have e : (singlePort h).plus = fun _ => true := by
    funext i
    have d := (singlePort h).frame_dir i
    rw [singlePort_frame] at d
    revert d
    cases (singlePort h).plus i <;>
      simp [scaledAxis_apply, Boundary.signedFrame_apply, firstUnit, zip2_fst, zip2_snd, h.le]
  rw [Boundary.signs, e]
  rfl

namespace RealizesTwist
variable {k} {S : TwistProfile k} (h : RealizesTwist S f c b w g)

lemma framed_band : Disk.Barrel.Tangle (.through (singlePort h.pos)) (c.read w) := by
  refine ⟨boundaryMatching_of_endpoints (fun _ i => h.supportedOnGraph.regular _ i.1) ?_ ?_,
      h.supportedOnGraph.regular⟩
  · intro x i m
    obtain ⟨_, s, e⟩ := h.supportedOnGraph.coords_on_boundary i m
    have y := (h.axisGraph_shape _ i.1).mp m
    rw [e] at y
    refine ⟨s, ?_⟩
    cases s <;> exact ⟨(0 : Fin 1), y.symm⟩
  have j (s i) : ∀ᶠ t in 𝓝 (PlanarTrace.sign s), ∀ z,
      c.read w (spine t) z = (singlePort h.pos).frame i (normalCoords z) := by
    filter_upwards [h.frame (sign_mem s), S.rotation_near_end s] with t r e z
    rw [r, e, rotationMatrix_one, singlePort_frame, radial_baton]
    rfl
  intro s i
  cases s
  · exact j false i
  exact j true i

lemma blueStrand_evaluates :
    Presentation (.blueLink w h.tidy)
      (singleSlot w c (.through (singlePort h.pos)) (markedMatching (.through 1))) (0, -k) :=
  (Presentation.blueDegree ..).regrade_of_equiv (.twist h.framed_band (singlePort_signs _)
      (.axis h.axisGraph_shape) h.writheShift)

end RealizesTwist

namespace TwistInsertion
variable {S : TwistProfile 1} (h : TwistInsertion S f c b w v g g')

lemma blue_twist_shift :
    WritheRelation o (.blueLink v h.after.tidy) (.blueLink w h.before.tidy) 1 := by
  simpa only [sub_zero] using WritheRelation.replaceInChart c
    (m := .blueLink v h.after.tidy) (n := .blueLink w h.before.tidy) ⟨h.out, .rfl⟩
    h.after.blue_evaluation h.before.blue_evaluation

lemma red_twist_shift :
    WritheRelation o (.redLink v h.after.tidy) (.redLink w h.before.tidy) (2*2) :=
  WritheRelation.replaceInChart c (m := .redLink v h.after.tidy) (n := .redLink w h.before.tidy)
    ⟨.rfl, h.out⟩
    h.after.red_evaluation h.before.red_evaluation

lemma blueStrand_postal :
    GradedRelation o (.blueLink v h.after.tidy) (.blueLink w h.before.tidy) (0, -1) :=
  .meet h.after.blueStrand_evaluates h.before.blueStrand_evaluates
    ⟨⟨.refl _, fun _ => ⟨.rfl, rfl, .refl _⟩⟩,
      fun _ m => subset_of_mem_nhdsSet h.out (exterior_iff.mp m ())⟩

end TwistInsertion

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
