import OAI.Geometry.ExoticSphere.Decomposition.PrismParametrization

/-!
The western cut is assembled from the two prism parametrizations and extended across the cable
filling. The resulting presentation identifies the seam and both outer faces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PrismCut
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open Lattice.HorizontalFace Transport Manifold.Collars.CollarCoordinate
open PlanarSection hiding axisPoint
open Filling (lattice)
open Manifold.Surface.AnnulusParametrization (ClosedCylinder)

section

def outerCollar (c : Bool) (y : (unfilledPage c).X) (t : Half) :=
  horizontalCollar.map ((Western.ends c).inclusion y, t)

lemma basePoint_outerCollar (c y t) :
    basePoint (outerCollar c y t) = baseCollar (cusp c) (angle c y) t := rfl

lemma fiberCoord_outerCollar (c y t) :
    fiberCoord (outerCollar c y t) = pageCoord c y := affineCoord_ofComplex _

lemma outerCollar_cuff (c y t s) :
    outerCollar c ((unfilledPage c).body.collar.map (y, s)) t =
      verticalCollar.map (vertical.collar.map ((Western.ends c).boundaryMap y, t), s) := by
  refine Eq.symm ((corner.overlap_iff ..).mpr ⟨_, rfl, ?_⟩)
  exact ((Western.ends c).pullbackCollar.map_halfTube (y, s)).symm

open Lattice.WestDecomposition Lattice.Surgery Lattice.SolidTorus
open Filling (surgeryBand fillingArc surgeryCuff unfilledPresentation unfilledPrism)

abbrev surgeryCollar (x t) := lattice.manifold.collar.boundary (Filling.surgeryBand x t)

lemma spin_plus (x t) :
    PrismCut.surgeryCollar x (Band.pos t) = outerCollar true (Filling.surgeryCollar.map (x, t))
      0 := by
  unfold PrismCut.surgeryCollar Filling.surgeryBand
  rw [West.decomposition.tube_pos]
  exact (West.decomposition.rounding_right_zero Rounding.standard corner _).trans
    (congrArg corner.blue.boundary (portsC.pullbackCollar.map_halfTube ((0, x), t)).symm)

lemma spin_minus (x t) :
    PrismCut.surgeryCollar x (Band.neg t) = outerCollar true (Filling.surgeryCollar.boundary x)
      t := by
  unfold PrismCut.surgeryCollar Filling.surgeryBand
  rw [West.decomposition.tube_neg]
  exact (West.decomposition.rounding_left_zero Rounding.standard corner _).trans
    (outerCollar_cuff true (surgeryCuff x) t 0).symm

lemma spin_any (x t) : ∃ y s, PrismCut.surgeryCollar x t = outerCollar true y s := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨_, _, spin_plus x t⟩
  exact ⟨_, _, spin_minus x t⟩

lemma fillingArc_top_neg (x t) :
    Filling.fillingArc x (Manifold.Collars.Prism.End.top.along (Band.neg t)) =
      (Filling.surgeryCollar.boundary x, ClosedBand.left t) := by
  rw [← Manifold.Collars.Prism.center_depth]
  exact (congrArg unfilledPrism.manifold.collar.boundary (unfilledPresentation.arc_center
        (surgeryCuff x) _)).trans
    (Manifold.Collars.RoundedPrism.prism_side (unfilledPage true) _ _)

lemma slice_L (c y t) : sliceAt c y (ClosedBand.left t) = (y, (innerEnd c).depth t) := by
  cases c <;> rfl

lemma slice_R (c y t) : sliceAt c y (ClosedBand.right t) = (y, (outerEnd c).depth t) := by
  cases c
  · exact Prod.ext rfl (ClosedBand.neg.left_inv _)
  rfl

variable {R : CorridorWidth} (h : ValidWidth R)

lemma unfilledCut_low (c y) (t : Half) (m : t.val ≤ (3/8 : ℝ))
    (b : t = 0 ∨ y ∈ range (unfilledPage c).body.collar.boundary) :
    (unfilledSide (unfilledCut h) c).inclusion (y, (innerEnd c).depth t) = outerCollar c y t := by
  rw [← slice_L, unfilledCut_preserves]
  · exact coords_ext (basePoint_low c y t m) ((fiberCoord_low c y t m).trans
        (fiberCoord_outerCollar ..).symm)
  · left
    change (annulusCoords c _).2.val ≤ 0
    rw [annulusCoords_at]
    change t.val - 1 ≤ 0
    linarith
  rw [slice_L]
  rcases b with rfl|⟨x,rfl⟩
  · exact ⟨_, Manifold.Collars.RoundedPrism.boundary_prismFace (unfilledPage c) (innerEnd c) y⟩
  exact ⟨_, Manifold.Collars.RoundedPrism.prism_side (unfilledPage c) x _⟩

lemma unfilledCut_in (c y) :
    (unfilledSide (unfilledCut h) c).inclusion (y, (innerEnd c).depth 0) = outerCollar c y 0 :=
  unfilledCut_low h c y 0 (by norm_num) (Or.inl rfl)

lemma unfilledCut_no_outerCollar (c x t y s) :
    (unfilledSide (unfilledCut h) c).seamCollar x t ≠ outerCollar c y s := by
  intro e
  have f := congrArg basePoint e
  rw [unfilledCut_seamCollar, basePoint_seamDepth, basePoint_outerCollar] at f
  exact bicollar_not_cusp _ _ _ _ f

lemma unfilledCut_has (c y s) :
    outerCollar c y s ∈ range (unfilledSide (unfilledCut h) c).inclusion := by
  rw [unfilledCut_range]
  exact (signedOffset_cusp ..).le

lemma fixes_innerFaces : FixesInnerFaces (unfilledCut h) where
  fix := unfilledCut_in h
  safe c x y t := unfilledCut_no_outerCollar h c y t x 0

lemma matches_filling : Filling.MeetsSurgeryBand (unfilledCut h) where
  reads x t m := by
    change _ = PrismCut.surgeryCollar x t
    rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [spin_plus, ← Filling.top_fillingArc]
      exact unfilledCut_in h true _
    · rw [spin_minus, fillingArc_top_neg]
      change -1/4 ≤ -t.val at m
      exact unfilledCut_low h true _ t (by linarith) (Or.inr (mem_range_self (Filling.surgeryCuff x)))
  contained x t := by
    obtain ⟨_, _, e⟩ := spin_any x t
    change PrismCut.surgeryCollar x t ∈ _
    rw [e]
    exact unfilledCut_has h true _ _
  disjoint x t y s := by
    obtain ⟨_, _, e⟩ := spin_any x t
    change _ ≠ PrismCut.surgeryCollar x t
    rw [e]
    exact unfilledCut_no_outerCollar h true y s _ _

lemma transport_corresponds (c v x) :
    Corresponds c (R.height v) x (h.orientedTransport.unfilledMap c (v, x)) :=
  ⟨rfl, congrArg Prod.snd (h.raw_read c (v, x))⟩

lemma fixedSet_link (c) (v : R.strip) (y r) (e : angle c y = angleChart c (R.height v)) :
    sliceAt c y r ∈ fixedSet c R :=
  Or.inr ⟨v.val, Ioo_subset_Icc_self v.prop, e.symm⟩

lemma realizesTransport : RealizesTransport h.orientedTransport (unfilledCut h) := by
  rintro c ⟨v, x⟩
  have l := transport_corresponds h c v x
  rw [← slice_R, unfilledCut_preserves h _ _ _ (fixedSet_link c v _ _ l.1)]
  · have e := (matchesFibers_near c (h.transportAt c v)).self_of_nhds.2 _ _ l
    rw [Manifold.Collars.CutSide.seam, unfilledCut_seamCollar]
    exact congrArg Subtype.val e
  · rw [slice_R]
    exact ⟨_, Manifold.Collars.RoundedPrism.boundary_prismFace (unfilledPage c) (outerEnd c) _⟩

end

section
open Manifold.Surface.Squaring Skein.FramedFamily
open PlanarSection

/-- Two coordinate planes. -/
def branch : Bool → ℂ → ℂ
  | false => id
  | true => Complex.sqrt

lemma branch_here (d) {z : ℂ} (h : 0 < z.re) :
    LocalDiffeoAt smoothPlane smoothPlane (branch d) z := by
  cases d
  · exact localDiffeoAt_id
  exact Holomorphic.isLocalDiffeomorphAt_real (localBiholomorphAt_sqrt h)

lemma branch_pos (d) {z : ℂ} (h : 0 < z.re) : 0 < (branch d z).re := by
  cases d
  · exact h
  exact sqrt_re_pos h

lemma branch_small (d) {z : ℂ} (h : ‖z‖ < 1) : ‖branch d z‖ < 1 := by
  cases d
  · exact h
  rw [← square_sqrt z, square, norm_pow] at h
  unfold branch
  nlinarith

lemma branch_real (d) {x : ℝ} (h : 0 < x) : (branch d x).im = 0 := by
  cases d
  · exact rfl
  have p := sqrt_re_pos (show 0 < (x : ℂ).re from h)
  have k := congrArg Complex.im (square_sqrt x)
  rw [square, sq, Complex.mul_im, Complex.ofReal_im] at k
  by_contra e
  exact mul_ne_zero p.ne' e (by unfold branch; linarith)

lemma branch_order (d) {x y : ℝ} (p : 0 < x) (l : x < y) :
    (branch d x).re < (branch d y).re := by
  cases d
  · exact l
  have e (z : ℝ) (hz : 0 < z) : (branch true z).re ^ 2 = z := by
    have k := congrArg Complex.re (show square (branch true z) = z from square_sqrt _)
    rwa [square, sq, Complex.mul_re, branch_real true hz, mul_zero, sub_zero,
      Complex.ofReal_re, ← sq] at k
  have h := p.trans l
  exact lt_of_pow_lt_pow_left₀ _ (branch_pos true (by simpa using h)).le
    (by rwa [e x p, e y h])

def liftedRadius (c d) (v : Band) (r : ClosedBand) :=
  branch d (baseCoord (annulusMap c (angleChart c v, r)))

lemma liftedRadius_im (c d r) : (liftedRadius c d 0 r).im = 0 := by
  change (branch d (baseCoord (annulusMap c (centralAngle c, r)))).im = 0
  rw [annulusMap_centralAngle]
  exact branch_real _ (axisPoint_range c r.prop.2).1

/-- Signed graph condition. -/
def OrderedLifts (c) (v : Band) :=
  ∀ d, StrictMono (fun r => -sideSign c * (liftedRadius c d v r).re)

lemma orderedLifts_zero (c) : OrderedLifts c 0 := by
  intro d r s h
  change -_ * (branch d (baseCoord (annulusMap c (centralAngle c, r)))).re <
    -_ * (branch d (baseCoord (annulusMap c (centralAngle c, s)))).re
  rw [annulusMap_centralAngle, annulusMap_centralAngle]
  have l := distanceToCenter_mono c h
  cases c
  · rw [sideSign, neg_neg, one_mul, one_mul]
    exact branch_order d (axisPoint_range _ r.prop.2).1 (by unfold PlanarSection.axisPoint; rw [sideSign]; linarith)
  rw [sideSign, neg_one_mul, neg_one_mul, neg_lt_neg_iff]
  exact branch_order d (axisPoint_range _ s.prop.2).1 (by unfold PlanarSection.axisPoint; rw [sideSign]; linarith)

lemma smooth_re {z} : SmoothAt smoothPlane R Complex.re z :=
  (smoothAt_self_iff ..).mpr (Eventually.of_forall (fun _ => Complex.reCLM.contDiff.contDiffAt))

lemma smooth_ofReal {r} : SmoothAt R smoothPlane Complex.ofReal r :=
  (smoothAt_self_iff ..).mpr (Eventually.of_forall (fun _ => Complex.ofRealCLM.contDiff.contDiffAt))

lemma here_real {f : ℝ → ℂ} {r : ClosedBand} (h : ImmersionAt R smoothPlane f r.val)
    (e : ∀ᶠ s in 𝓝 r, (f s.val).im = 0) :
    LocalDiffeoAt R R (Complex.re ∘ f) r.val := by
  refine (ImmersionAt.of_comp ?_ (smooth_re.comp h.smoothAt) smooth_ofReal).localDiffeoAt rfl
  have u := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
    (uniqueDiffOn_Icc (by norm_num) r.val r.prop)
  have eq : f =ᶠ[𝓝[ClosedBand] r.val] Complex.ofReal ∘ (Complex.re ∘ f) := by
    rw [← map_nhds_subtype_val, EventuallyEq, eventually_map]
    exact e.mono (fun _ k => Complex.ext rfl k)
  exact h.congr_on (smooth_ofReal.comp (smooth_re.comp h.smoothAt)) u eq
    (Complex.ext rfl e.self_of_nhds)

def RightHalfPlane (c : Bool) (v : Band) :=
  ∀ r, 0 < (baseCoord (annulusMap c (angleChart c v, r))).re ∧ ‖baseCoord
    (annulusMap c (angleChart c v, r))‖ < 1

lemma day_bridge_con (c) :
    Continuous (fun z : Band × ClosedBand => baseCoord (annulusMap c (angleChart c z.1, z.2))) :=
  baseCoord_closedEmbedding.continuous.comp ((annulusMap_emb c).continuous.comp
    ((route_con c).prodMap continuous_id))

private lemma uniform {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {P : Band → Y → Prop} (h : ∀ y, ∀ᶠ z in 𝓝 ((0 : Band), y), P z.1 z.2) :
    ∀ᶠ v in 𝓝 (0 : Band), ∀ y, P v y := by
  have a : ∀ᶠ v in 𝓝 (0 : Band), ∀ y ∈ (univ : Set Y), P v y :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ => h y
  exact a.mono fun _ g y => g y trivial

lemma rightHalfPlane_near (c) : ∀ᶠ v in 𝓝 (0 : Band), RightHalfPlane c v := by
  unfold RightHalfPlane
  refine uniform fun r => ?_
  have p := ((Complex.continuous_re.comp (day_bridge_con c)).prodMk
    (day_bridge_con c).norm).continuousAt (x := ((0 : Band), r))
  exact p.tendsto (U := Ioi (0 : ℝ) ×ˢ Iio (1 : ℝ))
    ((isOpen_Ioi.prod isOpen_Iio).mem_nhds (by
    change 0 < (baseCoord (annulusMap c (centralAngle c, r))).re ∧ ‖baseCoord
      (annulusMap c (centralAngle c, r))‖ < 1
    rw [annulusMap_centralAngle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (axisPoint_range c r.prop.2).1]
    exact axisPoint_range c r.prop.2))

lemma liftedRadius_cont (c d v r) (k : RightHalfPlane c v) :
    ContinuousAt (uncurry (liftedRadius c d)) (v, r) := by
  let f : Band × ClosedBand → ℂ := fun z => baseCoord (annulusMap c (angleChart c z.1, z.2))
  change ContinuousAt (branch d ∘ f) _
  apply ContinuousAt.comp _ (day_bridge_con c).continuousAt
  exact (branch_here d (k r).1).continuous

lemma chart (c d) (r : ClosedBand) :
    ∃ j, LocalDiffeoAt (openBand.prod R) smoothPlane j (0, r.val) ∧
      uncurry (liftedRadius c d) =ᶠ[𝓝 (0, r)] j ∘ Prod.map id Subtype.val := by
  have gate : ExtendsSmoothly c (angleChart c 0, r) := by
    rcases r.prop.2.eq_or_lt with e|e
    · rw [show r = upperEnd from Subtype.ext (e.trans upperEnd_val.symm)]
      exact extendsSmoothly_high c
    exact extendsSmoothly_open c _ e
  obtain ⟨g, b, h⟩ := gate
  refine ⟨branch d ∘ (g ∘ Prod.map (angleChart c) id), ?_, ?_⟩
  · apply LocalDiffeoAt.comp _ (b.comp ((angleChart_here c 0).prod localDiffeoAt_id))
    apply branch_here
    change 0 < ((g ∘ Manifold.Surface.AnnulusParametrization.includeClosed) (angleChart c 0, r)).re
    rw [← h.eq_of_nhds]
    exact ((rightHalfPlane_near c).self_of_nhds r).1
  exact ((angleChart_here c 0).continuous.prodMap_nhds tendsto_id).eventually
    (h.fun_comp (branch d))

def equalRealPart (c d) (x : Band × ClosedBand × ClosedBand) :=
  (liftedRadius c d x.1 x.2.1).re = (liftedRadius c d x.1 x.2.2).re → x.2.1 = x.2.2

lemma diag_near (c d r) : ∀ᶠ z in 𝓝 ((0 : Band), r, r), equalRealPart c d z := by
  obtain ⟨j, b, h⟩ := chart c d r
  have m : ImmersionAt R (openBand.prod R) (Prod.mk (0 : Band)) r.val :=
    ImmersionAt.of_comp localDiffeoAt_id.immersionAt ((smoothAt_const _).pair smoothAt_id) smoothAt_snd
  have t : LocalDiffeoAt (openBand.prod R) (openBand.prod R) («over» (Complex.re ∘ j)) (0,r.val) := by
    apply (smooth_re.comp b.smoothAt).localDiffeoAt_over
    refine here_real (b.immersionAt.comp m) ?_
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually h]
      with u hu using (congrArg Complex.im hu.symm).trans (liftedRadius_im ..)
  obtain ⟨s, hs, i⟩ := t.immersionAt.local_inj
  have a := h.and ((continuous_id.prodMap continuous_subtype_val).continuousAt hs)
  filter_upwards [(continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually a,
    (continuous_fst.prodMk continuous_snd.snd).continuousAt.eventually a]
    with ⟨v, x, y⟩ b a e
  exact Subtype.ext (congrArg Prod.snd (i b.2 a.2
    (Prod.ext rfl ((congrArg Complex.re b.1.symm).trans (e.trans (congrArg Complex.re a.1))))))

lemma equalRealPart_near (c d r s) : ∀ᶠ z in 𝓝 ((0 : Band), r, s), equalRealPart c d z := by
  by_cases h : r = s
  · subst s; exact diag_near ..
  have f := (liftedRadius_cont c d 0 r (rightHalfPlane_near c).self_of_nhds).comp
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
      (x := ((0 : Band), r, s))
  have g := (liftedRadius_cont c d 0 s (rightHalfPlane_near c).self_of_nhds).comp
    (continuous_fst.prodMk continuous_snd.snd).continuousAt
      (x := ((0 : Band), r, s))
  have l : (liftedRadius c d 0 r).re ≠ (liftedRadius c d 0 s).re :=
    fun e => h ((orderedLifts_zero c d).injective (congrArg _ e))
  have p := (Complex.continuous_re.prodMap Complex.continuous_re).continuousAt.comp
    (f.prodMk g)
  have t : ∀ᶠ z in 𝓝 ((liftedRadius c d 0 r).re, (liftedRadius c d 0 s).re), z.1 ≠ z.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds l
  exact (p.eventually t).mono fun _ n e => (n e).elim

lemma connNear {P : Band → Prop} (h : ∀ᶠ v in 𝓝 0, P v) :
    ∃ s ∈ 𝓝 (0 : Band), IsPreconnected s ∧ ∀ v ∈ s, P v := by
  obtain ⟨u, un, k⟩ := (mem_nhds_subtype Band 0 _).mp h
  obtain ⟨e, d⟩ := exists_rescaling un
  refine ⟨range e.band, ?_, isPreconnected_range
    (IsLocalDiffeomorph.contMDiff (rescale_positive e).regular).continuous, ?_⟩
  · exact (IsLocalDiffeomorph.isOpenMap (rescale_positive e).regular).isOpen_range.mem_nhds
      ⟨0, Manifold.Collars.Rounding.collarReparam_zero e⟩
  rintro _ ⟨x, rfl⟩
  exact k (d x)

lemma orderedLifts_near (c) : ∀ᶠ v in 𝓝 (0 : Band), OrderedLifts c v := by
  refine eventually_all.mpr fun d => ?_
  obtain ⟨s, n, p, k⟩ := connNear ((rightHalfPlane_near c).and
    (uniform (P := fun v y => equalRealPart c d (v, y)) (fun y => equalRealPart_near ..)))
  have ct (r) : ContinuousOn (fun v => -sideSign c * (liftedRadius c d v r).re) s :=
    fun v hv => (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      ((liftedRadius_cont c d v r (k v hv).1).comp (f := fun u => (u, r)) (continuousAt_id.prodMk
        continuousAt_const)))).continuousWithinAt
  filter_upwards [n] with v hv x y e
  by_contra! f
  obtain ⟨w, m, g⟩ := p.intermediate_value₂ (mem_of_mem_nhds n) hv (ct x)
    (ct y) (orderedLifts_zero c d e).le f
  exact e.ne ((k w m).2 (x, y) (mul_left_cancel₀ (neg_ne_zero.mpr (sideSign_ne _)) g))

structure AdmissibleAngle (c : Bool) (v : Band) : Prop where
  transportAt : TransportAt c v
  rightHalfPlane : RightHalfPlane c v
  orderedLifts : OrderedLifts c v

lemma admissibleAngle_near (c) : ∀ᶠ v in 𝓝 (0 : Band), AdmissibleAngle c v := by
  filter_upwards [transportAt_near c, rightHalfPlane_near c, orderedLifts_near c] with _ t h
    s using ⟨t, h, s⟩

end

lemma exists_width : ∃ R : CorridorWidth, ∀ c (v : Band), |v.val| ≤ R.radius → AdmissibleAngle c v := by
  obtain ⟨d, hd, k⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr admissibleAngle_near)
  refine ⟨⟨min (1/16) (d/2), lt_min (by norm_num) (by positivity), min_le_left ..⟩,
    fun c v hv => k ?_ c⟩
  change dist v.val 0 < d
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (le_trans hv (min_le_right ..)) (by linarith)

def outerWidth := exists_width.choose

lemma admissible : ∀ c (v : Band), |v.val| ≤ outerWidth.radius → AdmissibleAngle c v :=
  exists_width.choose_spec

lemma valid_outerWidth : ValidWidth outerWidth := fun c v hv => (admissible c v hv).transportAt

def width : CorridorWidth := ⟨outerWidth.radius/2, half_pos outerWidth.pos,
  (half_le_self outerWidth.pos.le).trans outerWidth.narrow⟩

lemma width_lt_outerWidth : PrismCut.width.radius < outerWidth.radius := half_lt_self outerWidth.pos

lemma valid_width : ValidWidth width :=
  fun c v hv => valid_outerWidth c v (hv.trans width_lt_outerWidth.le)

abbrev transport := valid_width.orientedTransport

abbrev cutAtWidth := unfilledCut valid_outerWidth

def includeAngle (v : PrismCut.width.strip) : outerWidth.strip :=
  ⟨v.val, abs_lt.mp ((abs_lt.mpr v.prop).trans width_lt_outerWidth)⟩

lemma same_raw (c v x) :
    transport.unfilledMap c (v, x) = valid_outerWidth.orientedTransport.unfilledMap c
      (includeAngle v, x) :=
  Subtype.ext ((valid_width.raw_read c (v, x)).trans (valid_outerWidth.raw_read c (includeAngle v,
          x)).symm)

lemma realizes_transport : RealizesTransport transport cutAtWidth := by
  rintro c ⟨v, x⟩
  rw [same_raw]
  exact realizesTransport valid_outerWidth c (includeAngle v, x)

def unfilledSplitting : UnfilledSplitting PrismCut.width shortening.collarScale where
  transport := transport
  cut := cutAtWidth
  fixesInnerFaces := fixes_innerFaces valid_outerWidth
  realizesTransport := realizes_transport
  meetsSurgeryBand := matches_filling valid_outerWidth

def filledSplitting := unfilledSplitting.filledSplitting

end Decomposition.Western.PrismCut

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Decomposition
namespace Western

def presentation : PagePresentation := PrismCut.filledSplitting.presentation

end Western

def westPages : WestPages Seams.westComplement := Western.presentation.toWestPages

end Decomposition

end

end OAI.Geometry.ExoticSphere
