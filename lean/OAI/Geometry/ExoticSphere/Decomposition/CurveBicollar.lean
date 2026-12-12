import OAI.Geometry.ExoticSphere.Decomposition.DividingCurve
import OAI.Geometry.Manifold.Collars.CollarCoordinate
import OAI.Geometry.Skein.FramedFamily.TubularCoordinates

/-!
A sufficiently thin bicollar of the dividing curve agrees with the outer collar at both ends.
-/

/-! ## The germ of a bicollar on J -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PlanarSection
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open Skein.FramedFamily
open scoped ContDiff

lemma dividingCurve_imm (v) : ImmersionAt R smoothPlane dividingCurve v := by
  have d : ContDiff ℝ ∞ dividingCurve := by
    have e :
        dividingCurve = Complex.equivRealProdCLM.symm ∘
          (fun v => (horizontalShift (heightProfile v), heightProfile v)) :=
      funext fun v => Complex.ext (by simp [dividingCurve, Complex.equivRealProdCLM_symm_apply])
        (by simp [dividingCurve, Complex.equivRealProdCLM_symm_apply])
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((horizontalShift_diff.comp heightProfile.smooth).prodMk heightProfile.smooth)
  have g : ImmersionAt R R (Complex.im ∘ dividingCurve) v :=
    (heightProfile.localDiffeoAt v).immersionAt
  exact ImmersionAt.of_comp (B := smoothPlane) (f := dividingCurve) (g := Complex.im) g
    ((smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => d.contDiffAt))
    ((smoothAt_self_iff ..).mpr
      (Eventually.of_forall fun _ => Complex.imCLM.contDiff.contDiffAt))

lemma tubularChart_germ {o : Orientation.Field (R.prod R)} {f : ℝ → ℂ} {P P' : ℝ × ℝ → ℂ} {x}
    (h : OrientedRibbon o Manifold.Orientation.complexOrientation f P x) (g : P =ᶠ[𝓝 (x, 0)] P') :
    OrientedRibbon o Manifold.Orientation.complexOrientation f P' x :=
  ⟨h.positive.germ g, (g.symm.comp_tendsto
    ((continuous_id'.prodMk continuous_const).continuousAt)).trans h.center⟩

/-- Shared Cartesian chart at the midpoint. -/
def middleCoords (z : ℝ × ℝ) : ℂ := ⟨1/2+z.2, z.1⟩

lemma middleCoords_pos :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation middleCoords := by
  have e :
      middleCoords = Complex.equivRealProdCLM.symm ∘ Prod.map (fun x => 1/2+x) id ∘ Prod.swap :=
    funext fun _ => Complex.ext (by simp [middleCoords, Complex.equivRealProdCLM_symm_apply])
      (by simp [middleCoords, Complex.equivRealProdCLM_symm_apply])
  rw [e]
  exact (Manifold.Orientation.positive_swap_tail_head Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation).comp <|
    ((Manifold.Orientation.positive_real_add _).leftProd (.identity Manifold.Orientation.realOrientation)).comp Manifold.Orientation.positive_complex

lemma middleCoords_real (x : ℝ) : middleCoords (0, x) = ((1/2 + x : ℝ) : ℂ) := rfl

lemma middleCoords_tubularChart :
    OrientedRibbon (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation) Manifold.Orientation.complexOrientation dividingCurve
      middleCoords 0 := by
  refine ⟨middleCoords_pos.pointwise _, ?_⟩
  filter_upwards [heightProfile_mid, Icc_mem_nhds (by norm_num : (-12 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 12)]
    with v e hv
  rw [dividingCurve, middleCoords, e, id_eq, horizontalShift_half (abs_le.mpr hv), add_zero]

def verticalDirection (b : Bool) : Circle :=
  ⟨-sideSign b * Complex.I, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_I, mul_one, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_sideSign]⟩

/-- End chart angle as function of x. -/
def endAngle (b : Bool) (x : ℝ) := verticalDirection b * unitTurn (sideSign b * x)

lemma endAngle_zero (b) : endAngle b 0 = verticalDirection b := by simp [endAngle, unitTurn]

lemma endAngle_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation (endAngle true) :=
  (Manifold.Orientation.positive_real (f := fun x => sideSign true*x) (by fun_prop) (by simp [sideSign])).comp <|
    unitTurn_positive.comp (Manifold.Orientation.positive_rotation _)

lemma endAngle_neg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation.neg (endAngle false) :=
  (Manifold.Orientation.negative_real (f := fun x => sideSign false*x) (by fun_prop)
      (by simp [sideSign])).comp
    (unitTurn_positive.comp (Manifold.Orientation.positive_rotation _)).neg

def endChart (b : Bool) (z : ℝ × ℝ) := outerCoords (endAngle b z.2, endDepth b z.1)

lemma endChart_pos (b) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation (PlanarSection.endChart b) := by
  have h :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
          Manifold.Orientation.realOrientation).neg
      (Prod.map (endAngle b) (endDepth b)) := by
    cases b
    · rw [← Manifold.Orientation.rightFirst_neg_left]
      exact endAngle_neg.prod (Manifold.Orientation.positive_real (by unfold endDepth; fun_prop) (by unfold endDepth; simp [sideSign]))
    · rw [← Manifold.Orientation.rightFirst_neg_right]
      exact endAngle_pos.prod (Manifold.Orientation.negative_real (by unfold endDepth; fun_prop) (by unfold endDepth; simp [sideSign]))
  have s :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation).neg Prod.swap :=
    Manifold.Orientation.positive_swap _ _
  exact s.comp (h.negL.comp outerCoords_pos)

lemma endChart_tubularChart (b) :
    OrientedRibbon (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation) Manifold.Orientation.complexOrientation dividingCurve
      (PlanarSection.endChart b) (sideSign b) := by
  refine ⟨(endChart_pos b).pointwise _, ?_⟩
  have h : 13 < |heightProfile (sideSign b)| := by rw [heightProfile_tip,abs_mul,abs_sideSign]; norm_num
  filter_upwards [heightProfile_endHeight b, (heightProfile.continuous.abs.continuousAt
        (Ici_mem_nhds h))] with v e hv
  have f : (verticalDirection b : ℂ)⁻¹ = sideSign b * Complex.I := by
    cases b <;> simp [verticalDirection, sideSign]
  rw [dividingCurve, horizontalShift_zero hv, e, endHeight, PlanarSection.endChart, outerCoords_eq,
      endAngle_zero, f, Complex.real_smul]
  exact Complex.ext (by simp) (by simp [mul_comm])

private lemma curveChart_possible :
    ∃ P, (∀ v ∈ ClosedBand, OrientedRibbon (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        Manifold.Orientation.complexOrientation dividingCurve P v) ∧
      P =ᶠ[𝓝 (0, 0)] middleCoords ∧ ∀ b, P =ᶠ[𝓝 (sideSign b, 0)] PlanarSection.endChart b := by
  let g (z : ℝ × ℝ) :=
    if z.1 < -1/2 then PlanarSection.endChart false z else if 1/2 < z.1 then PlanarSection.endChart true z else middleCoords z
  have f : g =ᶠ[𝓝 (0, 0)] middleCoords := by
    have hi : Icc (-1/2) (1/2) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [(continuous_fst.continuousAt (x := ((0 : ℝ), (0 : ℝ)))) hi] with z hz
    exact (ite_eq_right hz.1.not_gt).trans (ite_eq_right hz.2.not_gt)
  have k (b) : g =ᶠ[𝓝 (sideSign b, 0)] PlanarSection.endChart b := by
    have c := continuous_fst.continuousAt (x := (sideSign b, (0 : ℝ)))
    cases b
    · filter_upwards [c.eventually (eventually_lt_nhds
        (by norm_num [sideSign] : sideSign false < -1/2))] with z hz using ite_eq_left hz
    · filter_upwards [c.eventually (eventually_gt_nhds
        (by norm_num [sideSign] : 1/2 < sideSign true))] with z hz
      have : ¬ z.1 < -1/2 := by linarith
      exact (ite_eq_right this).trans (ite_eq_left hz)
  let t : Set ℝ := insert 0 (range sideSign)
  have s : t ⊆ ClosedBand := by
    rintro _ (rfl|⟨b,rfl⟩)
    · exact ⟨by norm_num, by norm_num⟩
    · exact intervalCollar_zero b ▸ (intervalCollar b 0).prop
  have a :
      ∀ x ∈ t, OrientedRibbon (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation) Manifold.Orientation.complexOrientation
        dividingCurve g x := by
    rintro _ (rfl|⟨b,rfl⟩)
    · exact tubularChart_germ middleCoords_tubularChart f.symm
    · exact tubularChart_germ (endChart_tubularChart b) (k b).symm
  let : T2Space R.X := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  let : T2Space smoothPlane.X := inferInstanceAs (T2Space ℂ)
  let : SecondCountableTopology smoothPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
  obtain ⟨P, h, e⟩ :=
    orientedRibbon_rel _ _ (show IsCompact ClosedBand from isCompact_Icc)
      (fun v _ => dividingCurve_imm v)
    (((finite_range sideSign).insert 0).isClosed) s a
  exact ⟨P, h, (e 0 (Or.inl rfl)).symm.trans f,
    fun b => (e _ (Or.inr ⟨b, rfl⟩)).symm.trans (k b)⟩

def curveChart := curveChart_possible.choose

lemma curveChart_tubularChart (v) (h : v ∈ ClosedBand) :
    OrientedRibbon (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation) Manifold.Orientation.complexOrientation dividingCurve
      curveChart v :=
  curveChart_possible.choose_spec.1 v h

lemma curveChart_dividingCurve {v} (h : v ∈ ClosedBand) : curveChart (v, 0) = dividingCurve v :=
  (curveChart_tubularChart v h).center.eq_of_nhds

lemma curveChart_mid : curveChart =ᶠ[𝓝 (0, 0)] middleCoords := curveChart_possible.choose_spec.2.1

lemma curveChart_endChart (b) : curveChart =ᶠ[𝓝 (sideSign b, 0)] PlanarSection.endChart b :=
  curveChart_possible.choose_spec.2.2 b

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

/-! ## Width of the J bicollar -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PlanarSection
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open Skein.FramedFamily

structure RegularPoint (z : ℝ × ℝ) : Prop where
  pos : Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation) Manifold.Orientation.complexOrientation curveChart z
  avoids_holes : ∀ c, 1/4 < ‖curveChart z - PlanarSection.holeCenter c‖
  small : z.1 ∈ ClosedBand → ‖curveChart z‖ ≤ 16
  strict : z.1 ∈ Band → ‖curveChart z‖ < 16

lemma regular_at (v) (h : v ∈ ClosedBand) : ∀ᶠ z in 𝓝 (v, 0), RegularPoint z := by
  have p := (curveChart_tubularChart v h).positive
  have ct : ContinuousAt curveChart (v, 0) := LocalDiffeoAt.continuous p.regular
  have l : ∀ᶠ z in 𝓝 (v, 0), ∀ c, 1/4 < ‖curveChart z - PlanarSection.holeCenter c‖ :=
    eventually_all.mpr fun c => (ct.sub continuousAt_const).norm.eventually
      (eventually_gt_nhds (by dsimp; rw [curveChart_dividingCurve h]; exact dividingCurve_clear ..))
  by_cases hv : v ∈ Band
  · have a : ‖curveChart (v,0)‖ < 16 := by rw [curveChart_dividingCurve h]; exact dividingCurve_inside hv
    filter_upwards [p.eventually, l, ct.norm.eventually (eventually_lt_nhds a)] with z p l s
    exact ⟨p, l, fun _ => s.le, fun _ => s⟩
  have : ∃ b, v = sideSign b := by
    rcases h.1.eq_or_lt with e|a
    · exact ⟨false, e.symm⟩
    rcases h.2.eq_or_lt with e|d
    · exact ⟨true, e⟩
    exact (hv ⟨a, d⟩).elim
  obtain ⟨b, rfl⟩ := this
  filter_upwards [p.eventually, l, curveChart_endChart b] with z p l e
  refine ⟨p, l, fun hz => ?_, fun hz => ?_⟩ <;> rw [e, PlanarSection.endChart, outerCoords_norm, ← inverseRadius_zero]
  · exact inverseRadius_anti.antitone (by cases b <;> rw [endDepth, sideSign] <;> linarith [hz.1, hz.2])
  · exact inverseRadius_anti (by cases b <;> rw [endDepth, sideSign] <;> linarith [hz.1, hz.2])

lemma exists_rescaling {s} (h : s ∈ 𝓝 (0 : ℝ)) :
    ∃ e : CollarRescaling, ∀ x, (e.band x).val ∈ s := by
  obtain ⟨r, p, a⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨e, g⟩ := CollarRescaling.exists_short (min r 1) (lt_min p one_pos) (min_le_right ..)
  refine ⟨e, fun x => a ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      Manifold.Collars.Rounding.collarReparam_abs]
  exact (e.regular.strictMono (abs_lt.mpr x.prop)).trans (g.trans_le (min_le_left ..))

abbrev rescale (e : CollarRescaling) (x) := (e.band x).val

structure AdmissibleWidth (e : CollarRescaling) : Prop where
  regular : ∀ v ∈ ClosedBand, ∀ x, RegularPoint (v, rescale e x)
  inject : InjOn curveChart (ClosedBand ×ˢ range (rescale e))
  mid : ∀ x, curveChart =ᶠ[𝓝 (0, rescale e x)] middleCoords
  tip : ∀ b x, curveChart =ᶠ[𝓝 (sideSign b, rescale e x)] PlanarSection.endChart b

lemma exists_admissibleWidth : ∃ e, AdmissibleWidth e := by
  have sc : IsCompact ClosedBand := isCompact_Icc
  let : T2Space smoothPlane.X := inferInstanceAs (T2Space ℂ)
  obtain ⟨K, hk, i⟩ := immersion_inj_near (A := R.prod R) (B := smoothPlane) (f := curveChart)
    (sc.prod (isCompact_singleton (x := (0 : ℝ))))
    (by rintro ⟨v,x⟩ ⟨hv,rfl : x = 0⟩
        exact LocalDiffeoAt.immersionAt (curveChart_tubularChart v hv).positive.regular)
    (by rintro ⟨v,x⟩ ⟨hv,rfl : x = 0⟩ ⟨w,y⟩ ⟨hw,rfl : y = 0⟩ h
        rw [curveChart_dividingCurve hv, curveChart_dividingCurve hw] at h
        exact Prod.ext (dividingCurve_inj h) rfl)
  have l : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ v ∈ ClosedBand, RegularPoint (v, x) ∧ (v, x) ∈ K :=
    sc.eventually_forall_of_forall_eventually fun v hv =>
      (continuous_swap.continuousAt (x := ((0 : ℝ), v))).eventually
        ((regular_at v hv).and (show ∀ᶠ z in 𝓝 (v, 0), z ∈ K from
          mem_nhdsSet_iff_forall.mp hk _ ⟨hv, rfl⟩))
  have m : ∀ᶠ x in 𝓝 (0 : ℝ), curveChart =ᶠ[𝓝 (0, x)] middleCoords :=
    (continuous_const.prodMk continuous_id').continuousAt.eventually
      (curveChart_mid.eventually_nhds)
  have n : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ b, curveChart =ᶠ[𝓝 (sideSign b, x)] PlanarSection.endChart b :=
    eventually_all.mpr fun b =>
      (continuous_const.prodMk continuous_id').continuousAt.eventually
        (curveChart_endChart b).eventually_nhds
  obtain ⟨e, h⟩ := exists_rescaling (l.and (m.and n))
  refine ⟨e, fun v hv x => ((h x).1 v hv).1, i.mono ?_,
    fun x => (h x).2.1, fun b x => (h x).2.2 b⟩
  rintro ⟨v, x⟩ ⟨hv, y, rfl : _ = x⟩
  exact ((h y).1 v hv).2

def bicollarScale := exists_admissibleWidth.choose

lemma width : AdmissibleWidth bicollarScale := exists_admissibleWidth.choose_spec

abbrev scaledWidth := rescale bicollarScale

lemma scaledWidth_strict : StrictMono scaledWidth :=
  Manifold.Collars.Rounding.collarReparam_strict bicollarScale

lemma scaledWidth_zero : scaledWidth 0 = 0 :=
  congrArg Subtype.val (Manifold.Collars.Rounding.collarReparam_zero bicollarScale)

lemma rescale_positive (e : CollarRescaling) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation e.band := by
  have s : IsPreconnected (univ : Set Band) := isPreconnected_univ
  exact Manifold.Orientation.positive_of
    fun x => (((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.bandOrientation).pointwise 0).germ e.band_germ.symm).extend s
    (fun y _ => e.band_local y) trivial trivial

lemma scaledWidth_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.realOrientation scaledWidth :=
  (rescale_positive bicollarScale).comp Manifold.Orientation.positive_band_val

lemma scaledWidth_con : Continuous scaledWidth :=
  continuous_iff_continuousAt.mpr fun x => LocalDiffeoAt.continuous (scaledWidth_pos.regular x)

lemma scaledWidth_germ : scaledWidth =ᶠ[𝓝 0] Subtype.val :=
  bicollarScale.band_germ.mono fun _ h => congrArg Subtype.val h

/-- The bicollar, as a map into the base itself. -/
def bicollar (z : ClosedBand × Band) : pants.complement :=
  ⟨ofComplex (curveChart (z.1.val, scaledWidth z.2)), by
    rw [bound]
    have b := width.regular _ z.1.prop z.2
    exact ⟨b.small z.1.prop, fun c =>
      (show holeRadius c ≤ 1/4 by cases c <;> norm_num [holeRadius]).trans (b.avoids_holes c).le⟩⟩

lemma bicollar_pantsCoords (z) : baseCoord (bicollar z) = curveChart (z.1.val, scaledWidth z.2) :=
  affineCoord_ofComplex _

lemma bicollar_con : Continuous bicollar := by
  rw [baseCoord_closedEmbedding.isEmbedding.continuous_iff]
  rw [show baseCoord ∘ bicollar = _ from funext bicollar_pantsCoords]
  refine continuous_iff_continuousAt.mpr fun ⟨v, x⟩ =>
    (LocalDiffeoAt.continuous (width.regular _ v.prop x).pos.regular).comp (f := fun z : ClosedBand × Band => (z.1.val, scaledWidth z.2)) ?_
  exact (continuous_fst.subtype_val.prodMk (scaledWidth_con.comp continuous_snd)).continuousAt

lemma bicollar_inj : Injective bicollar := by
  rintro ⟨v, x⟩ ⟨w, y⟩ h
  have k := congrArg baseCoord h
  rw [bicollar_pantsCoords, bicollar_pantsCoords] at k
  obtain ⟨e, f⟩ := Prod.mk.inj (width.inject ⟨v.prop, x, rfl⟩ ⟨w.prop, y, rfl⟩ k)
  exact Prod.ext (Subtype.ext e) (scaledWidth_strict.injective f)

lemma bicollar_pos :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation)
      Manifold.Orientation.complexOrientation
    (fun z => baseCoord (bicollar (ClosedBand.into z.1, z.2))) := by
  have e : (fun z => baseCoord (bicollar (ClosedBand.into z.1, z.2))) =
      curveChart ∘ Prod.map Subtype.val scaledWidth := funext fun _ => bicollar_pantsCoords _
  erw [e]
  exact Manifold.Orientation.positive_of fun ⟨v, x⟩ =>
    ((Manifold.Orientation.positive_band_val.prod scaledWidth_pos).pointwise _).comp
      (width.regular _ (ClosedBand.into v).prop x).pos

lemma bicollar_zero (v) : baseCoord (bicollar (v, 0)) = dividingCurve v.val := by
  rw [bicollar_pantsCoords, scaledWidth_zero, curveChart_dividingCurve v.prop]

abbrev midV : ClosedBand := ⟨0, by norm_num, by norm_num⟩

lemma bicollar_mid (x) :
    ∀ᶠ z in 𝓝 (midV, x), baseCoord (bicollar z) = middleCoords (z.1.val, scaledWidth z.2) := by
  filter_upwards [((continuous_fst.subtype_val.prodMk
          (scaledWidth_con.comp continuous_snd)).continuousAt
    (x := (midV, x))).eventually (width.mid x)] with z e using (bicollar_pantsCoords z).trans e

lemma bicollar_tip (b x) :
    ∀ᶠ z in 𝓝 (0, x),
      bicollar (intervalCollar b z.1, z.2) = baseCollar A (endAngle b (scaledWidth z.2)) z.1 := by
  have c : Tendsto (fun z => ((intervalCollar b z.1).val, scaledWidth z.2))
      (𝓝 (0, x)) (𝓝 (sideSign b, scaledWidth x)) := by
    rw [← intervalCollar_zero b]
    exact (((intervalCollar_emb b).continuous.subtype_val.comp continuous_fst).prodMk
      (scaledWidth_con.comp continuous_snd)).continuousAt
  filter_upwards [c.eventually (width.tip b x)] with z e
  apply baseCoord_closedEmbedding.injective
  rw [bicollar_pantsCoords, pantsCoords_A]
  change curveChart _ = PlanarSection.endChart _ _ at e
  rw [e, PlanarSection.endChart, endDepth_intervalCollar]

lemma bicollar_not_cusp (z c x t) : bicollar z ≠ baseCollar (cusp c) x t := by
  intro h
  have k := (width.regular _ z.1.prop z.2).avoids_holes c
  rw [← bicollar_pantsCoords z, h, pantsCoords_cusp_norm] at k
  linarith [collarRadius_mono c t.prop.2, collarRadius_one c]

lemma bicollar_in (v x) :
    bicollar (ClosedBand.into v, x) ∈ range pantsBody.inner.f := by
  apply (pantsBody.mem_inner_iff _).mpr
  rintro ⟨⟨i, y⟩, h⟩
  rcases cusp_or i with rfl|⟨c,rfl⟩
  · have k : ‖baseCoord (bicollar (ClosedBand.into v, x))‖ < 16 := by
      rw [bicollar_pantsCoords]
      exact (width.regular _ (ClosedBand.into v).prop x).strict v.prop
    change baseCollar _ _ 0 = _ at h
    rw [← h, pantsCoords_A_norm] at k
    exact k.ne inverseRadius_zero
  · exact bicollar_not_cusp _ c y 0 h.symm

lemma signedOffset_zero (x) : signedOffset (baseCoord x) = 0 ↔ ∃ v, bicollar (v, 0) = x := by
  constructor
  · intro h
    obtain ⟨v, e⟩ := dividingCurve_at (pantsCoords_le x) h
    exact ⟨v, baseCoord_closedEmbedding.injective ((bicollar_zero v).trans e)⟩
  rintro ⟨v, rfl⟩
  rw [bicollar_zero, dividingCurve_signedOffset]

lemma bicollar_signedOffset (c v x) :
    0 ≤ sideSign c * signedOffset (baseCoord (bicollar (v, x))) ↔ 0 ≤ sideSign c * x.val := by
  let f (w) := sideSign c * signedOffset (baseCoord (bicollar (w, x)))
  have hf : Continuous f :=
    continuous_const.mul (signedOffset_con.comp (baseCoord_closedEmbedding.continuous.comp
      (bicollar_con.comp (continuous_id'.prodMk continuous_const))))
  have lock {w} (h : f w = 0) : x = 0 := by
    obtain ⟨a, e⟩ := (signedOffset_zero _).mp ((mul_eq_zero.mp h).resolve_left (sideSign_ne _))
    exact congrArg Prod.snd (bicollar_inj e.symm)
  by_cases z : x = 0
  · subst x; simp [bicollar_zero, dividingCurve_signedOffset, show (0 : Band).val = 0 from rfl]
  have a : 0 ≤ f v ↔ 0 ≤ f midV := by
    constructor <;> intro h <;> by_contra! g
    · obtain ⟨_, e⟩ := intermediate_value_univ midV v hf ⟨g.le, h⟩
      exact z (lock e)
    · obtain ⟨_, e⟩ := intermediate_value_univ v midV hf ⟨g.le, h⟩
      exact z (lock e)
  refine a.trans ?_
  unfold f
  rw [(bicollar_mid x).self_of_nhds]
  change _ ≤ _ * signedOffset (middleCoords (0, _)) ↔ _
  rw [middleCoords_real, signedOffset_real, add_sub_cancel_left]
  cases c
  · simp only [sideSign, neg_one_mul, neg_nonneg]
    rw [← scaledWidth_zero, scaledWidth_strict.le_iff_le, scaledWidth_zero]
    rfl
  · rw [sideSign, one_mul, one_mul, ← scaledWidth_zero, scaledWidth_strict.le_iff_le,
        scaledWidth_zero]
    rfl

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere
