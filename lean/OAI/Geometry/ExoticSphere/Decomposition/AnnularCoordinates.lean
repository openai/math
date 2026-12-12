import OAI.Geometry.ExoticSphere.Decomposition.BaseAnnuli
import OAI.Geometry.Manifold.Surface.AnnulusCollars

/-!
Each half of the base has annular coordinates that agree with the hole collar and with the chosen
radial path to the dividing curve.
-/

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
open Skein.FramedFamily Manifold.Surface.AnnulusParametrization

def inversion (c : Bool) (z : ℂ) := (z - PlanarSection.holeCenter c)⁻¹

lemma inversion_inj (c) : Injective (inversion c) :=
  fun _ _ e => sub_left_inj.mp (inv_injective e)

lemma inversion_norm (c z) : ‖inversion c z‖ = ‖z - PlanarSection.holeCenter c‖⁻¹ := norm_inv _

lemma inversion_pos {c z} (h : 0 < ‖z - (PlanarSection.holeCenter c : ℂ)‖) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation (inversion c) z := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation (fun z => z-PlanarSection.holeCenter c) := by
    simpa only [sub_eq_neg_add] using Manifold.Orientation.positive_complex_add
      (-(PlanarSection.holeCenter c : ℂ))
  exact (p.pointwise z).comp (Manifold.Orientation.positiveAt_reciprocal (norm_pos_iff.mp h))

lemma inversion_halfCoords (c x) :
    LocalDiffeoAt smoothPlane smoothPlane (inversion c) (halfCoords c x) :=
  (inversion_pos ((holeRadius_pos c).trans_le (pantsCoords_ge _ _))).regular

def planarModel (c) : PlanarModel (roundedHalf c) where
  coords := inversion c ∘ halfCoords c
  emb := by
    have h := halfCoords_emb c
    have g : Continuous (inversion c ∘ halfCoords c) :=
      continuous_iff_continuousAt.mpr fun x =>
        (inversion_halfCoords c x).continuous.comp h.continuous.continuousAt
    exact g.isClosedEmbedding ((inversion_inj c).comp h.injective)
  loc x := by
    have h : LocalDiffeoAt _ smoothPlane _ x := halfCoords_loc c x
    exact (inversion_halfCoords c ((roundedHalf c).manifold.inner.f x)).comp h
  outerBoundary := outerParam c
  inj := outerParam_inj c
  outer_localDiffeo := outerParam_loc c

def innerCoords (c : Bool) (z : CylinderPoint) := holeCoords c (z.1, 1+z.2)

def invertedCoords (c : Bool) := inversion c ∘ innerCoords c

lemma innerCoords_pos (c) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation (innerCoords c) :=
  ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod
      (Manifold.Orientation.positive_real_add 1)).comp (holeCoords_positive c)

lemma innerCoords_norm (c z) :
    ‖innerCoords c z - PlanarSection.holeCenter c‖ = collarRadius c (1+z.2) :=
  holeCoords_norm ..

lemma invertedCoords_loc (c z) : LocalDiffeoAt openCylinder smoothPlane (invertedCoords c) z :=
  (((innerCoords_pos c).pointwise z).comp
    (inversion_pos (c := c) (by rw [innerCoords_norm]; exact collarRadius_pos ..))).regular

lemma invertedCoords_inj (c) : Injective (invertedCoords c) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  obtain ⟨rfl, e⟩ := Prod.mk.inj (holeCoords_inj c (inversion_inj c h))
  exact Prod.ext rfl (add_left_cancel e)

lemma invertedCoords_norm (c z) : ‖invertedCoords c z‖ = (collarRadius c (1+z.2))⁻¹ := by
  rw [invertedCoords, comp_apply, inversion_norm, innerCoords_norm]

lemma invertedCoords_lowerRegion (c) :
    invertedCoords c '' lowerRegion = {w | (collarRadius c (1+lowerHeight))⁻¹ ≤ ‖w‖} := by
  have k (z) : (collarRadius c (1+lowerHeight))⁻¹ ≤ ‖invertedCoords c z‖ ↔ z ∈ lowerRegion := by
    rw [invertedCoords_norm, inv_le_inv₀ (collarRadius_pos ..) (collarRadius_pos ..),
      (collarRadius_mono c).le_iff_le, add_le_add_iff_left]
    rfl
  refine Subset.antisymm (image_subset_iff.mpr (fun z => (k z).mpr)) ?_
  intro w h
  have hw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (collarRadius_pos ..)).trans_le h)
  obtain ⟨⟨x, t⟩, e⟩ := holeCoords_range c (w⁻¹ + PlanarSection.holeCenter c) (by simpa)
  have g : invertedCoords c (x, t-1) = w := by
    rw [invertedCoords, comp_apply, innerCoords, add_sub_cancel, e, inversion, add_sub_cancel_right,
        inv_inv]
  exact ⟨_, (k _).mp (by rw [g]; exact h), g⟩

lemma invertedCoords_closed (c) : IsClosed (invertedCoords c '' lowerRegion) := by
  rw [invertedCoords_lowerRegion]
  exact isClosed_le continuous_const continuous_norm

lemma invertedCoords_large (c) : invertedCoords c '' lowerRegion ∈ cocompact ℂ := by
  rw [invertedCoords_lowerRegion]
  exact tendsto_norm_cocompact_atTop (mem_atTop _)

def innerCollar (c) (x : Circle) (h : Half) : (roundedHalf c).X :=
  ⟨baseCollar (cusp c) x h, (signedOffset_cusp ..).le⟩

lemma plot_innerCollar (c x h) :
    (planarModel c).coords (innerCollar c x h) = invertedCoords c (x, innerHeight h) := by
  change inversion _ (baseCoord (baseCollar _ _ _)) = _
  rw [pantsCoords_cusp, invertedCoords, comp_apply, innerCoords, innerHeight, add_sub_cancel]

lemma invertedCoords_mem_iff (c) (z : CylinderPoint) (w : z.2 ≤ lowerHeight) :
    invertedCoords c z ∈ range (planarModel c).coords ↔ -1 ≤ z.2 := by
  constructor
  · rintro ⟨p, h⟩
    have e : baseCoord p.val = innerCoords c z := inversion_inj c h
    have g := pantsCoords_ge p.val c
    rw [e, innerCoords_norm, ← collarRadius_zero, (collarRadius_mono c).le_iff_le] at g
    linarith
  · intro h
    let t : Half := ⟨1+z.2, by linarith, by unfold lowerHeight at w; linarith⟩
    have e : (z.1, innerHeight t) = z := Prod.ext rfl (add_sub_cancel_left ..)
    exact ⟨_, (plot_innerCollar c z.1 t).trans (congrArg _ e)⟩

lemma invertedCoords_collar_germ (c x) :
    ∀ᶠ z in 𝓝 (x, (0 : Half)),
      invertedCoords c (z.1, innerHeight z.2) = (planarModel c).coords
        ((collar c).map (holeBoundary c z.1, z.2)) := by
  filter_upwards [(continuousAt_snd (p := (x, (0 : Half)))).eventually collarScale.half_germ] with z
    e
  rw [← plot_innerCollar]
  congr 1
  apply Subtype.ext
  rw [collar_near, e]
  rfl

lemma invertedCoords_clear {c z} (h : collarRadius c (1+lowerHeight) < ‖z -
      (PlanarSection.holeCenter c : ℂ)‖) :
    inversion c z ∉ invertedCoords c '' lowerRegion := by
  rw [invertedCoords_lowerRegion, mem_ofPred_eq, inversion_norm]
  exact ((inv_lt_inv₀ ((collarRadius_pos ..).trans h) (collarRadius_pos ..)).mpr h).not_ge

lemma lowerRegion_small (c) : collarRadius c (1+lowerHeight) < 1/8 :=
  (collarRadius_mono c (by norm_num [lowerHeight] : 1+lowerHeight < 1)).trans (collarRadius_one _)

lemma outerParam_outerBoundary (c x) : outerParam c x ∈ outerBoundary c :=
  (outerParam_range _).le (mem_range_self x)

lemma outerParam_clear (c x) :
    (planarModel c).coords ((collar c).boundary (outerParam c x)) ∉
      invertedCoords c '' lowerRegion :=
  invertedCoords_clear (((lowerRegion_small c).trans (by norm_num : (1 : ℝ)/8 < 1/4)).trans
      (outerParam_outerBoundary c x))

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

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
open Skein.FramedFamily Manifold.Surface.AnnulusParametrization
open scoped ContDiff

def centralAngle (c) := baseAngle c 0

lemma centralAngle_val (c) : (centralAngle c : ℂ) = -sideSign c := by
  cases c
  · simp [centralAngle, baseAngle, unitTurn, sideSign]
  · change ((Circle.exp (2*Real.pi*(1/2-0))) : ℂ) = _
    rw [show 2*Real.pi*(1/2-0) = Real.pi by ring]
    simp [sideSign]

lemma innerCoords_centralAngle (c r) :
    innerCoords c (centralAngle c, r) = ((PlanarSection.holeCenter c - sideSign c *
          collarRadius c (1+r) : ℝ) : ℂ) := by
  rw [innerCoords, holeCoords, Complex.real_smul, centralAngle_val, Complex.ofReal_sub,
      Complex.ofReal_mul]
  ring

private lemma distanceProfile_exists (c) :
    ∃ p : Manifold.Collars.IncreasingDiffeo, p =ᶠ[𝓝 lowerHeight] (fun r => collarRadius c (1+r)) ∧
      p =ᶠ[𝓝 1] (fun r => r + -1/2) := by
  have d : ContDiff ℝ ∞ (fun r => collarRadius c (1+r)) := by unfold collarRadius; fun_prop
  have p : 0 < deriv (fun r => collarRadius c (1+r)) lowerHeight := by
    unfold collarRadius
    rw [(((((hasDerivAt_id' lowerHeight).const_add 1).const_mul thickness.width).exp).const_mul
          _).deriv]
    positivity [holeRadius_pos c, thickness.positive]
  obtain ⟨p, k⟩ := Manifold.Collars.IncreasingDiffeo.extend_germ
    ((smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => d.contDiffAt)) p
  obtain ⟨q, l, r⟩ :=
    Manifold.Collars.IncreasingDiffeo.splice_germs p (Manifold.Collars.IncreasingDiffeo.translate
        (-1/2))
    (by norm_num [lowerHeight] : lowerHeight < 1) (by
      rw [← k.eq_of_nhds]
      exact (lowerRegion_small c).trans (by norm_num [Manifold.Collars.IncreasingDiffeo.translate]))
  exact ⟨q, l.trans k.symm, r⟩

def distanceProfile (c) := (distanceProfile_exists c).choose

lemma distanceProfile_start (c) :
    distanceProfile c =ᶠ[𝓝 lowerHeight] (fun r => collarRadius c (1+r)) :=
  (distanceProfile_exists c).choose_spec.1

lemma distanceProfile_finish (c) : distanceProfile c =ᶠ[𝓝 1] (fun r => r + -1/2) :=
  (distanceProfile_exists c).choose_spec.2

lemma distanceProfile_one (c) : distanceProfile c 1 = 1/2 :=
  (distanceProfile_finish c).eq_of_nhds.trans (by norm_num)

def distanceToCenter (c : Bool) (r : ℝ) : ℝ :=
  if r ≤ lowerHeight then collarRadius c (1+r) else distanceProfile c r

lemma distanceToCenter_left (c) {r} (h : r ≤ lowerHeight) :
    distanceToCenter c r = collarRadius c (1+r) :=
  ite_eq_left h

lemma distanceToCenter_right (c) {r} (h : lowerHeight ≤ r) :
    distanceToCenter c r = distanceProfile c r := by
  rcases h.eq_or_lt with rfl|h
  · exact (distanceToCenter_left c le_rfl).trans (distanceProfile_start c).eq_of_nhds.symm
  · exact ite_eq_right h.not_ge

lemma distanceToCenter_mono (c) : StrictMono (distanceToCenter c) := by
  intro x y h
  rcases le_total y lowerHeight with e|e
  · rw [distanceToCenter_left _ (h.le.trans e), distanceToCenter_left _ e]
    exact collarRadius_mono c (by linarith)
  rcases lt_or_ge x lowerHeight with b|b
  · rw [distanceToCenter_left _ b.le, distanceToCenter_right _ e]
    exact lt_of_lt_of_le (collarRadius_mono c (by linarith : 1+x < 1+lowerHeight))
      ((distanceProfile_start c).eq_of_nhds.ge.trans ((distanceProfile c).mono e))
  rw [distanceToCenter_right _ b, distanceToCenter_right _ e]
  exact (distanceProfile c).strict h

lemma distanceToCenter_pos (c r) : 0 < distanceToCenter c r := by
  rcases le_total r lowerHeight with e|e
  · rw [distanceToCenter_left _ e]; exact collarRadius_pos ..
  apply lt_of_lt_of_le _ ((distanceToCenter_mono c).monotone e)
  rw [distanceToCenter_left _ le_rfl]; exact collarRadius_pos ..

lemma distanceToCenter_one (c) : distanceToCenter c 1 = 1/2 :=
  (distanceToCenter_right c (by norm_num [lowerHeight])).trans (distanceProfile_one c)

def axisPoint (c : Bool) (r : ℝ) : ℝ :=
  PlanarSection.holeCenter c - sideSign c * distanceToCenter c r

lemma axisPoint_inj (c) : Injective (axisPoint c) := fun _ _ h =>
  (distanceToCenter_mono c).injective (mul_left_cancel₀ (sideSign_ne c) (sub_right_inj.mp h))

lemma axisPoint_one (c) : axisPoint c 1 = 1/2 := by
  rw [axisPoint, distanceToCenter_one]
  cases c <;> norm_num [PlanarSection.holeCenter, sideSign]

lemma axisPoint_range (c) {r} (h : r ≤ 1) : axisPoint c r ∈ Ioo 0 1 := by
  have p := distanceToCenter_pos c r
  have k := ((distanceToCenter_mono c).monotone h).trans_eq (distanceToCenter_one c)
  cases c <;> rw [axisPoint, PlanarSection.holeCenter, sideSign] <;> constructor <;> linarith

lemma axisPoint_norm (c r) :
    ‖(axisPoint c r : ℂ) - PlanarSection.holeCenter c‖ = distanceToCenter c r := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, axisPoint,
    sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_sideSign, one_mul,
    abs_of_pos (distanceToCenter_pos ..)]

lemma axisPoint_early (c) {r} (h : r ≤ lowerHeight) :
    (axisPoint c r : ℂ) = innerCoords c (centralAngle c,r) := by rw [innerCoords_centralAngle,axisPoint,distanceToCenter_left _ h]

lemma axisPoint_lowerRegion (c) {r} (h : lowerHeight < r) :
    inversion c (axisPoint c r) ∉ invertedCoords c '' lowerRegion :=
  invertedCoords_clear (by rw [axisPoint_norm, ← distanceToCenter_left c le_rfl]; exact distanceToCenter_mono c h)

lemma axisPoint_clear (c) {r} (h : r < 1) (x) (hx : x ∈ outerBoundary c) :
    boundaryCoords c x ≠ axisPoint c r := by
  rcases outerBoundary_cases hx with ⟨v,rfl⟩|p
  · rw [boundaryCoords_seamInclusion]
    intro e
    have m := dividingCurve_signedOffset v.val
    rw [e, signedOffset_real, ← axisPoint_one c] at m
    exact h.ne (axisPoint_inj c (sub_eq_zero.mp m))
  · intro e
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (axisPoint_range c h.le).1] at p
    linarith [(axisPoint_range c h.le).2]

def axisCurve (c : Bool) (r : ℝ) : ℂ :=
  ((PlanarSection.holeCenter c - sideSign c * distanceProfile c r : ℝ) : ℂ)

lemma axisPoint_recent (c) {r} (h : lowerHeight ≤ r) : (axisPoint c r : ℂ) = axisCurve c r := by
  rw [axisPoint, distanceToCenter_right _ h]
  rfl

lemma axisCurve_imm (c r) : ImmersionAt R smoothPlane (axisCurve c) r := by
  let f (z : ℂ) := sideSign c * (PlanarSection.holeCenter c - z.re)
  have d : ContDiff ℝ ∞ (axisCurve c) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (distanceProfile c).smooth))
  have g : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_const.sub Complex.reCLM.contDiff)
  have e : ImmersionAt R R (f ∘ axisCurve c) r := by
    have : f ∘ axisCurve c = (distanceProfile c).fn := by
      funext x
      dsimp only [f, comp_apply, axisCurve]
      rw [Complex.ofReal_re, sub_sub_cancel, ← mul_assoc, sideSign_sq, one_mul]
    rw [this]
    exact ((distanceProfile c).localDiffeoAt r).immersionAt
  exact ImmersionAt.of_comp (f := axisCurve c) (g := f) (B := smoothPlane) e
    ((smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => d.contDiffAt))
    ((smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => g.contDiffAt))

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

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
open Skein.FramedFamily Manifold.Surface.AnnulusParametrization

abbrev radialOrientation (c : Bool) :=
  cond c (Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation).neg (Manifold.Orientation.leftFirst
      Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)

def beginArc (c : Bool) (z : ℝ × ℝ) := innerCoords c (baseAngle c z.2, z.1)

lemma begin_tubularChart (c) :
    OrientedRibbon (radialOrientation c) Manifold.Orientation.complexOrientation (axisCurve c)
      (beginArc c) lowerHeight := by
  have s :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.leftFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation) Prod.swap :=
    Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation
  have k :
      Manifold.Orientation.PreservesOrientation (radialOrientation c)
        Manifold.Orientation.complexOrientation (beginArc c) := by
    cases c
    · exact s.comp ((unitTurn_positive.prod (.identity Manifold.Orientation.realOrientation)).comp
          (innerCoords_pos _))
    · have d := negative_baseAngle.prod (.identity Manifold.Orientation.realOrientation)
      rw [Manifold.Orientation.rightFirst_neg_left] at d
      exact s.neg.comp (d.negL.comp (innerCoords_pos _))
  refine ⟨k.pointwise _, ?_⟩
  filter_upwards [distanceProfile_start c] with y e
  change innerCoords c (centralAngle c, y) = axisCurve c y
  rw [innerCoords_centralAngle, axisCurve, e]

def endArc (c : Bool) (z : ℝ × ℝ) := middleCoords (z.2, sideSign c*(1-z.1))

lemma end_tubularChart (c) :
    OrientedRibbon (radialOrientation c) Manifold.Orientation.complexOrientation (axisCurve c)
      (endArc c) 1 := by
  have s :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.leftFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation) Prod.swap :=
    Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation
  have k :
      Manifold.Orientation.PreservesOrientation (radialOrientation c)
        Manifold.Orientation.complexOrientation (endArc c) := by
    cases c
    · have p :
          Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
            Manifold.Orientation.realOrientation (fun r => sideSign false * (1-r)) :=
        Manifold.Orientation.positive_real (by fun_prop) (by simp [sideSign])
      exact s.comp (((Manifold.Orientation.PreservesOrientation.identity
              Manifold.Orientation.realOrientation).prod p).comp middleCoords_pos)
    · have p :
          Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
            Manifold.Orientation.realOrientation.neg (fun r => sideSign true * (1-r)) :=
        Manifold.Orientation.negative_real (by fun_prop) (by simp [sideSign])
      have d :=
        (Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.realOrientation).prod p
      rw [Manifold.Orientation.rightFirst_neg_right] at d
      exact s.neg.comp (d.negL.comp middleCoords_pos)
  refine ⟨k.pointwise _, ?_⟩
  filter_upwards [distanceProfile_finish c] with y e
  rw [endArc, middleCoords_real, axisCurve, e]
  congr 1
  cases c <;> rw [PlanarSection.holeCenter, sideSign] <;> ring

private lemma radialChart_exists (c) :
    ∃ P, (∀ r ∈ Icc lowerHeight 1, OrientedRibbon (radialOrientation c)
        Manifold.Orientation.complexOrientation (axisCurve c) P r) ∧
      P =ᶠ[𝓝 (lowerHeight, 0)] beginArc c ∧ P =ᶠ[𝓝 (1, 0)] endArc c := by
  let g (z : ℝ × ℝ) := if z.1 < 0 then beginArc c z else endArc c z
  have l : g =ᶠ[𝓝 (lowerHeight, 0)] beginArc c :=
    (continuousAt_fst.eventually (eventually_lt_nhds (by norm_num [lowerHeight] : lowerHeight < 0))).mono
      (fun _ h => ite_eq_left h)
  have r : g =ᶠ[𝓝 (1, 0)] endArc c :=
    (continuousAt_fst.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      (fun _ h => ite_eq_right h.not_gt)
  have s : {lowerHeight,1} ⊆ Icc lowerHeight 1 := by rintro _ (rfl|rfl) <;> constructor <;> norm_num [lowerHeight]
  have k :
      ∀ x ∈ ({lowerHeight, 1} : Set ℝ), OrientedRibbon (radialOrientation c)
        Manifold.Orientation.complexOrientation (axisCurve c) g x := by
    rintro _ (rfl|rfl)
    · exact tubularChart_germ (begin_tubularChart _) l.symm
    · exact tubularChart_germ (end_tubularChart _) r.symm
  let : T2Space R.X := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  let : T2Space smoothPlane.X := inferInstanceAs (T2Space ℂ)
  let : SecondCountableTopology smoothPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
  obtain ⟨P, h, e⟩ := orientedRibbon_rel _ _ (show IsCompact (Icc lowerHeight 1) from isCompact_Icc)
    (fun _ _ => axisCurve_imm c _) (((finite_singleton (1 : ℝ)).insert lowerHeight).isClosed) s k
  exact ⟨P, h, (e _ (Or.inl rfl)).symm.trans l, (e _ (Or.inr rfl)).symm.trans r⟩

def radialChart (c) := (radialChart_exists c).choose

lemma radialChart_tubularChart (c r) (hr : r ∈ Icc lowerHeight 1) :
    OrientedRibbon (radialOrientation c) Manifold.Orientation.complexOrientation (axisCurve c)
      (radialChart c) r :=
  (radialChart_exists c).choose_spec.1 _ hr

lemma radialChart_begin (c) : radialChart c =ᶠ[𝓝 (lowerHeight, 0)] beginArc c :=
  (radialChart_exists c).choose_spec.2.1

lemma radialChart_end (c) : radialChart c =ᶠ[𝓝 (1, 0)] endArc c :=
  (radialChart_exists c).choose_spec.2.2

abbrev inverseAngle (c) := (angleChart_here c 0).inv

lemma separatingCut_center (c) : inverseAngle c (centralAngle c) = 0 := (angleChart_here c 0).at_inv

lemma separatingCut_here (c) :
    LocalDiffeoAt smoothCircle openBand (inverseAngle c) (centralAngle c) :=
  (angleChart_here c 0).localDiffeoAt_inv

lemma separatingCut_right (c) : ∀ᶠ x in 𝓝 (centralAngle c), angleChart c (inverseAngle c x) = x :=
  (angleChart_here c 0).right

def angleCoords (c : Bool) (z : CylinderPoint) := (z.2, (inverseAngle c z.1).val)

lemma angleCoords_centralAngle (c r) : angleCoords c (centralAngle c, r) = (r, 0) := by
  rw [angleCoords, separatingCut_center]; rfl

lemma angleCoords_here (c r) :
    LocalDiffeoAt openCylinder (R.prod R) (angleCoords c) (centralAngle c, r) := by
  have p : LocalDiffeoAt smoothCircle R (Subtype.val ∘ inverseAngle c) (centralAngle c) :=
    LocalDiffeoAt.comp (Manifold.Orientation.positive_band_val.regular _) (separatingCut_here c)
  have q : LocalDiffeoAt openCylinder (R.prod smoothCircle) Prod.swap (centralAngle c, r) :=
    (Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation).regular _
  exact (localDiffeoAt_id.prod p).comp q

def polarChart (c) := radialChart c ∘ angleCoords c

lemma polarChart_loc (c r) (h : r ∈ Icc lowerHeight 1) :
    LocalDiffeoAt openCylinder smoothPlane (polarChart c) (centralAngle c, r) := by
  refine LocalDiffeoAt.comp ?_ (angleCoords_here c r)
  rw [angleCoords_centralAngle]
  exact (radialChart_tubularChart _ _ h).positive.regular

lemma polarChart_centralAngle (c r) (h : r ∈ Icc lowerHeight 1) :
    polarChart c (centralAngle c, r) = axisPoint c r := by
  rw [polarChart, comp_apply, angleCoords_centralAngle, axisPoint_recent _ h.1]
  exact (radialChart_tubularChart _ _ h).center.eq_of_nhds

lemma angleCoords_tends (c r) : Tendsto (angleCoords c) (𝓝 (centralAngle c, r)) (𝓝 (r, 0)) :=
  (angleCoords_centralAngle c r) ▸ (angleCoords_here c r).continuous

lemma polarChart_begin (c) : polarChart c =ᶠ[𝓝 (centralAngle c, lowerHeight)] innerCoords c := by
  filter_upwards [(angleCoords_tends _ _).eventually (radialChart_begin c),
    continuousAt_fst.eventually (separatingCut_right c)] with z h e
  simp only [beginArc, angleCoords, angleChart] at h e
  rw [polarChart, comp_apply, angleCoords, h, e]

lemma polarChart_finish (c) :
    inversion c ∘ polarChart c =ᶠ[𝓝[belowTop] (centralAngle c, 1)] (planarModel c).upperChart := by
  let l := 𝓝[belowTop] (centralAngle c, 1)
  have s : Tendsto (fun z => inverseAngle c z.1) l (𝓝 0) := by
    rw [← separatingCut_center c]
    exact (separatingCut_here c).continuous.tendsto.comp (continuousAt_fst.continuousWithinAt)
  have t : Tendsto Prod.snd l (𝓝 1) := continuousAt_snd.continuousWithinAt
  have i : ∀ᶠ z in l, z.2 ∈ Ioc 0 1 :=
    (t.eventually (eventually_gt_nhds zero_lt_one)).and self_mem_nhdsWithin
  have d : Tendsto (fun z => outerDepth z.2) l (𝓝 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto _ _ (𝓝 0)
    rw [← sub_self (1 : ℝ)]
    exact (tendsto_const_nhds.sub t).congr' (i.mono fun _ h => (outerDepth_val h).symm)
  have k : Tendsto (fun z => (ClosedBand.into (inverseAngle c z.1), outerDepth z.2)) l
      (𝓝 (midV, 0)) :=
    (ClosedBand.isOpenEmbedding_into.continuous.continuousAt.tendsto.comp s).prodMk_nhds d
  have p : Tendsto (angleCoords c) l (𝓝 (1, 0)) :=
    (angleCoords_tends _ _).mono_left nhdsWithin_le_nhds
  have u : Tendsto Prod.fst l (𝓝 (centralAngle c)) := continuousAt_fst.continuousWithinAt
  filter_upwards [p.eventually (radialChart_end c), u.eventually (separatingCut_right c),
    s.eventually (outerParam_mid c), k.eventually (halfCoords_mid c), i] with z e b m h g
  dsimp only [endArc, angleCoords] at e m h
  rw [b] at m
  change inversion _ (radialChart _ (angleCoords _ _)) =
    inversion _ (halfCoords c ((collar c).map (outerParam c z.1, outerDepth z.2)))
  rw [angleCoords, e, m, h, outerDepth_val g]
  rfl

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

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
open Skein.FramedFamily Manifold.Surface.AnnulusParametrization

def annulusData (c) : AnnulusModel (roundedHalf c) where
  toPlanarModel := planarModel c
  innerBoundary := holeBoundary c
  cover := by
    change _ ∪ range (outerParam c) = _
    rw [outerParam_range]
    exact eq_univ_of_forall (either c)
  lowerChart := invertedCoords c
  lowerChart_loc := invertedCoords_loc c
  lowerChart_inj := invertedCoords_inj c
  closed := invertedCoords_closed c
  large := invertedCoords_large c
  mem_iff := invertedCoords_mem_iff c
  collar_germ := invertedCoords_collar_germ c
  clear := outerParam_clear c
  radialChart := inversion c ∘ polarChart c
  ray := centralAngle c
  radialSegment_loc t h := by
    have g : t ∈ Icc lowerHeight 1 := ⟨h.1, h.2.le⟩
    exact LocalDiffeoAt.comp (inversion_pos (c := c) (by
      rw [polarChart_centralAngle c t g, axisPoint_norm]
      exact distanceToCenter_pos ..)).regular (polarChart_loc c _ g)
  radialSegment_start := (polarChart_begin c).fun_comp _
  radialSegment_finish := polarChart_finish c
  ray_inj := by
    intro t ht s hs e
    have g := inversion_inj c e
    rw [polarChart_centralAngle c t ht, polarChart_centralAngle c s hs] at g
    exact axisPoint_inj c (Complex.ofReal_inj.mp g)
  ray_lowerRegion t h := by
    rw [comp_apply, polarChart_centralAngle _ _ ⟨h.1.le, h.2⟩]
    exact axisPoint_lowerRegion c h.1
  ray_tip t h x e := by
    rw [comp_apply, polarChart_centralAngle _ _ ⟨h.1, h.2.le⟩] at e
    exact axisPoint_clear c h.2 _ (outerParam_outerBoundary c x) (inversion_inj c e)

abbrev annulusHomeo (c) := (annulusData c).homeo

/-- Actual annulus read as points of the base. -/
def annulusMap (c : Bool) (z : ClosedCylinder) : pants.complement := (annulusHomeo c z).val

lemma annulusMap_emb (c) : IsClosedEmbedding (annulusMap c) :=
  (separatingCut.closed c).isClosedEmbedding_subtypeVal.comp (annulusHomeo c).isClosedEmbedding

lemma annulusMap_onto (c) : range (annulusMap c) = halfRegion c :=
  ((annulusHomeo c).surjective.range_comp Subtype.val).trans Subtype.range_val

lemma annulusMap_lowerRegion_germ (c) (z : ClosedCylinder) (h : z.2.val ≤ lowerHeight) :
    baseCoord ∘ annulusMap c =ᶠ[𝓝 z] innerCoords c ∘ includeClosed := by
  filter_upwards [(includeClosed_cont.continuousAt (x := z)).eventually
    ((annulusData c).parametrizes.lowerRegion (includeClosed z) h)] with y e
  exact inversion_inj c (((annulusData c).homeo_read y).trans e)

lemma annulusMap_left (c x) (h : Half) (m : h.val ≤ 3/8) :
    annulusMap c (x, ClosedBand.left h) = baseCollar (cusp c) x h := by
  have j : (ClosedBand.left h).val ≤ lowerHeight := by unfold lowerHeight; change h.val - 1 ≤ _; linarith
  have e := (annulusMap_lowerRegion_germ c (x, ClosedBand.left h) j).eq_of_nhds
  apply baseCoord_closedEmbedding.injective
  rw [pantsCoords_cusp]
  change baseCoord _ = holeCoords c (x, 1+(h.val-1)) at e
  rwa [add_sub_cancel] at e

lemma annulusMap_centralAngle (c r) :
    baseCoord (annulusMap c (centralAngle c, r)) = axisPoint c r.val := by
  rcases le_total r.val lowerHeight with h|h
  · exact (annulusMap_lowerRegion_germ c _ h).eq_of_nhds.trans (axisPoint_early _ h).symm
  exact (inversion_inj c ((annulusData c).ray_read r h).self_of_nhds).trans
    (polarChart_centralAngle c r.val ⟨h, r.prop.2⟩)

lemma annulusMap_right_germ (c) :
    ∀ᶠ z in 𝓝 ((0 : Band), (0 : Half)),
      annulusMap c (angleChart c z.1, ClosedBand.right z.2) = bicollar (ClosedBand.into z.1,
          Manifold.Collars.Rounding.toward c z.2) := by
  have g :=
    (angleChart_here c 0).continuous.tendsto.prodMap_nhds (continuousAt_id (x := (0 : Half)))
  have t :=
    (ClosedBand.isOpenEmbedding_into.continuous.prodMap continuous_id).continuousAt
      (x := ((0 : Band), (0 : Half)))
  filter_upwards [g.eventually ((annulusData c).right_germ _),
    continuousAt_fst.eventually (outerParam_mid c), t.eventually (collar_mid c)]
    with z e l k
  change annulusHomeo c (angleChart c z.1, ClosedBand.right z.2) =
    (collar c).map (outerParam c (angleChart c z.1), z.2) at e
  rw [annulusMap, e, l]
  exact k

lemma annulusMap_loc (c) : (smoothCircle.prod openBand).atlas.LocalDiffeo smoothPlane.atlas
      (baseCoord ∘ annulusMap c ∘ Prod.map id ClosedBand.into) := by
    have e : baseCoord ∘ annulusMap c ∘ Prod.map id ClosedBand.into =
        (halfCoords c ∘ (roundedHalf c).manifold.inner.f) ∘ (annulusData c).interiorMap :=
      funext fun z => congrArg (halfCoords c) ((annulusData c).interiorMap_read z.1 z.2).symm
    rw [e]
    exact SmoothStructure.LocalDiffeo.comp (annulusData c).interiorMap_loc (halfCoords_loc c)

lemma annulusMap_clear (c) :
    ∀ᶠ v in 𝓝 (0 : Band), ∀ r x t, annulusMap c (angleChart c v, r) ≠ baseCollar A x t := by
  have k :
      ∀ᶠ z in 𝓝 (centralAngle c), ∀ r : ClosedBand, r ∈ univ → ‖baseCoord (annulusMap c (z, r))‖ <
        2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun r _ =>
      ((baseCoord_closedEmbedding.continuous.comp (annulusMap_emb c).continuous).norm.continuousAt
        (x := (centralAngle c, r))).eventually (eventually_lt_nhds ?_)
    dsimp only [comp_apply]
    rw [annulusMap_centralAngle, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (axisPoint_range c r.prop.2).1]
    exact (axisPoint_range c r.prop.2).2.trans (by norm_num)
  filter_upwards [(angleChart_here c 0).continuous.eventually k] with v hv r x t e
  have h := hv r trivial
  rw [e, pantsCoords_A_norm] at h
  linarith [inverseRadius_one, inverseRadius_anti t.prop.2]

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere
