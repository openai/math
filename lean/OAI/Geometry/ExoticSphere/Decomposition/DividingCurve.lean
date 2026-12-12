import OAI.Geometry.ExoticSphere.Decomposition.PageBoundaries

/-!
An explicit curve separates the two inner holes in the base pair of pants and meets its outer collar
at the prescribed ends.
-/

/-! ## Extended inner and outer cuff charts on the base plane -/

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

lemma cusp_ne_A (c) : cusp c ≠ A := by cases c <;> decide

lemma cusp_or (i : Fin 3) : i = A ∨ ∃ c, i = cusp c := by
  fin_cases i
  · exact Or.inr ⟨false, rfl⟩
  · exact Or.inr ⟨true, rfl⟩
  · exact Or.inl rfl

/-- Center of an inner cuff. -/
def holeCenter : Bool → ℝ
  | false => 0
  | true => 1

/-- Radius of an inner cuff. -/
def holeRadius : Bool → ℝ
  | false => 1/64
  | true => 1/16

lemma holeRadius_pos (c) : 0 < holeRadius c := by cases c <;> norm_num [holeRadius]

lemma bound (z : ℂ) :
    ofComplex z ∈ pants.complement ↔ ‖z‖ ≤ 16 ∧ ∀ c, holeRadius c ≤ ‖z -
      PlanarSection.holeCenter c‖ := by
  rw [Pants.mem_iff]
  simp only [Bool.forall_bool, holeRadius, PlanarSection.holeCenter, Complex.ofReal_zero,
      Complex.ofReal_one, sub_zero]
  exact and_left_comm

lemma pantsCoords_le (x) : ‖baseCoord x‖ ≤ 16 := ((bound _).mp (baseCoord_mem x)).1

lemma pantsCoords_ge (x c) : holeRadius c ≤ ‖baseCoord x - PlanarSection.holeCenter c‖ :=
  ((bound _).mp (baseCoord_mem x)).2 c

def collarRadius (c : Bool) (t : ℝ) : ℝ := holeRadius c * Real.exp (thickness.width*t)

lemma collarRadius_pos (c t) : 0 < collarRadius c t := mul_pos (holeRadius_pos c) (Real.exp_pos _)

lemma collarRadius_mono (c) : StrictMono (collarRadius c) := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h thickness.positive))
    (holeRadius_pos c)

lemma collarRadius_zero (c) : collarRadius c 0 = holeRadius c := by simp [collarRadius]

lemma collarRadius_one (c) : collarRadius c 1 < 1/8 := by
  rw [collarRadius, mul_one, show Real.exp thickness.width = _ from breadth_eq]
  cases c <;> norm_num [holeRadius]

def holeCoords (c : Bool) (x : Circle × ℝ) : ℂ :=
  PlanarSection.holeCenter c + collarRadius c x.2 • (x.1 : ℂ)

lemma holeCoords_norm (c x) :
    ‖holeCoords c x - PlanarSection.holeCenter c‖ = collarRadius c x.2 := by
  rw [holeCoords, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (collarRadius_pos ..).le]
  simp

lemma holeCoords_inj (c) : Injective (holeCoords c) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ e
  obtain rfl : a = b := (collarRadius_mono c).injective
    (by simpa only [holeCoords_norm] using congrArg (fun z : ℂ => ‖z - PlanarSection.holeCenter c‖) e)
  exact Prod.ext (Subtype.ext
    (smul_right_injective ℂ (collarRadius_pos c a).ne' (add_left_cancel e))) rfl

lemma holeCoords_eq (c x) :
    holeCoords c x = PlanarSection.holeCenter c + holeRadius c • logPolar (x.1,
        thickness.width*x.2) := by
  rw [holeCoords, collarRadius, mul_smul]
  rfl

lemma holeCoords_positive (c) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation (holeCoords c) := by
  have p := Manifold.Orientation.positive_real_scale thickness.positive.ne'
  rw [Manifold.Orientation.withSign_yes _ thickness.positive] at p
  have q :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation (fun z => holeRadius c • z) :=
    Manifold.Orientation.positive_complex_mul (Complex.ofReal_ne_zero.mpr (holeRadius_pos c).ne')
  rw [show holeCoords c = (fun x => PlanarSection.holeCenter c + holeRadius c • logPolar
        (x.1, thickness.width*x.2)) from
    funext (holeCoords_eq c)]
  exact ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod p).comp <|
    Manifold.Orientation.positive_spin.comp (q.comp (Manifold.Orientation.positive_complex_add _))

lemma holeCoords_range (c) (z : ℂ) (hz : z-PlanarSection.holeCenter c ≠ 0) :
    z ∈ range (holeCoords c) := by
  obtain ⟨⟨x, a⟩, e⟩ := mem_range_logPolar ((holeRadius c)⁻¹ • (z-PlanarSection.holeCenter c))
    (smul_ne_zero (inv_ne_zero (holeRadius_pos c).ne') hz)
  use (x, a/thickness.width)
  rw [holeCoords_eq, mul_div_cancel₀ _ thickness.positive.ne', e,
      smul_inv_smul₀ (holeRadius_pos c).ne', add_sub_cancel]

lemma pantsCoords_cusp (c x h) :
    baseCoord (baseCollar (cusp c) x h) = holeCoords c (x, h.val) := by
  rw [holeCoords_eq]
  cases c
  · rw [PlanarSection.holeCenter, Complex.ofReal_zero, zero_add]; exact baseCoord_B ..
  · rw [PlanarSection.holeCenter, Complex.ofReal_one]; exact baseCoord_C ..

lemma pantsCoords_cusp_norm (c x h) :
    ‖baseCoord (baseCollar (cusp c) x h) - PlanarSection.holeCenter c‖ = collarRadius c h.val := by
  rw [pantsCoords_cusp, holeCoords_norm]

def inverseRadius (t : ℝ) : ℝ := (collarRadius true t)⁻¹

lemma inverseRadius_anti : StrictAnti inverseRadius := fun _ _ h =>
  (inv_lt_inv₀ (collarRadius_pos ..) (collarRadius_pos ..)).mpr (collarRadius_mono true h)

lemma inverseRadius_zero : inverseRadius 0 = 16 := by
  rw [inverseRadius, collarRadius_zero]; norm_num [holeRadius]

lemma inverseRadius_one : 8 < inverseRadius 1 := (lt_inv_comm₀ (by norm_num) (collarRadius_pos ..)).mpr <|
  (collarRadius_one true).trans_eq (by norm_num)

def outerCoords (x : Circle × ℝ) : ℂ := (holeCoords true x - PlanarSection.holeCenter true)⁻¹

lemma outerCoords_norm (x) : ‖outerCoords x‖ = inverseRadius x.2 := by
  rw [outerCoords, norm_inv, holeCoords_norm, inverseRadius]

lemma outerCoords_pos :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation outerCoords := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation (fun z => z-PlanarSection.holeCenter true) := by
    simpa only [sub_eq_neg_add] using Manifold.Orientation.positive_complex_add
      (-(PlanarSection.holeCenter true : ℂ))
  exact Manifold.Orientation.positive_of fun x => ((holeCoords_positive true).comp p).pointwise
    x |>.comp
    (Manifold.Orientation.positiveAt_reciprocal (norm_pos_iff.mp (by
      change 0 < ‖holeCoords true x - PlanarSection.holeCenter true‖
      rw [holeCoords_norm]; exact collarRadius_pos ..)))

lemma outerCoords_eq (x) : outerCoords x = inverseRadius x.2 • (x.1 : ℂ)⁻¹ := by
  rw [outerCoords, holeCoords, add_sub_cancel_left, inverseRadius,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, mul_inv]

lemma pantsCoords_A (x h) : baseCoord (baseCollar A x h) = outerCoords (x, h.val) := by
  rw [baseCoord_A, outerCoords, holeCoords_eq, add_sub_cancel_left]
  rfl

lemma pantsCoords_A_norm (x h) : ‖baseCoord (baseCollar A x h)‖ = inverseRadius h.val := by
  rw [pantsCoords_A, outerCoords_norm]

lemma pantsCoords_outer (z : ℂ) (hz : ‖z‖ = 16) : ∃ x, baseCoord (baseCollar A x 0) = z := by
  have h : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  obtain ⟨⟨x, t⟩, e⟩ := holeCoords_range true (z⁻¹+PlanarSection.holeCenter true) (by simpa)
  have g : outerCoords (x,t) = z := by rw [outerCoords,e,add_sub_cancel_right,inv_inv]
  obtain rfl : t = 0 := inverseRadius_anti.injective (by
    simpa only [outerCoords_norm, hz, inverseRadius_zero] using congrArg norm g)
  exact ⟨x, (pantsCoords_A x 0).trans g⟩

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere

/-! ## The vertical cut -/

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

def sideSign : Bool → ℝ
  | false => -1
  | true => 1

lemma sideSign_sq (b) : sideSign b * sideSign b = 1 := by cases b <;> norm_num [sideSign]

lemma sideSign_ne (b) : sideSign b ≠ 0 := by cases b <;> norm_num [sideSign]

lemma abs_sideSign (b) : |sideSign b| = 1 := by cases b <;> norm_num [sideSign]

def endDepth (b : Bool) (v : ℝ) : ℝ := 1-sideSign b*v

lemma endDepth_zero (b) : endDepth b (sideSign b) = 0 := by rw [endDepth, sideSign_sq, sub_self]

def intervalCollar : Bool → Half → ClosedBand
  | false => ClosedBand.left
  | true => ClosedBand.right

lemma intervalCollar_emb (b) : IsOpenEmbedding (intervalCollar b) := by
  cases b; exact ClosedBand.isOpenEmbedding_left; exact ClosedBand.isOpenEmbedding_right

lemma intervalCollar_zero (b) : (intervalCollar b 0).val = sideSign b := by
  cases b; exact ClosedBand.left_val; exact ClosedBand.right_val

lemma endDepth_intervalCollar (b t) : endDepth b (intervalCollar b t).val = t.val := by
  cases b
  · change 1 - -1 * (t.val-1) = _
    ring
  · rw [endDepth, intervalCollar, ClosedBand.right_apply, sideSign]; ring

def endHeight (b : Bool) (v : ℝ) := sideSign b * inverseRadius (endDepth b v)

lemma endHeight_tip (b) : endHeight b (sideSign b) = sideSign b * 16 := by
  rw [endHeight, endDepth_zero, inverseRadius_zero]

private lemma endHeight_extend (b) :
    ∃ p : Manifold.Collars.IncreasingDiffeo, endHeight b =ᶠ[𝓝 (sideSign b)] p := by
  have e :
      endHeight b = fun v => sideSign b * 16 * Real.exp (thickness.width*(sideSign b*v-1)) := by
    funext v
    rw [endHeight, inverseRadius, collarRadius, holeRadius, mul_inv, ← Real.exp_neg, endDepth,
      show -(thickness.width*(1-sideSign b*v)) = thickness.width*(sideSign b*v-1) by ring]
    ring
  rw [e]
  apply Manifold.Collars.IncreasingDiffeo.extend_germ
  · exact (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => by fun_prop)
  · rw [(((((hasDerivAt_id' _).const_mul _).sub_const _).const_mul _).exp.const_mul _).deriv,
        sideSign_sq, sub_self, mul_zero, Real.exp_zero]
    cases b <;> rw [sideSign] <;> linarith [thickness.positive]

private lemma exists_heightProfile :
    ∃ p : Manifold.Collars.IncreasingDiffeo, (p =ᶠ[𝓝 (0 : ℝ)] id) ∧ ∀ b,
      p =ᶠ[𝓝 (sideSign b)] endHeight b := by
  obtain ⟨l, ll⟩ := endHeight_extend false
  obtain ⟨r, rr⟩ := endHeight_extend true
  obtain ⟨m, a, b⟩ :=
    Manifold.Collars.IncreasingDiffeo.splice_germs l Manifold.Collars.IncreasingDiffeo.refl
    (by norm_num [sideSign] : sideSign false < 0) (by
      rw [← ll.eq_of_nhds, endHeight_tip]
      norm_num [sideSign, Manifold.Collars.IncreasingDiffeo.refl])
  obtain ⟨p, i, j, hi, hj, L, U⟩ := Manifold.Collars.IncreasingDiffeo.splice m r
    (by norm_num [sideSign] : 0 < sideSign true) (by
      rw [b.eq_of_nhds, ← rr.eq_of_nhds, endHeight_tip]
      norm_num [sideSign, Manifold.Collars.IncreasingDiffeo.refl])
  have g (x) (hx : x ≤ 0) : p =ᶠ[𝓝 x] m :=
    (eventually_lt_nhds (hx.trans_lt hi)).mono fun y hy => L y hy.le
  refine ⟨p, (g _ le_rfl).trans b, ?_⟩
  intro t; cases t
  · exact (g _ (by norm_num [sideSign])).trans (a.trans ll.symm)
  · exact EventuallyEq.trans ((eventually_gt_nhds hj).mono (fun y hy => U y hy.le) :
      p =ᶠ[𝓝 (sideSign true)] r) rr.symm

def heightProfile : Manifold.Collars.IncreasingDiffeo := exists_heightProfile.choose

lemma heightProfile_mid : heightProfile =ᶠ[𝓝 (0 : ℝ)] id := exists_heightProfile.choose_spec.1

lemma heightProfile_endHeight (b) : heightProfile =ᶠ[𝓝 (sideSign b)] endHeight b :=
  exists_heightProfile.choose_spec.2 b

lemma heightProfile_tip (b) : heightProfile (sideSign b) = sideSign b * 16 :=
  (heightProfile_endHeight b).eq_of_nhds.trans (endHeight_tip b)

lemma heightProfile_bot : heightProfile (-1) = -16 := by
  simpa [sideSign] using heightProfile_tip false

lemma heightProfile_top : heightProfile 1 = 16 := by simpa [sideSign] using heightProfile_tip true

lemma heightProfile_shut (v : ℝ) : |heightProfile v| ≤ 16 ↔ v ∈ ClosedBand := by
  rw [abs_le, ← heightProfile_bot, heightProfile.strict.le_iff_le,
    ← heightProfile_top, heightProfile.strict.le_iff_le]
  rfl

lemma heightProfile_band (v : ℝ) : |heightProfile v| < 16 ↔ v ∈ Band := by
  rw [abs_lt, ← heightProfile_bot, heightProfile.strict.lt_iff_lt,
    ← heightProfile_top, heightProfile.strict.lt_iff_lt]
  rfl

/-- At |y| > 12 starts to curve back toward the vertical diameter. -/
def horizontalShift (y : ℝ) := Real.smoothTransition (145 - y^2) / 2

lemma horizontalShift_diff : ContDiff ℝ ∞ horizontalShift :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).div_const _

lemma horizontalShift_bd (y) : |horizontalShift y| ≤ 1/2 := by
  rw [horizontalShift, abs_of_nonneg (div_nonneg (Real.smoothTransition.nonneg _) (by norm_num))]
  exact div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) (by norm_num)

lemma horizontalShift_half {y} (h : |y| ≤ 12) : horizontalShift y = 1/2 := by
  rw [horizontalShift, Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_abs y, abs_nonneg y])]

lemma horizontalShift_zero {y} (h : 13 ≤ |y|) : horizontalShift y = 0 := by
  rw [horizontalShift, Real.smoothTransition.zero_of_nonpos (by
    nlinarith [sq_abs y]), zero_div]

/-- Signed side of J. -/
def signedOffset (z : ℂ) := z.re - horizontalShift z.im

lemma signedOffset_con : Continuous signedOffset :=
  Complex.continuous_re.sub (horizontalShift_diff.continuous.comp Complex.continuous_im)

lemma signedOffset_real (x : ℝ) : signedOffset x = x - 1/2 := by
  rw [signedOffset, Complex.ofReal_re, Complex.ofReal_im, horizontalShift_half (by norm_num)]

lemma signedOffset_inner {z c} (h : ‖z - (PlanarSection.holeCenter c : ℂ)‖ ≤ 1/4) :
    0 < sideSign c * signedOffset z := by
  have i : |z.im| ≤ 1/4 := by simpa using (Complex.abs_im_le_norm _).trans h
  have r : |z.re - PlanarSection.holeCenter c| ≤ 1/4 := by simpa using (Complex.abs_re_le_norm _).trans h
  rw [signedOffset, horizontalShift_half (i.trans (by norm_num))]
  rw [abs_le] at r
  cases c <;> rw [sideSign] <;> rw [PlanarSection.holeCenter] at r <;> linarith

lemma signedOffset_cusp (c x t) :
    0 < sideSign c * signedOffset (baseCoord (baseCollar (cusp c) x t)) := by
  apply signedOffset_inner
  rw [pantsCoords_cusp_norm]
  exact (collarRadius_mono c t.prop.2).le.trans ((collarRadius_one c).le.trans (by norm_num))

lemma bound_ri (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  simpa using norm_add_le (z.re : ℂ) (z.im * Complex.I)

lemma signedOffset_outerBoundary (c) (z : ℂ) (hz : ‖z‖ = 16) :
    0 ≤ sideSign c * signedOffset z ↔ 0 ≤ sideSign c * z.re := by
  by_cases h : 13 ≤ |z.im|
  · rw [signedOffset, horizontalShift_zero h, sub_zero]
  have k : 2 < |z.re| := by linarith [bound_ri z]
  have m := abs_le.mp (horizontalShift_bd z.im)
  rw [signedOffset]
  cases c <;> rw [sideSign] <;> rcases lt_abs.mp k with k|k <;> constructor <;> intro <;> linarith

def dividingCurve (v : ℝ) : ℂ := ⟨horizontalShift (heightProfile v), heightProfile v⟩

lemma dividingCurve_signedOffset (v) : signedOffset (dividingCurve v) = 0 := sub_self _

lemma dividingCurve_inj : Injective dividingCurve :=
  fun _ _ e => heightProfile.inj (congrArg Complex.im e)

lemma dividingCurve_zero : dividingCurve 0 = 1/2 := by
  rw [dividingCurve, heightProfile_mid.eq_of_nhds, id_eq, horizontalShift_half (by norm_num)]
  exact Complex.ext (by simp) (by simp)

lemma dividingCurve_at {z} (hz : ‖z‖ ≤ 16) (hy : signedOffset z = 0) :
    ∃ v : ClosedBand, dividingCurve v.val = z := by
  obtain ⟨v, hv⟩ := heightProfile.onto z.im
  have h : v ∈ ClosedBand := (heightProfile_shut v).mp (by rw [hv]; exact (Complex.abs_im_le_norm z).trans hz)
  exact ⟨⟨v, h⟩, Complex.ext (show horizontalShift (heightProfile v) = z.re from by
    rw [hv]; exact (sub_eq_zero.mp hy).symm) hv⟩

lemma dividingCurve_inside {v} (hv : v ∈ Band) : ‖dividingCurve v‖ < 16 := by
  apply (bound_ri _).trans_lt
  change |horizontalShift (heightProfile v)| + |heightProfile v| < 16
  by_cases h : 13 ≤ |heightProfile v|
  · simpa [horizontalShift_zero h] using (heightProfile_band v).mpr hv
  · linarith [horizontalShift_bd (heightProfile v)]

lemma dividingCurve_clear (v c) : 1/4 < ‖dividingCurve v - PlanarSection.holeCenter c‖ := by
  by_contra! h
  simpa [dividingCurve_signedOffset] using signedOffset_inner h

end Decomposition.Western.PlanarSection

end

end OAI.Geometry.ExoticSphere
