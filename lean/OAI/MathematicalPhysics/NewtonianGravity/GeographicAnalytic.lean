module

public import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
public import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Spinorial geographic chart; analyticity

The `lift` chart on the spin double cover.
Analyticity for all geographic charts (including their readings in
appropriate domains).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section
namespace Geographic

open Center
open scoped FastNormed RealInnerProductSpace

variable {d : ℕ} (hd : d = 2 ∨ d = 3)

/-! ## Spinorial lift -/

section

open ContinuousLinearMap renaming map_zero → clm_zero, map_neg → clm_neg, map_smul → clm_smul

variable {w v : Spinor d} {c : Center d} {x : Rays d} {R : V d →L[ℝ] V d}

/-- Image domain of the spinorial chart. The last condition selects
positive angular momentum in the plane. -/
structure Liftable (x : Rays d) : Prop where
  isRays : IsRays x
  nonantipodal : 1 + ⟪x.1.1, x.2.1⟫ ≠ 0
  spin_ne : spin (totalJ x) x.1.1 ≠ 0
  positive : d = 2 → 0 < ⟪totalJ x, north d⟫

lemma Liftable.totalJ_ne (hx : Liftable x) : totalJ x ≠ 0 := by
  intro h
  apply hx.spin_ne
  rw [h, clm_zero]
  rfl

lemma inner_rotate (hr : IsOrth R) (x : Rays d) :
    ⟪(rotate R x).1.1, (rotate R x).2.1⟫ = ⟪x.1.1, x.2.1⟫ :=
  hr.inner_map_map ..

lemma spin_rotate (hr : IsOrth R) (x : Rays d) :
    spin (totalJ (rotate R x)) (rotate R x).1.1 = R (spin (totalJ x) x.1.1) := by
  rw [totalJ_rotate]
  exact hr.spin_wedgeMap ..

lemma Liftable.rot (hx : Liftable x) (hr : IsRot R) : Liftable (rotate R x) where
  isRays := hx.isRays.rotate hr.isOrth
  nonantipodal := by rw [inner_rotate hr.isOrth]; exact hx.nonantipodal
  spin_ne := by
    rw [spin_rotate hr.isOrth]
    intro h
    exact hx.spin_ne (hr.isOrth.injective (by rw [h, clm_zero]))
  positive hd := by
    subst d
    rw [totalJ_rotate, hr.wedgeMap_two, one_apply_eq_self]
    exact hx.positive rfl

lemma Liftable.geoOK (hx : Liftable x) {j : ℝ} (h : totalJ x = j • north d) :
    GeoOK x := by
  refine ⟨hx.isRays, ?_, hx.nonantipodal⟩
  intro he
  exact hx.spin_ne (by rw [h, clm_smul, smul_apply, he, smul_zero])

lemma LiftOK.neg (hw : LiftOK w c) : LiftOK (-w) c :=
  ⟨neg_ne_zero.mpr hw.1, by rw [Spinor.I_neg]; exact hw.2⟩

include hd

lemma GeoOK.liftable (hx : GeoOK x) {j : ℝ} (hj : 0 < j)
    (h : totalJ x = j • north d) : Liftable x where
  isRays := hx.1
  nonantipodal := hx.2.2
  spin_ne := by
    rw [h, clm_smul, smul_apply]
    exact smul_ne_zero hj.ne' hx.2.1
  positive _ := by
    rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_north hd, one_pow, mul_one]
    exact hj

lemma totalJ_lift (hw : LiftOK w c) : totalJ (lift w c) = w.J := by
  rw [lift, totalJ_rotate, totalJ_reduced hd hw.2, clm_smul]
  rfl

lemma liftable_lift (hw : LiftOK w c) : Liftable (lift w c) :=
  ((geoOK_reduced hd hw.2 0).liftable hd (Spinor.I_pos hw.1)
    (totalJ_reduced hd hw.2 0)).rot (Spinor.isRot_frame hd hw.1)

lemma lift_mul (hu : v.dot v = 1) (w : Spinor d) (c) :
    lift (v.mul w) c = rotate v.frame (lift w c) := by
  rw [lift, lift, Spinor.frame_mul hd, Spinor.I_mul hd, hu, one_mul, rotate_mul]

lemma lift_yaw (θ : ℝ) (w : Spinor d) (c) :
    lift (Spinor.yaw θ w) c = rotate w.frame (reduced θ w.I c) := by
  rw [lift, Spinor.frame_yaw hd, Spinor.I_yaw hd, rotate_mul,
    ← reduced_azimuth hd]

lemma lift_neg (w : Spinor d) (c) : lift (-w) c = lift w c := by
  rw [lift, lift, Spinor.frame_neg hd, Spinor.I_neg]

lemma Liftable.exists_align (hx : Liftable x) :
    ∃ R : V d →L[ℝ] V d, IsRot R ∧
      totalJ (rotate R x) = ‖totalJ x‖ • north d := by
  rcases hd with rfl | rfl
  · have h := hx.positive rfl
    rw [inner_biv_two, north_two_apply, mul_one] at h
    exact ⟨1, IsRot.one, by
      rw [rotate_one, norm_biv_two, abs_of_pos h]
      exact biv_two_eq _⟩
  · obtain ⟨R, hR, he⟩ := exists_isRot_map (Or.inr rfl)
      (x := unitDir (totalJ x)) (norm_unitDir hx.totalJ_ne) (norm_north (Or.inr rfl))
    refine ⟨R, hR, ?_⟩
    rw [totalJ_rotate, hR.wedgeMap_three, ← he, ← clm_smul, norm_smul_unitDir]

lemma Liftable.exists_lift (hx : Liftable x) : ∃ w c, LiftOK w c ∧ lift w c = x := by
  obtain ⟨R, hR, hJ⟩ := hx.exists_align hd
  have hg := (hx.rot hR).geoOK hJ
  have hj := norm_pos_iff.mpr hx.totalJ_ne
  obtain ⟨θ₀, hθ₀⟩ := exists_longitudeOK hd hg.2.1
  obtain ⟨hc, he⟩ := reduced_readZ hd hg hJ (fun _ => hj.ne') hθ₀
  let θ := longitude θ₀ (rotate R x).1.1
  obtain ⟨w, hw, hf, hI⟩ := Spinor.exists_frame_I hd
    (hR.vadj.mul (isRot_azimuth hd θ)) hj
  refine ⟨w, readZ (rotate R x).1.1 (rotate R x).2, ⟨hw, by rwa [hI]⟩, ?_⟩
  rw [lift, hf, hI, rotate_mul, ← reduced_azimuth hd, he,
    ← rotate_mul, hR.isOrth.vadj_mul, rotate_one]

lemma readFrame_map (hr : IsRot R) (n : V d) (j) :
    readFrame (R n) (wedgeMap R j) = R * readFrame n j := by
  have ho := hr.isOrth
  simp only [readFrame, ho.spin_wedgeMap, ho.unitDir_map,
    ho.isOrth_wedgeMap.unitDir_map, ← clm_neg, hr.mkFrame_map hd]

lemma readFrame_rotate (hr : IsRot R) (x : Rays d) :
    readFrame (rotate R x).1.1 (totalJ (rotate R x)) =
      R * readFrame x.1.1 (totalJ x) := by
  rw [totalJ_rotate]
  exact readFrame_map hd hr ..

lemma readFrame_reduced_zero {j} (hj : 0 < j) (hc : ReducedOK j c) :
    readFrame (reduced 0 j c).1.1 (totalJ (reduced 0 j c)) = 1 := by
  have he : unitDir (spin (j • north d) (reduced 0 j c).1.1) = axis d 1 := by
    rw [clm_smul, smul_apply, unitDir_smul hj, reduced, full_fst, spin_north_attFrame hd,
      unitDir_smul (fullOK_reducedAtt hd hc _).cos_pos,
      unitDir_eq_self (norm_attFrame_axis_one hd _), attFrame,
      pair1_reducedAtt hd, frame_axis_one hd]
    rw [azimuth_zero, one_apply_eq_self]
  rw [totalJ_reduced hd hc, readFrame]
  simp only [he, unitDir_smul hj, unitDir_eq_self (norm_north hd)]
  rw [spin_north_axis_one, neg_neg, mkFrame_axes hd]
  omega

lemma readFrame_lift (hw : LiftOK w c) :
    readFrame (lift w c).1.1 (totalJ (lift w c)) = w.frame := by
  rw [lift, readFrame_rotate hd (Spinor.isRot_frame hd hw.1),
    readFrame_reduced_zero hd (Spinor.I_pos hw.1) hw.2, mul_one]

lemma rotate_vadj_frame_lift (hw : LiftOK w c) :
    rotate (vadj w.frame) (lift w c) = reduced 0 w.I c := by
  rw [lift, ← rotate_mul, (Spinor.isRot_frame hd hw.1).isOrth.vadj_mul, rotate_one]

lemma liftInv_lift (hw : LiftOK w c) (w₀ : Spinor d) :
    liftInv w₀ (lift w c) = (w₀.read w.frame w.I, c) := by
  simp only [liftInv, readFrame_lift hd hw, rotate_vadj_frame_lift hd hw, readZ_reduced hd hw.2]
  rw [totalJ_lift hd hw, Spinor.norm_J hd]

lemma liftInv_lift_pos (hw : LiftOK w c) {w₀ : Spinor d} (h : 0 < w₀.dot w) :
    liftInv w₀ (lift w c) = (w, c) := by
  rw [liftInv_lift hd hw, Spinor.read_frame hd h]

lemma lift_eq_lift_iff {b : Center d} (hw : LiftOK w c) (hv : LiftOK v b) :
    lift w c = lift v b ↔ (w = v ∨ w = -v) ∧ c = b := by
  constructor
  · intro h
    refine ⟨Spinor.eq_or_neg hd ?_ ?_, ?_⟩
    · rw [← readFrame_lift hd hw, h, readFrame_lift hd hv]
    · rw [← Spinor.norm_J hd w, ← totalJ_lift hd hw, h, totalJ_lift hd hv, Spinor.norm_J hd]
    · have hi := congrArg (liftInv w) h
      rw [liftInv_lift hd hw, liftInv_lift hd hv] at hi
      exact congrArg Prod.snd hi
  · rintro ⟨rfl|rfl, rfl⟩
    · rfl
    · exact lift_neg hd ..

lemma Liftable.geoOK_readFrame (hx : Liftable x) :
    GeoOK (rotate (vadj (readFrame x.1.1 (totalJ x))) x) := by
  obtain ⟨w, c, hw, rfl⟩ := hx.exists_lift hd
  rw [readFrame_lift hd hw, rotate_vadj_frame_lift hd hw]
  exact geoOK_reduced hd hw.2 _

lemma lift_liftInv (hx : Liftable x) {w₀ : Spinor d} (hw₀ : w₀ ≠ 0)
    (h : cayleyDen (readFrame x.1.1 (totalJ x) * vadj w₀.frame) ≠ 0) :
    LiftOK (liftInv w₀ x).1 (liftInv w₀ x).2 ∧
      0 < w₀.dot (liftInv w₀ x).1 ∧
      lift (liftInv w₀ x).1 (liftInv w₀ x).2 = x := by
  obtain ⟨w, c, hw, rfl⟩ := hx.exists_lift hd
  rw [readFrame_lift hd hw, Spinor.cayleyDen_frame_rel_ne_iff hd hw₀ hw.1] at h
  rcases h.lt_or_gt with h|h
  · have hp : 0 < w₀.dot (-w) := by rw [clm_neg]; exact neg_pos.mpr h
    rw [← lift_neg hd, liftInv_lift_pos hd hw.neg hp]
    exact ⟨hw.neg, hp, rfl⟩
  · rw [liftInv_lift_pos hd hw h]
    exact ⟨hw, h, rfl⟩

end

/-! ## Analyticity -/

open scoped FastRotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {n : E → V d} {y : E → Ray d} {z : E → Rays d}
variable {s c : E → Center d} {w : E → Spinor d}
variable {θ φ j u : E → ℝ} {J : E → Biv d}

private lemma arc (hu : AnalyticAt ℝ u x) (h : |u x| < 1) :
    AnalyticAt ℝ (fun t => Real.arcsin (u t)) x := by
  obtain ⟨ha, hb⟩ := abs_lt.mp h
  exact AnalyticAt.fun_comp
    (Real.contDiffAt_arcsin ha.ne' hb.ne).analyticAt hu

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngTotalJ (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun t => totalJ (z t)) x := by
  unfold totalJ
  exact (AnalyticAt.ngBilinear (hf := AnalyticAt.ngFst (AnalyticAt.ngFst hz)) wedge
    (AnalyticAt.ngSnd (AnalyticAt.ngFst hz))).fun_add
    (AnalyticAt.ngBilinear (hf := AnalyticAt.ngFst (AnalyticAt.ngSnd hz)) wedge
      (AnalyticAt.ngSnd (AnalyticAt.ngSnd hz)))

variable {R : E → V d →L[ℝ] V d}

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngMapRay (hR : AnalyticAt ℝ R x)
    (hy : AnalyticAt ℝ y x) :
    AnalyticAt ℝ (fun t => mapRay (R t) (y t)) x := by
  simp only [mapRay_apply]
  exact (AnalyticAt.ngClmApply hR (AnalyticAt.ngFst hy)).prod
    (AnalyticAt.ngClmApply hR (AnalyticAt.ngSnd hy))

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngRotate (hR : AnalyticAt ℝ R x)
    (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun t => rotate (R t) (z t)) x := by
  simp only [rotate_apply]
  exact (AnalyticAt.ngMapRay hR (AnalyticAt.ngFst hz)).prod (AnalyticAt.ngMapRay hR (AnalyticAt.ngSnd hz))

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngArea (hc : AnalyticAt ℝ c x) :
    AnalyticAt ℝ (fun t => area d (c t)) x := by
  have h₁ := AnalyticAt.ngClm hc (pair1 d)
  have h₂ := AnalyticAt.ngClm hc (pair2 d)
  unfold area
  exact ((AnalyticAt.ngFst h₁).fun_mul (AnalyticAt.ngSnd h₂)).fun_sub
    ((AnalyticAt.ngFst h₂).fun_mul (AnalyticAt.ngSnd h₁))

/-! ### Stereographic -/

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngStereoDen (hn : AnalyticAt ℝ n x) :
    AnalyticAt ℝ (fun t => stereoDen (n t)) x := by
  unfold stereoDen
  exact analyticAt_const.fun_add (AnalyticAt.ngNormSq hn).div_const

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngStereoDir {q : E → V (d - 1)} (hq :
    AnalyticAt ℝ q x) :
    AnalyticAt ℝ (fun t => stereoDir d (q t)) x := by
  unfold stereoDir
  refine AnalyticAt.fun_sub ?_ analyticAt_const
  exact AnalyticAt.ngSmul ((AnalyticAt.ngStereoDen hq).inv (stereoDen_ne _))
    (analyticAt_const.fun_add (AnalyticAt.ngClm hq _))

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngStereo (hc : AnalyticAt ℝ c x) :
    AnalyticAt ℝ (fun t => stereo (c t)) x := by
  have hq := AnalyticAt.ngClm hc (qq d)
  have hp := AnalyticAt.ngClm hc (pp d)
  have hn := AnalyticAt.ngStereoDir hq
  simp only [stereo]
  refine hn.prod (AnalyticAt.ngSmul (AnalyticAt.ngStereoDen hq) ((AnalyticAt.ngClm hp _).fun_sub ?_))
  exact AnalyticAt.ngSmul (AnalyticAt.ngInner hq hp).div_const (hn.fun_add analyticAt_const)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngStereoQ (hn : AnalyticAt ℝ n x)
    (h : 1 + ⟪axis d 0, n x⟫ ≠ 0) :
    AnalyticAt ℝ (fun t => stereoQ (n t)) x := by
  unfold stereoQ
  exact AnalyticAt.ngSmul (analyticAt_const.fun_div
    (analyticAt_const.fun_add (AnalyticAt.ngInner analyticAt_const hn)) h) (AnalyticAt.ngClm hn _)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngStereoInv (hy : AnalyticAt ℝ y x)
    (h : 1 + ⟪axis d 0, (y x).1⟫ ≠ 0) :
    AnalyticAt ℝ (fun t => stereoInv (y t)) x := by
  have hq := AnalyticAt.ngStereoQ (AnalyticAt.ngFst hy) h
  simp only [stereoInv]
  refine AnalyticAt.ngClm ?_ (toQP d).symm.toContinuousLinearMap
  refine hq.prod (AnalyticAt.ngSmul ((AnalyticAt.ngStereoDen hq).inv (stereoDen_ne _)) ?_)
  exact (AnalyticAt.ngClm (AnalyticAt.ngSnd hy) _).fun_sub
    (AnalyticAt.ngSmul (AnalyticAt.ngInner (AnalyticAt.ngSnd hy) analyticAt_const).div_const hq)

/-! ### Attitude -/

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngFrame (hθ : AnalyticAt ℝ θ x) (hφ :
    AnalyticAt ℝ φ x) :
    AnalyticAt ℝ (fun t => frame d (θ t) (φ t)) x := by
  unfold frame azimuth
  exact (AnalyticAt.ngTurn analyticAt_const hθ).fun_mul (AnalyticAt.ngTurn analyticAt_const hφ.neg)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngAttFrame (hs : AnalyticAt ℝ s x) :
    AnalyticAt ℝ (fun t => attFrame (s t)) x := by
  unfold attFrame
  exact AnalyticAt.ngFrame (AnalyticAt.ngFst (AnalyticAt.ngClm hs _))
    (AnalyticAt.ngFst (AnalyticAt.ngClm hs _))

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngAttBodyJ (hs : AnalyticAt ℝ s x)
    (hu : AnalyticAt ℝ u x)
    (h : FullOK (s x)) :
    AnalyticAt ℝ (fun t => attBodyJ (s t) (u t)) x := by
  have hb := AnalyticAt.ngClm hs (pair2 d)
  simp only [attBodyJ]
  refine ((AnalyticAt.ngSmul hu analyticAt_const).fun_sub (AnalyticAt.ngSmul (AnalyticAt.ngSnd hb)
    analyticAt_const)).fun_add
    (AnalyticAt.ngSmul ?_ analyticAt_const)
  exact ((AnalyticAt.ngSnd (AnalyticAt.ngClm hs _)).fun_sub
    ((Real.analyticAt_sin.fun_comp (AnalyticAt.ngFst hb)).fun_mul hu)).fun_div
    (Real.analyticAt_cos.fun_comp (AnalyticAt.ngFst hb)) h.cos_pos.ne'

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngAttJ (hs : AnalyticAt ℝ s x) (hu :
    AnalyticAt ℝ u x)
    (h : FullOK (s x)) :
    AnalyticAt ℝ (fun t => attJ (s t) (u t)) x := by
  unfold attJ
  exact AnalyticAt.ngClmApply ((analyticAt_wedgeMap _).fun_comp (AnalyticAt.ngAttFrame hs))
    (AnalyticAt.ngAttBodyJ hs hu h)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngLatitude (hn : AnalyticAt ℝ n x)
    (h : |⟪axis d 2, n x⟫| < 1) :
    AnalyticAt ℝ (fun t => latitude (n t)) x :=
  arc (AnalyticAt.ngInner analyticAt_const hn) h

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngLongitude (hθ : AnalyticAt ℝ θ x)
    (hn : AnalyticAt ℝ n x)
    (h : LongitudeOK (θ x) (n x)) :
    AnalyticAt ℝ (fun t => longitude (θ t) (n t)) x := by
  have hv : AnalyticAt ℝ (fun t => azimuth d (-(θ t)) (n t)) x :=
    AnalyticAt.ngClmApply (AnalyticAt.ngTurn analyticAt_const hθ.neg) hn
  have hq := (AnalyticAt.ngInner (analyticAt_const (v := axis d 1)) hv).fun_div
    (AnalyticAt.ngInner analyticAt_const hv) (ne_of_gt h)
  exact hθ.fun_add (Real.contDiff_arctan.contDiffAt.analyticAt.fun_comp hq)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngReadAtt (hθ : AnalyticAt ℝ θ x)
    (hn : AnalyticAt ℝ n x) (hJ : AnalyticAt ℝ J x)
    (ha : |⟪axis d 2, n x⟫| < 1) (h : LongitudeOK (θ x) (n x)) :
    AnalyticAt ℝ (fun t => readAtt (θ t) (n t) (J t)) x := by
  have hl := AnalyticAt.ngLatitude hn ha
  have ho := AnalyticAt.ngLongitude hθ hn h
  simp only [readAtt]
  refine AnalyticAt.ngClm ((ho.prod (AnalyticAt.ngInner hJ analyticAt_const)).prod (hl.prod ?_)) _
  exact (AnalyticAt.ngInner hJ
    (AnalyticAt.ngClmApply ((analyticAt_wedgeMap _).fun_comp (AnalyticAt.ngFrame ho hl))
      analyticAt_const)).neg

/-! ### Full and reduced charts -/

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngBody (hs : AnalyticAt ℝ s x) (hc :
    AnalyticAt ℝ c x)
    (h : FullOK (s x)) :
    AnalyticAt ℝ (fun t => body (s t) (c t)) x := by
  have hy := AnalyticAt.ngStereo hc
  simp only [body]
  refine (analyticAt_const.prod ?_).prod hy
  exact AnalyticAt.ngBilinear (hf := ((AnalyticAt.ngAttBodyJ hs (AnalyticAt.ngArea hc) h).fun_sub
    (AnalyticAt.ngBilinear (hf := AnalyticAt.ngFst hy) wedge (AnalyticAt.ngSnd hy)))) spin
      analyticAt_const

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngFull (hs : AnalyticAt ℝ s x) (hc :
    AnalyticAt ℝ c x)
    (h : FullOK (s x)) :
    AnalyticAt ℝ (fun t => full (s t) (c t)) x := by
  simp only [full_def]
  exact AnalyticAt.ngRotate (AnalyticAt.ngAttFrame hs) (AnalyticAt.ngBody hs hc h)

include hd

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngReducedAtt (hθ : AnalyticAt ℝ θ x)
    (hj : AnalyticAt ℝ j x)
    (hu : AnalyticAt ℝ u x) (h : d = 3 → |u x| < |j x|) :
    AnalyticAt ℝ (fun t => reducedAtt d (θ t) (j t) (u t)) x := by
  rcases hd with rfl|rfl
  · exact hθ.prod hj
  · have hz := abs_pos.mp ((abs_nonneg _).trans_lt (h rfl))
    unfold reducedAtt
    exact AnalyticAt.ngClm ((hθ.prod hj).prod
      ((arc (hu.fun_div hj hz) (div_small (h rfl))).prod analyticAt_const)) _

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngReduced (hθ : AnalyticAt ℝ θ x)
    (hj : AnalyticAt ℝ j x)
    (hc : AnalyticAt ℝ c x) (h : ReducedOK (j x) (c x)) :
    AnalyticAt ℝ (fun t => reduced (θ t) (j t) (c t)) x := by
  unfold reduced
  exact AnalyticAt.ngFull (AnalyticAt.ngReducedAtt hd hθ hj (AnalyticAt.ngArea hc) h) hc
    (fullOK_reducedAtt hd h _)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngFullInv (hθ : AnalyticAt ℝ θ x)
    (hz : AnalyticAt ℝ z x)
    (hg : GeoOK (z x)) (h : LongitudeOK (θ x) (z x).1.1) :
    AnalyticAt ℝ (fun t => fullInv (θ t) (z t)) x := by
  let a t := readAtt (θ t) (z t).1.1 (totalJ (z t))
  have ha : AnalyticAt ℝ a x := AnalyticAt.ngReadAtt hθ (AnalyticAt.ngFst (AnalyticAt.ngFst hz))
    (AnalyticAt.ngTotalJ hz)
    (abs_inner_axis_two_lt_one hd hg.1.1.1 hg.2.1) h
  have hm := AnalyticAt.ngMapRay (AnalyticAt.ngClm (AnalyticAt.ngAttFrame ha) vadj) (AnalyticAt.ngSnd hz)
  change AnalyticAt ℝ (fun t => (a t, stereoInv
    (mapRay (vadj (attFrame (a t))) (z t).2))) x
  refine ha.prod (AnalyticAt.ngStereoInv hm ?_)
  simp only [mapRay_apply, vadj_inner_right, a]
  rw [attFrame_readAtt_axis hd hg.1.1.1 h]
  exact hg.2.2

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngGeoFrame (hn : AnalyticAt ℝ n x)
    (h : spin (north d) (n x) ≠ 0) :
    AnalyticAt ℝ (fun t => geoFrame (n t)) x := by
  unfold geoFrame
  exact AnalyticAt.ngMkFrame hn
    ((analyticAt_unitDir h).fun_comp (f := fun t => spin (north d) (n t)) (AnalyticAt.ngClm hn _)) hd

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngReadZ (hn : AnalyticAt ℝ n x) (hy :
    AnalyticAt ℝ y x)
    (hu : ‖n x‖ = 1) (hne : spin (north d) (n x) ≠ 0)
    (h : 1 + ⟪n x, (y x).1⟫ ≠ 0) :
    AnalyticAt ℝ (fun t => readZ (n t) (y t)) x := by
  simp only [readZ_def]
  refine AnalyticAt.ngStereoInv (AnalyticAt.ngMapRay
    (AnalyticAt.ngClm (AnalyticAt.ngGeoFrame hd hn hne) vadj) hy) ?_
  simp only [mapRay_apply, vadj_inner_right]
  rwa [geoFrame_axis hd hu hne]

/-! ### Spinorial lift -/

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngLift (hw : AnalyticAt ℝ w x) (hc :
    AnalyticAt ℝ c x)
    (h : LiftOK (w x) (c x)) :
    AnalyticAt ℝ (fun t => lift (w t) (c t)) x := by
  unfold lift
  exact AnalyticAt.ngRotate ((Spinor.analyticAt_frame hd h.1).fun_comp hw)
    (AnalyticAt.ngReduced hd analyticAt_const ((Spinor.analyticAt_I _).fun_comp hw) hc h.2)

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngReadFrame (hn : AnalyticAt ℝ n x)
    (hJ : AnalyticAt ℝ J x)
    (h : spin (J x) (n x) ≠ 0) :
    AnalyticAt ℝ (fun t => readFrame (n t) (J t)) x := by
  have he := (analyticAt_unitDir h).fun_comp (f := fun t => spin (J t) (n t))
    (AnalyticAt.ngBilinear (hf := hJ) spin hn)
  have hj : J x ≠ 0 := by intro hj; apply h; rw [hj, map_zero]; rfl
  simp only [readFrame]
  exact AnalyticAt.ngMkFrame (AnalyticAt.ngBilinear (hf := ((analyticAt_unitDir hj).fun_comp hJ)) spin
    he).neg he hd

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.ngLiftInv (hw : AnalyticAt ℝ w x)
    (hz : AnalyticAt ℝ z x)
    (hw₀ : w x ≠ 0) (hx : Liftable (z x))
    (h : cayleyDen (readFrame (z x).1.1 (totalJ (z x)) * vadj (w x).frame) ≠ 0) :
    AnalyticAt ℝ (fun t => liftInv (w t) (z t)) x := by
  have hr := AnalyticAt.ngReadFrame hd (AnalyticAt.ngFst (AnalyticAt.ngFst hz))
    (AnalyticAt.ngTotalJ hz) hx.spin_ne
  have hg := hx.geoOK_readFrame hd
  have hy := AnalyticAt.ngRotate (AnalyticAt.ngClm hr vadj) hz
  simp only [liftInv]
  exact (AnalyticAt.ngSpinorRead hd hw hr (AnalyticAt.ngNorm (AnalyticAt.ngTotalJ hz) hx.totalJ_ne) hw₀ h
    (norm_pos_iff.mpr hx.totalJ_ne)).prod
    (AnalyticAt.ngReadZ hd (AnalyticAt.ngFst (AnalyticAt.ngFst hy)) (AnalyticAt.ngSnd hy) hg.1.1.1
      hg.2.1 hg.2.2)

/-! ### Chart domains -/

open Filter Topology

omit hd

lemma analyticAt_stereo (c : Center d) : AnalyticAt ℝ stereo c := AnalyticAt.ngStereo analyticAt_id

lemma analyticAt_full {s c : Center d} (h : FullOK s) :
    AnalyticAt ℝ (fun p => full p.1 p.2) (s, c) :=
  AnalyticAt.ngFull (AnalyticAt.ngFst analyticAt_id) (AnalyticAt.ngSnd analyticAt_id) h

lemma isOpen_fullOK (d) : IsOpen {s : Center d | FullOK s} :=
  isOpen_lt (pair2 d).continuous.fst.abs continuous_const

lemma FullOK.eventually {s : Center d} (h : FullOK s) : ∀ᶠ s' in 𝓝 s, FullOK s' :=
  (isOpen_fullOK d).mem_nhds h

lemma isOpen_longitudeOK (d) (θ₀) : IsOpen {n : V d | LongitudeOK θ₀ n} :=
  isOpen_lt continuous_const (continuous_const.inner (azimuth _ _).continuous)

lemma LongitudeOK.eventually {θ₀} {n : V d} (h : LongitudeOK θ₀ n) :
    ∀ᶠ n' in 𝓝 n, LongitudeOK θ₀ n' :=
  (isOpen_longitudeOK ..).mem_nhds h

lemma isOpen_reducedOK (d) : IsOpen {p : ℝ × Center d | ReducedOK p.1 p.2} := by
  have ha : Continuous (area d) :=
    continuous_iff_continuousAt.mpr fun _ => (AnalyticAt.ngArea analyticAt_id).continuousAt
  unfold ReducedOK
  by_cases h : d = 3
  · simp only [h, forall_const]
    exact isOpen_lt (ha.comp continuous_snd).abs continuous_fst.abs
  · simp [h]

lemma ReducedOK.eventually {p : Pair} {c : Center d} (h : ReducedOK p.2 c) :
    ∀ᶠ q in 𝓝 (p, c), ReducedOK q.1.2 q.2 :=
  ((isOpen_reducedOK d).preimage (continuous_fst.snd.prodMk continuous_snd)).mem_nhds h

lemma isOpen_liftOK (d) : IsOpen {p : Spinor d × Center d | LiftOK p.1 p.2} := by
  have hI : Continuous (Spinor.I (d := d)) :=
    continuous_iff_continuousAt.mpr fun _ => (Spinor.analyticAt_I _).continuousAt
  exact (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_reducedOK d).preimage ((hI.comp continuous_fst).prodMk continuous_snd))

lemma LiftOK.eventually {w : Spinor d} {c} (h : LiftOK w c) :
    ∀ᶠ p in 𝓝 (w, c), LiftOK p.1 p.2 :=
  (isOpen_liftOK d).mem_nhds h

include hd

lemma analyticAt_fullInv {z : Rays d} {θ₀} (hg : GeoOK z) (h : LongitudeOK θ₀ z.1.1) :
    AnalyticAt ℝ (fullInv θ₀) z :=
  AnalyticAt.ngFullInv hd analyticAt_const analyticAt_id hg h

lemma analyticAt_reduced {p : Pair} {c : Center d} (h : ReducedOK p.2 c) :
    AnalyticAt ℝ (fun q => reduced q.1.1 q.1.2 q.2) (p, c) :=
  AnalyticAt.ngReduced hd (AnalyticAt.ngFst (AnalyticAt.ngFst analyticAt_id))
    (AnalyticAt.ngSnd (AnalyticAt.ngFst analyticAt_id)) (AnalyticAt.ngSnd analyticAt_id) h

lemma analyticAt_lift {w : Spinor d} {c} (h : LiftOK w c) :
    AnalyticAt ℝ (fun p => lift p.1 p.2) (w, c) :=
  AnalyticAt.ngLift hd (AnalyticAt.ngFst analyticAt_id) (AnalyticAt.ngSnd analyticAt_id) h

lemma analyticAt_liftInv {w : Spinor d} {c} (h : LiftOK w c) :
    AnalyticAt ℝ (liftInv w) (lift w c) := by
  refine AnalyticAt.ngLiftInv hd analyticAt_const analyticAt_id h.1 (liftable_lift hd h) ?_
  rw [readFrame_lift hd h, Spinor.cayleyDen_frame_rel_ne_iff hd h.1 h.1]
  exact (Spinor.dot_self_pos h.1).ne'

lemma liftInv_eventually {w : Spinor d} {c} (h : LiftOK w c) :
    ∀ᶠ p in 𝓝 (w, c), liftInv w (lift p.1 p.2) = p := by
  have hc : Continuous (fun p : Spinor d × Center d => w.dot p.1) :=
    (w.dot).continuous.comp continuous_fst
  have he : ∀ᶠ p in 𝓝 (w, c), 0 < w.dot p.1 :=
    (isOpen_lt continuous_const hc).mem_nhds (Spinor.dot_self_pos h.1)
  filter_upwards [h.eventually, he] with p hp hd'
  exact liftInv_lift_pos hd hp hd'

end Geographic

end

end

end OAI.MathematicalPhysics.NewtonianGravity
