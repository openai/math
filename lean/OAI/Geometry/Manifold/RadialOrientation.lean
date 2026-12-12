import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Manifold.TorusGluing

/-!
Determinants compute orientation signs for radial and angular coordinate maps.
-/

namespace OAI.Geometry.Manifold.Orientation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Surface

lemma positive_real_add (a : ℝ) :
    PreservesOrientation realOrientation realOrientation (fun x => a+x) :=
  positive_real (contDiff_const.add contDiff_id) (fun _ => by simp)

lemma positive_real_scale {a : ℝ} (ha : a ≠ 0) :
    PreservesOrientation realOrientation (withSign (0 < a) realOrientation) (fun x => a*x) := by
  unfold withSign; split_ifs with h
  · exact positive_real (contDiff_const.mul contDiff_id)
      (fun _ => by simpa [deriv_const_mul_field] using h)
  exact negative_real (contDiff_const.mul contDiff_id)
    (fun _ => by simpa [deriv_const_mul_field] using lt_of_le_of_ne (le_of_not_gt h) ha)

private lemma orient_circ :
    ∃ w : Orientation.Field smoothCircle, PreservesOrientation realOrientation w Circle.exp := by
  apply orientation_descends_single _ isLocalDiffeomorph_circle_exp Circle.exp_surjective
  intro x y e
  refine ((positive_real_add (y - x)).pointwise x).orientationsAgree (sub_add_cancel y x) ?_
  exact Eventually.of_forall (fun z => by
    rw [comp_apply, Circle.exp_add, Circle.exp_sub, e, div_self', one_mul])

def circleOrientation : Orientation.Field smoothCircle := orient_circ.choose

lemma positive_circ : PreservesOrientation realOrientation circleOrientation Circle.exp :=
  orient_circ.choose_spec

lemma positive_rotation (y : Circle) :
    PreservesOrientation circleOrientation circleOrientation (y * ·) := by
  apply positive_circ.of_comp_right Circle.exp_surjective
  obtain ⟨a, rfl⟩ := Circle.exp_surjective y
  have e : (Circle.exp a * ·) ∘ Circle.exp = Circle.exp ∘ (a + ·) :=
    funext fun _ => (Circle.exp_add ..).symm
  rw [e]
  exact (positive_real_add a).comp positive_circ

lemma positive_circ_zpow {n : ℤ} (hn : n ≠ 0) :
    PreservesOrientation circleOrientation (withSign (0 < n) circleOrientation) (· ^ n) := by
  apply positive_circ.of_comp_right Circle.exp_surjective
  have e : (fun x : Circle => x ^ n) ∘ Circle.exp = Circle.exp ∘ ((n : ℝ) * ·) :=
    funext fun x => by rw [comp_apply,comp_apply,← zsmul_eq_mul,Circle.exp_zsmul]
  rw [e, withSign_congr _ (0 < (n : ℝ)) (by simp)]
  exact (positive_real_scale (by exact_mod_cast hn)).comp (positive_circ.signed _)

lemma negative_reflect_circ :
    PreservesOrientation circleOrientation circleOrientation.neg Inv.inv := by
  have h := positive_circ_zpow (n := -1) (by decide)
  simp only [zpow_neg_one] at h
  exact h

section vector
open Module
variable {n m : ℕ}
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

abbrev VectorSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : finrank ℝ E = n) : OpenManifold n := ⟨E, SmoothStructure.self E e⟩

abbrev finrank_eq_of_basis (b : Basis (Fin n) ℝ E) : finrank ℝ E = n :=
  (finrank_eq_card_basis b).trans (Fintype.card_fin n)

def basisOrientation (b : Basis (Fin n) ℝ E) :
    Orientation.Field (VectorSpace E (finrank_eq_of_basis b)) :=
  AtlasOrientation.ofLocal (finrank_eq_of_basis b) (fun _ => b.orientation)
    (by
      intro x
      refine ⟨x, mem_extChartAt_source _, Eventually.of_forall fun y h => ?_⟩
      rw [AtlasOrientation.map_toChart_self]
      have e : toChart h = .refl ℝ E := by
        apply DFunLike.ext
        intro v
        exact DFunLike.congr_fun ((toChart_eq_mfderiv h).trans mfderiv_id) v
      rw [e]
      exact map_id b.orientation)

lemma positiveAt_axis {b : Basis (Fin n) ℝ E} {c : Basis (Fin n) ℝ F} {f : E → F} {x}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (L : E ≃L[ℝ] F) (D : fderiv ℝ f x = L)
    (h : (b.map L.toLinearEquiv).orientation = c.orientation) :
    PreservesOrientationAt (basisOrientation b) (basisOrientation c) f x := by
  have r :
      (SmoothStructure.self E (finrank_eq_of_basis b)).LocalDiffeoAt
        (SmoothStructure.self F (finrank_eq_of_basis c)) f x :=
    SmoothStructure.localDiffeoAt_of_mfderiv (hf.mono fun _ hy => hy.contMDiffAt)
      ⟨L, (mfderiv_eq_fderiv.trans D).symm⟩
  refine ⟨r, ?_⟩
  have e : AtlasOrientation.derivativeEquiv r = L :=
    DFunLike.ext _ _ fun v => DFunLike.congr_fun (mfderiv_eq_fderiv.trans D) v
  rw [AtlasOrientation.PreservesAt, e]
  exact (RightFirst.shift_basis b L).trans h

lemma positive_axis_linear {b : Basis (Fin n) ℝ E} {c : Basis (Fin n) ℝ F}
    (L : E ≃L[ℝ] F)
    (h : (b.map L.toLinearEquiv).orientation = c.orientation) :
    PreservesOrientation (basisOrientation b) (basisOrientation c) L :=
  positive_of fun _ => positiveAt_axis (Eventually.of_forall fun _ => L.contDiff.contDiffAt)
    L L.hasFDerivAt.fderiv h

lemma axis_signed {b : Basis (Fin n) ℝ E} {f : E → E} {x}
    (r : (SmoothStructure.self E (finrank_eq_of_basis b)).LocalDiffeoAt
        (SmoothStructure.self E (finrank_eq_of_basis b)) f x) :
    PreservesOrientationAt (basisOrientation b)
      (withSign (0 < (fderiv ℝ f x).det) (basisOrientation b)) f x := by
  refine ⟨r, ?_⟩
  let L : E ≃L[ℝ] E := AtlasOrientation.derivativeEquiv r
  have e : L.toLinearEquiv.toLinearMap = (fderiv ℝ f x).toLinearMap :=
    DFunLike.ext _ _ fun v => DFunLike.congr_fun mfderiv_eq_fderiv v
  change map L n b.orientation = _
  rw [RightFirst.shift_basis]
  unfold withSign
  split_ifs with h
  · change _ = b.orientation
    rw [Basis.orientation_comp_linearEquiv_eq_iff_det_pos, e]
    exact h
  change _ = -b.orientation
  rw [← b.orientation_ne_iff_eq_neg, Ne, Basis.orientation_comp_linearEquiv_eq_iff_det_pos, e]
  exact h

lemma positiveAt_axis_signed (b : Basis (Fin n) ℝ E) {f : E → E} {x}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) {d : ℝ}
    (D : (fderiv ℝ f x).det = d) (hd : d ≠ 0) :
    PreservesOrientationAt (basisOrientation b) (withSign (0 < d) (basisOrientation b)) f x := by
  subst d
  exact axis_signed (SmoothStructure.localDiffeoAt_of_mfderiv (hf.mono fun _ hy => hy.contMDiffAt)
    ⟨((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv,
     (mfderiv_eq_fderiv (f := f)).symm⟩)

lemma positive_axis_signed (b : Basis (Fin n) ℝ E) (L : E →L[ℝ] E) {d : ℝ}
    (D : L.det = d) (hd : d ≠ 0) :
    PreservesOrientation (basisOrientation b) (withSign (0 < d) (basisOrientation b)) L :=
  positive_of fun _ => positiveAt_axis_signed b
    (Eventually.of_forall fun _ => L.contDiff.contDiffAt)
    (by rw [L.hasFDerivAt.fderiv]; exact D) hd

lemma positive_axis_prod (b : Basis (Fin m) ℝ E) (c : Basis (Fin n) ℝ F) :
    PreservesOrientation (leftFirst (basisOrientation b) (basisOrientation c))
      (basisOrientation (LeftFirst.frame b c)) id := by
  let p := LeftFirst.frame b c
  have r :
      ((SmoothStructure.self E (finrank_eq_of_basis b)).prod (SmoothStructure.self F
            (finrank_eq_of_basis c))).LocalDiffeo
      (SmoothStructure.self _ (finrank_eq_of_basis p)) id := by
    suffices IsLocalDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, E × F) ∞ (id : E × F → _) from this
    erw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (SmoothStructure.self _ (finrank_eq_of_basis p)).id_local

  refine ⟨r, fun x => ?_⟩
  have e : AtlasOrientation.derivativeEquiv (r x) = .refl ℝ (E × F) := by
    apply DFunLike.ext
    intro v
    have d : (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, E × F)
        (id : E × F → _) x : (E × F) →L[ℝ] E × F) = .id ℝ (E × F) := by
      erw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact mfderiv_id (I := 𝓘(ℝ, E × F)) (M := E × F)
    exact DFunLike.congr_fun d v
  rw [AtlasOrientation.PreservesAt, e]
  have eq := leftFirst_basis (b := b) (c := c)
    (u := basisOrientation b) (v := basisOrientation c) (x := x.1) (y := x.2) rfl rfl
  exact (map_id _).trans eq

end vector

open Module

abbrev pairBasis : Basis (Fin 2) ℝ (ℝ × ℝ) :=
  LeftFirst.frame realBasis realBasis

lemma pairBasis_fst : pairBasis 0 = (1, 0) := by
  have h := LeftFirst.frame_left realBasis realBasis 0
  simp [realBasis] at h
  exact h

lemma pairBasis_snd : pairBasis 1 = (0, 1) := by
  have h := LeftFirst.frame_right realBasis realBasis 0
  simp [realBasis] at h
  exact h

def complexOrientation : Orientation.Field smoothPlane := basisOrientation Complex.basisOneI

lemma pair_complex :
    pairBasis.map Complex.equivRealProdCLM.symm.toLinearEquiv = Complex.basisOneI := by
  apply DFunLike.ext; intro i
  fin_cases i <;> simp [pairBasis_fst, pairBasis_snd, Complex.equivRealProdCLM_symm_apply]

lemma positive_complex :
    PreservesOrientation (leftFirst realOrientation realOrientation) complexOrientation
      Complex.equivRealProdCLM.symm :=
  (positive_axis_prod realBasis realBasis).comp
    (positive_axis_linear _ (congrArg Basis.orientation pair_complex))

lemma det_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma det_holo {f : ℂ → ℂ} {x d}
    (df : HasDerivAt f d x) : (fderiv ℝ f x).det = Complex.normSq d := by
  rw [det_complex, (df.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [Complex.normSq_apply]

lemma positiveAt_holo {f : ℂ → ℂ} {x d}
    (hf : AnalyticAt ℂ f x) (df : HasDerivAt f d x) (nz : d ≠ 0) :
    PreservesOrientationAt complexOrientation complexOrientation f x := by
  have pos := Complex.normSq_pos.mpr nz
  have h := positiveAt_axis_signed Complex.basisOneI
    (hf.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ)
    (det_holo df) pos.ne'
  rw [withSign_yes _ pos] at h
  exact h

lemma positiveAt_reciprocal {x : ℂ} (hz : x ≠ 0) :
    PreservesOrientationAt complexOrientation complexOrientation Inv.inv x :=
  positiveAt_holo (analyticAt_inv hz) (hasDerivAt_inv hz) (by simp [hz])

lemma positive_complex_add (a : ℂ) :
    PreservesOrientation complexOrientation complexOrientation (a + ·) :=
  positive_of fun x =>
    positiveAt_holo (analyticAt_const.add analyticAt_id)
      ((hasDerivAt_id x).const_add a) one_ne_zero

lemma positive_complex_mul {a : ℂ} (ha : a ≠ 0) :
    PreservesOrientation complexOrientation complexOrientation (a * ·) :=
  positive_of fun x =>
    positiveAt_holo (analyticAt_const.mul analyticAt_id)
      ((hasDerivAt_id x).const_mul a) (by simpa)

lemma positive_complex_exp :
    PreservesOrientation complexOrientation complexOrientation Complex.exp :=
  positive_of fun x =>
    positiveAt_holo analyticAt_cexp (Complex.hasDerivAt_exp x) (Complex.exp_ne_zero x)

lemma negative_complex_conj :
    PreservesOrientation complexOrientation complexOrientation.neg Complex.conjCLE := by
  have h := positive_axis_signed Complex.basisOneI
    Complex.conjCLE.toContinuousLinearMap (d := -1) (by rw [det_complex]; simp) (by norm_num)
  rw [withSign_no _ (by norm_num)] at h
  exact h

lemma positive_spin :
    PreservesOrientation (rightFirst circleOrientation realOrientation) complexOrientation
      logPolar := by
  apply (positive_circ.prod (.identity realOrientation)).of_comp_right
    (Circle.exp_surjective.prodMap surjective_id)
  have e : logPolar ∘ Prod.map Circle.exp id =
      Complex.exp ∘ Complex.equivRealProdCLM.symm ∘ Prod.swap := by
    funext x
    change Real.exp x.2 • ((Circle.exp x.1 : Circle) : ℂ) = _
    rw [comp_apply, comp_apply, Complex.equivRealProdCLM_symm_apply,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.real_smul]
    rfl
  rw [e]
  exact (positive_swap_tail_head realOrientation realOrientation).comp
    (positive_complex.comp positive_complex_exp)

lemma positiveAt_polar (x : Circle) {r : ℝ} (hr : 0 < r) :
    PreservesOrientationAt (rightFirst circleOrientation realOrientation) complexOrientation
      (fun z : Circle × ℝ => z.2 • (z.1 : ℂ)) (x, r) := by
  have exp : PreservesOrientation realOrientation realOrientation Real.exp :=
    positive_real Real.contDiff_exp (fun z => by simp [Real.exp_pos])
  obtain ⟨t, rfl⟩ : r ∈ range Real.exp := ⟨_, Real.exp_log hr⟩
  exact (((PreservesOrientation.identity circleOrientation).prod exp).pointwise
      (x, t)).of_comp_right (positive_spin.pointwise (x, t))

open TorusGluing

/-- Torus orientation (first then second circle). -/
def torusOrientation : Orientation.Field smoothTorus :=
  leftFirst circleOrientation circleOrientation

namespace TorusMap

def exp (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

lemma positive_exp : PreservesOrientation complexOrientation torusOrientation exp :=
  (positive_complex.inverse Complex.equivRealProdCLM.apply_symm_apply
      Complex.equivRealProdCLM.symm.surjective).comp
    (positive_circ.leftProd positive_circ)

lemma exp_surjective : Surjective exp :=
  (Circle.exp_surjective.prodMap Circle.exp_surjective).comp
    Complex.equivRealProdCLM.surjective

variable (a b c d : ℤ)

def matrix : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((a • Complex.reCLM + b • Complex.imCLM).prod
     (c • Complex.reCLM + d • Complex.imCLM))

lemma matrix_re (z) : (matrix a b c d z).re = a • z.re + b • z.im := by
  simp [matrix, Complex.equivRealProdCLM_symm_apply]

lemma matrix_im (z) : (matrix a b c d z).im = c • z.re + d • z.im := by
  simp [matrix, Complex.equivRealProdCLM_symm_apply]

lemma matrix_det : (matrix a b c d).det = ↑(a*d-b*c) := by
  simp [det_complex, matrix_re, matrix_im]

lemma signed (nz : a*d-b*c ≠ 0) :
    PreservesOrientation torusOrientation (withSign (0 < a*d-b*c) torusOrientation)
      (fun z => (z.1^a * z.2^b, z.1^c * z.2^d)) := by
  apply positive_exp.of_comp_right exp_surjective
  have e : (fun z : Circle × Circle => (z.1^a * z.2^b, z.1^c * z.2^d)) ∘ exp =
      exp ∘ matrix a b c d := by
    funext x
    simp only [exp, comp_apply, matrix_re, matrix_im, Circle.exp_add, Circle.exp_zsmul]
  erw [e, withSign_congr _ (0 < ((a*d-b*c : ℤ) : ℝ)) (by norm_cast)]
  exact (positive_axis_signed Complex.basisOneI _ (matrix_det ..) (by exact_mod_cast nz)).comp
    (positive_exp.signed _)

end TorusMap

lemma signed_turn (P : TorusMatrix) :
    PreservesOrientation torusOrientation (withSign (0 < P.det) torusOrientation) P.act :=
  TorusMap.signed _ _ _ _ (by
    have h := P.det_sq
    intro e
    rw [e, zero_mul] at h
    exact zero_ne_one h)

lemma positive_turn {P : TorusMatrix} (h : 0 < P.det) :
    PreservesOrientation torusOrientation torusOrientation P.act := by
  simpa only [withSign_yes _ h] using signed_turn P

lemma negative_turn {P : TorusMatrix} (h : P.det < 0) :
    PreservesOrientation torusOrientation torusOrientation.neg P.act := by
  simpa only [withSign_no _ h.not_gt] using signed_turn P

end

end OAI.Geometry.Manifold.Orientation
