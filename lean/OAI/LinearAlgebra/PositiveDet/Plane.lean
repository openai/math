import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy

/-!
Every orientation-preserving linear automorphism of the plane is joined smoothly to the identity
through maps with positive determinant.
-/

/-! ## Positive 2×2 conormal changes realized *smoothly* with full family -/

namespace OAI.LinearAlgebra.PositiveDet

noncomputable section
open scoped Manifold _root_.Topology ContDiff Matrix
open Manifold _root_.Topology TopologicalSpace Function Set Filter Metric

open OAI.Geometry.Skein.SeparatingCut Real

abbrev PlaneEnd := Geometry.Skein.Euclidean 2 →L[ℝ] Geometry.Skein.Euclidean 2

abbrev PlaneAut := Geometry.Skein.Euclidean 2 ≃L[ℝ] Geometry.Skein.Euclidean 2

private abbrev basis := PiLp.basisFun 2 ℝ (Fin 2)

def toMatrix (x : PlaneEnd) := LinearMap.toMatrix basis basis x.toLinearMap

namespace toMatrix

lemma det (x : PlaneEnd) : x.det = (toMatrix x).det :=
  (LinearMap.det_toMatrix basis x.toLinearMap).symm

private lemma add (x y : PlaneEnd) : toMatrix (x+y) = toMatrix x+toMatrix y :=
  (LinearMap.toMatrix basis basis).map_add x.toLinearMap y.toLinearMap

private lemma smul (x : PlaneEnd) (t : ℝ) : toMatrix (t•x) = t • toMatrix x :=
  (LinearMap.toMatrix basis basis).map_smul t x.toLinearMap

private lemma one : toMatrix 1 = 1 := LinearMap.toMatrix_id basis

private lemma mul (x y : PlaneEnd) : toMatrix (x*y) = toMatrix x*toMatrix y :=
  LinearMap.toMatrix_mul ..

private lemma neg (x : PlaneEnd) : toMatrix (-x)=-toMatrix x := map_neg _ x.toLinearMap

private lemma injective : Injective toMatrix := fun _x _y e => ContinuousLinearMap.ext fun _v =>
    DFunLike.congr_fun ((LinearMap.toMatrix basis basis).injective e) _

lemma det_add (a b : ℝ) (x : PlaneEnd) :
    (a • (1 : PlaneEnd)+b • x).det = a^2+b^2*x.det+a*b*(toMatrix x).trace := by
 rw [det, det x, add, smul, smul, one]; generalize toMatrix x = M; simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring

structure SmoothPathFromId (x : PlaneEnd) where
  path : ℝ→ PlaneEnd
  smooth : ContDiff ℝ ∞ path
  at_one : path 1 = x
  at_zero : path 0 = 1
  det_pos t : 0 < (path t).det
  eq_clamp t : path t = path (max 0 (min 1 t))

private def mulPath {x y : PlaneEnd} (X : SmoothPathFromId x) (Y : SmoothPathFromId y) :
    SmoothPathFromId (x*y) where
 path t := (X.path t).comp (Y.path t)
 smooth := X.smooth.clm_comp Y.smooth
 at_one := by rw [X.at_one,Y.at_one]; rfl
 at_zero := by rw [X.at_zero,Y.at_zero]; rfl
 det_pos t := by
   change 0 < LinearMap.det ((X.path t).toLinearMap ∘ₗ _); rw [LinearMap.det_comp (X.path t).toLinearMap (Y.path t).toLinearMap]; exact mul_pos (X.det_pos t) (Y.det_pos t)
 eq_clamp t := by nth_rw 1 [X.eq_clamp t, Y.eq_clamp t]

def interpolate (x : PlaneEnd) (t : ℝ) : PlaneEnd :=
  (1-smoothTransition t) • 1 + smoothTransition t • x

private def ofTraceNonneg (x : PlaneEnd) (hx : 0 < x.det) (u : 0 ≤ (toMatrix x).trace) :
    SmoothPathFromId x where
 path := toMatrix.interpolate x
 smooth := ((contDiff_const.sub smoothTransition.contDiff).smul contDiff_const).add (smoothTransition.contDiff.smul contDiff_const)
 at_one := by ext e : 1; simp [interpolate]
 at_zero := by ext e : 1; simp [interpolate]
 det_pos t := by
   rw [interpolate,det_add]; rcases eq_or_ne (smoothTransition t) 0 with h|h
   · simp [h]
   have ht : 0 < smoothTransition t := lt_of_le_of_ne (transition_mem t).1 (Ne.symm h)
   have i (t : ℝ) := sub_nonneg.mpr (transition_mem t).2
   exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _)
       (mul_pos (pow_pos ht _) hx)) (mul_nonneg (mul_nonneg (i t) ht.le) u)
 eq_clamp t := by
   rcases le_total 1 t with h|h
   · rw [min_eq_left h, max_eq_right (show (0 : ℝ) ≤ 1 from zero_le_one)]; unfold interpolate; rw [smoothTransition.one_of_one_le h, smoothTransition.one]
   rcases le_total t 0 with i|i
   · rw [min_eq_right h, max_eq_left i]; unfold interpolate; rw [smoothTransition.zero_of_nonpos i, smoothTransition.zero]
   rw [min_eq_right h, max_eq_right i]

private def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1;-1, 0]

private def quarterTurn : PlaneEnd :=
  LinearMap.toContinuousLinearMap ((LinearMap.toMatrix basis basis).symm quarterTurnMatrix)

private lemma matrix_quarterTurn : toMatrix quarterTurn = quarterTurnMatrix :=
  (LinearMap.toMatrix basis basis).apply_symm_apply _

private lemma quarterTurn_sq : quarterTurn*quarterTurn=-1 := by
  apply injective; rw [mul, matrix_quarterTurn, neg, one]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private def halfTurnPath : SmoothPathFromId (-1) :=
  quarterTurn_sq ▸ mulPath (x := quarterTurn) (y := quarterTurn) (ofTraceNonneg quarterTurn
      (by rw [det, matrix_quarterTurn]; simp [quarterTurnMatrix, Matrix.det_fin_two])
      (by rw [matrix_quarterTurn]; simp [quarterTurnMatrix, Matrix.trace_fin_two]))
    (ofTraceNonneg quarterTurn
      (by rw [det, matrix_quarterTurn]; simp [quarterTurnMatrix, Matrix.det_fin_two])
      (by rw [matrix_quarterTurn]; simp [quarterTurnMatrix, Matrix.trace_fin_two]))

theorem exists_path (x : PlaneEnd) (d : 0 < x.det) : Nonempty (SmoothPathFromId x) := by
 rcases le_or_gt 0 (toMatrix x).trace with h|h
 · exact ⟨ofTraceNonneg x d h⟩
 have hx : 0<(-x).det := by rw [det,neg,Matrix.det_neg]; simpa using det x ▸ d
 have hw : 0 ≤ (toMatrix (-x)).trace := by rw [neg, Matrix.trace_neg]; linarith
 exact ⟨(show - x*(-1) = x from by ext p : 1; simp) ▸ mulPath (ofTraceNonneg (-x) hx hw) halfTurnPath⟩

def equivOfDetPos (x : PlaneEnd) (h : 0 < x.det) : PlaneAut :=
  (LinearMap.equivOfIsUnitDet (f := x.toLinearMap)
      (isUnit_iff_ne_zero.mpr h.ne')).toContinuousLinearEquiv

@[simp] lemma equivOfDetPos_apply (x h z) : equivOfDetPos x h z = x z :=
  LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr h.ne') z

end toMatrix

end

end OAI.LinearAlgebra.PositiveDet
