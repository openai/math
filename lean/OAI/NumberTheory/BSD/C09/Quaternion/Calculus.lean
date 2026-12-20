module
public import OAI.NumberTheory.BSD.C09.Quaternion.Det
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
## Calculus on quaternionic Hermitian matrices

* Determinant is smooth on invertibles; its derivative there is the determinant
  times the inner product with the inverse. Smoothness uses the realification;
  to compute the derivative it then suffices to evaluate in rank-one directions,
  where the determinant lemma applies.
* Inverse on invertibles is smooth with derivative the negative congruence
  by the inverse.

"Smooth" lemmas allow `ContDiff` exponent ω (analytic).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace
open Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : WithTop ℕ∞}

namespace Matrix

theorem contDiffAt_qdet [DecidableEq ι] {A : Matrix ι ι ℍ} (ha : IsUnit A) :
    ContDiffAt ℝ n qdet A := by
  have hc (i j) : ContDiff ℝ n (fun B : Matrix ι ι ℍ => B.qreal i j) :=
    ((entryLinearMap ℝ ℝ i j).comp qrealLinear).toContinuousLinearMap.contDiff
  have hd : ContDiff ℝ n (fun B : Matrix ι ι ℍ => B.qreal.det) := by
    simp only [det_apply']
    fun_prop
  have h := det_qreal_ne_zero.mpr ha
  rw [funext qdet_def]
  exact (((hd.contDiffAt.norm ℝ h).sqrt (norm_ne_zero_iff.mpr h)).sqrt
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne')

end Matrix

namespace OAI.NumberTheory.BSD.QHerm

def mCLM : QHerm ι →L[ℝ] Matrix ι ι ℍ := mLinear.toContinuousLinearMap

@[simp] theorem mCLM_apply (A : QHerm ι) : mCLM A = A.m := rfl

@[fun_prop]
theorem contDiff_m : ContDiff ℝ n (m (ι := ι)) := (mCLM (ι := ι)).contDiff

private theorem exists_leftInverse_m :
    ∃ p : Matrix ι ι ℍ →L[ℝ] QHerm ι, ∀ A : QHerm ι, p A.m = A := by
  obtain ⟨p, hp⟩ := (mLinear (ι := ι)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr m_injective)
  exact ⟨p.toContinuousLinearMap, fun A => DFunLike.congr_fun hp A⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → QHerm ι}

theorem contDiffAt_iff_m {x : E} :
    ContDiffAt ℝ n f x ↔ ContDiffAt ℝ n (fun t => (f t).m) x := by
  refine ⟨fun h => contDiff_m.contDiffAt.comp _ h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := exists_leftInverse_m (ι := ι)
  rw [show f = p ∘ (fun t => (f t).m) from funext fun t => (hp _).symm]
  exact p.contDiff.contDiffAt.comp _ h

theorem contDiff_iff_m :
    ContDiff ℝ n f ↔ ContDiff ℝ n (fun t => (f t).m) := by
  simp only [contDiff_iff_contDiffAt, contDiffAt_iff_m]

theorem hasFDerivAt_iff_m {x : E} {f' : E →L[ℝ] QHerm ι} :
    HasFDerivAt f f' x ↔ HasFDerivAt (fun t => (f t).m) (mCLM.comp f') x := by
  refine ⟨fun h => (mCLM (ι := ι)).hasFDerivAt.comp _ h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := exists_leftInverse_m (ι := ι)
  rw [show f = p ∘ (fun t => (f t).m) from funext fun t => (hp _).symm,
    show f' = p.comp (mCLM.comp f') from ContinuousLinearMap.ext fun t => (hp _).symm]
  exact p.hasFDerivAt.comp _ h

end

theorem hasDerivAt_iff_m {f : ℝ → QHerm ι} {x} {f' : QHerm ι} :
    HasDerivAt f f' x ↔ HasDerivAt (fun t => (f t).m) f'.m x := by
  refine ⟨fun h => (mCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt _ h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := exists_leftInverse_m (ι := ι)
  rw [show f = p ∘ (fun t => (f t).m) from funext fun t => (hp _).symm, ← hp f']
  exact p.hasFDerivAt.comp_hasDerivAt _ h

section Det
variable {A : QHerm ι}

theorem contDiffAt_det [DecidableEq ι] (ha : IsUnit A.m) :
    ContDiffAt ℝ n det A :=
  (Matrix.contDiffAt_qdet ha).comp _ contDiff_m.contDiffAt

theorem PD.contDiffAt_det (ha : A.PD) : ContDiffAt ℝ n det A := by
  classical
  exact QHerm.contDiffAt_det ha.isUnit

variable [DecidableEq ι]

private theorem hasDerivAt_det_rankOne (ha : IsUnit A.m) (x : QCol ι) :
    HasDerivAt (fun t : ℝ => (A + t • rankOne x).det) (A.det * (A⁻¹).eval x) 0 := by
  have hd : HasDerivAt (fun t => 1 + t * (A⁻¹).eval x) ((A⁻¹).eval x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ((A⁻¹).eval x)).const_add 1
  apply (hd.const_mul A.det).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds
    (by simp : 0 < 1 + 0 * (A⁻¹).eval x))] with t ht
  change 0 < 1 + t * (A⁻¹).eval x at ht
  rw [det_add_smul_rankOne ha, abs_of_pos ht]

theorem hasFDerivAt_det (ha : IsUnit A.m) :
    HasFDerivAt det (A.det • innerSL ℝ A⁻¹) A := by
  obtain ⟨L, hL⟩ := (contDiffAt_det (n := 1) ha).differentiableAt (by simp)
  suffices L = A.det • innerSL ℝ A⁻¹ from this ▸ hL
  apply ContinuousLinearMap.ext_on (s := Set.range rankOne) (by
    rw [span_range_rankOne]; exact dense_univ)
  rintro _ ⟨x, rfl⟩
  change L (rankOne x) = A.det * ⟪A⁻¹, rankOne x⟫
  rw [inner_rankOne]
  have hv : HasDerivAt (fun t : ℝ => A + t • rankOne x) (rankOne x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (rankOne x)).const_add A
  apply HasDerivAt.unique _ (hasDerivAt_det_rankOne ha x)
  exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hL) hv

theorem PD.hasFDerivAt_det (ha : A.PD) :
    HasFDerivAt det (A.det • innerSL ℝ A⁻¹) A :=
  QHerm.hasFDerivAt_det ha.isUnit

theorem PD.hasDerivAt_det {f : ℝ → QHerm ι} {t} {f' : QHerm ι}
    (h : (f t).PD) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => (f u).det) ((f t).det * ⟪(f t)⁻¹, f'⟫) t :=
  h.hasFDerivAt_det.comp_hasDerivAt t hf

end Det

section Inv

def congCLM (M : Matrix κ ι ℍ) : QHerm ι →L[ℝ] QHerm κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.cong M
      map_add' := fun _ _ => cong_add ..
      map_smul' := fun _ _ => cong_smul .. }

@[simp] theorem congCLM_apply (M : Matrix κ ι ℍ) (A : QHerm ι) :
    congCLM M A = A.cong M := rfl

variable [DecidableEq ι] {A : QHerm ι}

private local instance : NormedRing (Matrix ι ι ℍ) :=
  { Matrix.frobeniusNormedAddCommGroup, Matrix.instRing with
    norm_mul_le := Matrix.frobenius_norm_mul_le }
private local instance : NormedAlgebra ℝ (Matrix ι ι ℍ) :=
  { Matrix.frobeniusNormedSpace, Matrix.instAlgebra with }

theorem contDiffAt_inv (ha : IsUnit A.m) :
    ContDiffAt ℝ n (·⁻¹) A :=
  contDiffAt_iff_m.mpr
    (ContDiffAt.comp (f := m) (g := Ring.inverse) A (contDiffAt_ringInverse ℝ ha.unit) contDiff_m.contDiffAt)

theorem hasFDerivAt_inv (ha : IsUnit A.m) :
    HasFDerivAt (·⁻¹) (-congCLM (A⁻¹).m) A := by
  rw [hasFDerivAt_iff_m]
  have hm : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℍ) (A⁻¹).m (A⁻¹).m) A.m := by
    rw [inv_m, show Ring.inverse A.m = _ from Ring.inverse_unit ha.unit]
    exact hasFDerivAt_ringInverse ha.unit
  have hh := hm.comp A (show HasFDerivAt m mCLM A from mCLM.hasFDerivAt)
  refine hh.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro B
  change -((A⁻¹).m * B.m * (A⁻¹).m) = -(B.cong (A⁻¹).m).m
  rw [cong_m, herm]

theorem PD.contDiffAt_inv (ha : A.PD) :
    ContDiffAt ℝ n (·⁻¹) A :=
  QHerm.contDiffAt_inv ha.isUnit

theorem PD.hasFDerivAt_inv (ha : A.PD) :
    HasFDerivAt (·⁻¹) (-congCLM (A⁻¹).m) A :=
  QHerm.hasFDerivAt_inv ha.isUnit

theorem PD.hasDerivAt_inv {f : ℝ → QHerm ι} {t} {f' : QHerm ι}
    (h : (f t).PD) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => (f u)⁻¹) (-f'.cong ((f t)⁻¹).m) t :=
  h.hasFDerivAt_inv.comp_hasDerivAt t hf

end Inv

end OAI.NumberTheory.BSD.QHerm
