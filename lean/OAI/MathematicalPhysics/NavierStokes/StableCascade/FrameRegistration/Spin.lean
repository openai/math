module

public import OAI.Analysis.AsymptoticField.Vacuum
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameDefinition
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Pose matrices

Our coordinates for positive similarities use a Cayley spin, a
positive length and a translation (so use spin 0, length 1,
translation 0 for the identity). We do not need a global chart on the
rotation group. This avoids a payload constrained to rotations for
chamber probes and game stages; it also keeps kinematics explicit.
The formulas make sense for unrestricted parameters.

* `Sim`: coordinate tuple (no restrictions; we impose positivity when needed)
* `cay`: matrix rotation, `dcay`: derivative
* `lin`, `dlin`: linear part of a chart, derivative
* `Raw.rot`, `Raw.lin`, `Raw.dlin`: Euclidean versions

Vectors in chart **parameters** are triples, matching Pose.Vec. Thus
in raw spatial calculations convert a translation with `WithLp.toLp 2`.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField
open scoped Matrix FastCol FastVector

section Matrix

variable {R : Type} [Field R]

abbrev Triple (R : Type) := Fin 3 → R
abbrev Sim (R : Type) := Triple R × R × Triple R

def den (p : Triple R) : Matrix (Fin 3) (Fin 3) R :=
  1 - (2 : R)⁻¹ • crossHat p

/-- Cayley rotation. -/
def cay (p : Triple R) : Matrix (Fin 3) (Fin 3) R :=
  (2 : R) • (den p)⁻¹ - 1

def dcay (p v : Triple R) : Matrix (Fin 3) (Fin 3) R :=
  (den p)⁻¹ * crossHat v * (den p)⁻¹

/-- Linear part of a chart. -/
def lin (p : Sim R) := p.2.1 • cay p.1

def dlin (p v : Sim R) := v.2.1 • cay p.1 + p.2.1 • dcay p.1 v.1

attribute [local simp] crossHat_zero transpose_crossHat

@[simp] theorem den_zero : den (0 : Triple R) = 1 := by simp [den]

@[simp] theorem cay_zero : cay (0 : Triple R) = 1 := by simp [cay, two_smul]

@[simp] theorem dcay_at_zero (v : Triple R) : dcay 0 v = crossHat v := by simp [dcay]

@[simp] theorem dcay_zero (p : Triple R) : dcay p 0 = 0 := by simp [dcay]

@[simp] theorem lin_id (c : Triple R) : lin (0, 1, c) = 1 := by simp [lin]

@[simp] theorem dlin_zero (p : Sim R) : dlin p 0 = 0 := by simp [dlin]

theorem dlin_id (c : Triple R) (v : Sim R) : dlin (0, 1, c) v = v.2.1 • 1 + crossHat v.1 := by
  simp [dlin]

/-! ### Algebra of rotations -/

private theorem det_one_sub (p : Triple R) :
    (1 - crossHat p).det = 1 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  simp [crossHat, Matrix.det_fin_three]
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem one_le_det_den (p : Triple R) : 1 ≤ (den p).det := by
  have e : crossHat ((2 : R)⁻¹ • p) = (2 : R)⁻¹ • crossHat p :=
    map_smul crossHatLinear (2 : R)⁻¹ p
  rw [den, ← e, det_one_sub]
  exact le_add_of_nonneg_right (by positivity)

theorem det_den_ne (p : Triple R) : (den p).det ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (one_le_det_den p))

theorem den_mul_cay (p : Triple R) : den p * cay p = (den p)ᵀ := by
  rw [cay, mul_sub, mul_smul_comm, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (det_den_ne p)), mul_one]
  simp [den, two_smul, sub_eq_add_neg]
  abel

theorem cay_mul_den (p : Triple R) : cay p * den p = (den p)ᵀ := by
  rw [← den_mul_cay, cay, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  have h := isUnit_iff_ne_zero.mpr (det_den_ne p)
  rw [Matrix.mul_nonsing_inv _ h, Matrix.nonsing_inv_mul _ h, mul_one, one_mul]

theorem cay_det (p : Triple R) : (cay p).det = 1 := by
  apply mul_left_cancel₀ (det_den_ne p)
  rw [← Matrix.det_mul, den_mul_cay, Matrix.det_transpose, mul_one]

theorem cay_orth (p : Triple R) : (cay p)ᵀ * cay p = 1 := by
  have hd := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_den_ne p))
  calc
    _ = ((cay p)ᵀ * (cay p * den p)) * (den p)⁻¹ := by simp [mul_assoc, hd]
    _ = _ := by
      rw [cay_mul_den, ← Matrix.transpose_mul, den_mul_cay, Matrix.transpose_transpose, hd]

theorem lin_det (p : Sim R) : (lin p).det = p.2.1 ^ 3 := by simp [lin, cay_det]

end Matrix

namespace Raw

def rot (p : Triple ℝ) : Mat 3 3 := matEquiv (cay p)
def lin (p : Sim ℝ) : Mat 3 3 := matEquiv (FrameRegistration.lin p)
def dlin (p v : Sim ℝ) : Mat 3 3 := matEquiv (FrameRegistration.dlin p v)

theorem lin_eq (p : Sim ℝ) : lin p = p.2.1 • rot p.1 := by
  unfold lin rot FrameRegistration.lin
  rw [map_smul]

@[simp] theorem rot_zero : rot 0 = 1 := by
  apply matEquiv.symm.injective
  simp [rot]

@[simp] theorem lin_id (c) : lin (0, 1, c) = 1 :=
  matEquiv.symm.injective (by simp [lin])
@[simp] theorem dlin_zero (p) : dlin p 0 = 0 := by simp [dlin]

theorem rot_det (p) : (rot p).det = 1 := by simp [det_eq, rot, cay_det]
theorem lin_det (p) : (lin p).det = p.2.1 ^ 3 := by simp [det_eq, lin, FrameRegistration.lin_det]

theorem rot_orth (p) : transp (rot p) * rot p = 1 := by
  apply matEquiv.symm.injective
  simp [rot, cay_orth]

theorem rot_isRot (p) : IsRot (rot p) where
  norm x := by
    apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [← dot_self, ← dot_transp, ← mul_apply_eq_comp, rot_orth]
    exact dot_self x
  cross x y := by
    rw [← cof_cross, cof]
    have hd : adjug (rot p) = transp (rot p) := by
      apply left_inv_eq_right_inv (rot_orth p) _ |>.symm
      rw [mul_adjug, rot_det, one_smul]
    rw [hd, transp_transp]

/-! ### Real calculus -/

open scoped Matrix.Norms.Operator FastNormed

private def rawHat : Triple ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  crossHatLinear.toContinuousLinearMap

private lemma den_unit (p : Triple ℝ) : IsUnit (den p) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_den_ne p))

variable {n : WithTop ℕ∞}

private lemma cinv : ContDiff ℝ n (fun p : Triple ℝ => (den p)⁻¹) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse, contDiff_iff_contDiffAt]
  intro p
  refine ContDiffAt.comp (f := den) (g := Ring.inverse) p ?_ ?_
  · exact contDiffAt_ringInverse ℝ (den_unit p).unit
  · change ContDiffAt ℝ n (fun q => 1 - (2 : ℝ)⁻¹ • rawHat q) p
    fun_prop

theorem contDiff_cay : ContDiff ℝ n (cay (R := ℝ)) :=
  ((contDiff_const (c := (2 : ℝ))).smul cinv).sub contDiff_const

private def toMat : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap matEquiv.toLinearMap

@[fun_prop]
theorem contDiff_rot : ContDiff ℝ n rot :=
  toMat.contDiff.comp contDiff_cay

@[fun_prop]
theorem contDiff_lin : ContDiff ℝ n lin := by
  conv => arg 3; change fun p => lin p; ext p; rw [lin_eq]
  fun_prop

variable {s : Set ℝ} {t : ℝ}

private lemma cay_deriv {p : ℝ → Triple ℝ} {v} (hp : HasDerivWithinAt p v s t) :
    HasDerivWithinAt (fun u => cay (p u)) (dcay (p t) v) s t := by
  have hd : HasDerivWithinAt (fun u => den (p u)) (-((2 : ℝ)⁻¹ • crossHat v)) s t :=
    ((rawHat.hasFDerivAt.comp_hasDerivWithinAt _ hp).const_smul (2 : ℝ)⁻¹).const_sub 1
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (den_unit (p t)).unit
  have h := ((hi.comp_hasDerivWithinAt _ hd).const_smul (2 : ℝ)).sub_const 1
  simp only [cay, dcay, Matrix.nonsing_inv_eq_ringInverse, ← Ring.inverse_unit,
    IsUnit.unit_spec, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    neg_mul, mul_neg, neg_neg, mul_smul_comm, smul_mul_assoc, smul_smul] at h ⊢
  rw [mul_inv_cancel₀ two_ne_zero, one_smul] at h
  exact h

theorem lin_deriv {p : ℝ → Sim ℝ} {v} (hp : HasDerivWithinAt p v s t) :
    HasDerivWithinAt (fun u => lin (p u)) (dlin (p t) v) s t := by
  have h : HasDerivWithinAt (fun u => FrameRegistration.lin (p u))
    (FrameRegistration.dlin (p t) v) s t := by
    rw [FrameRegistration.dlin, add_comm]
    have h₁ := (ContinuousLinearMap.fst ℝ (Triple ℝ) _).hasFDerivAt.comp_hasDerivWithinAt _ hp
    have h₂ := (ContinuousLinearMap.snd ℝ (Triple ℝ) _).hasFDerivAt.comp_hasDerivWithinAt _ hp
    exact ((ContinuousLinearMap.fst ℝ ℝ (Triple ℝ)).hasFDerivAt.comp_hasDerivWithinAt _ h₂).smul
      (cay_deriv h₁)
  exact toMat.hasFDerivAt.comp_hasDerivWithinAt _ h

lemma dlin_eq (p v : Sim ℝ) : dlin p v = fderiv ℝ lin p v := by
  have h : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have f := (contDiff_lin (n := 1)).differentiable one_ne_zero
  have e := (hasDerivWithinAt_univ.mp (lin_deriv h.hasDerivWithinAt)).unique
    ((f _).hasFDerivAt.comp_hasDerivAt _ h)
  simpa only [zero_smul, add_zero] using e

end Raw

/-! ### Valuation calculus -/

open scoped Matrix.Norms.Elementwise

variable [Scale]

section Representatives

variable {p v : AsymptoticVector3} {p₀ v₀ : RepresentativeSequence (Triple ℝ)}

theorem represents_crossHat (hp : Represents p₀ p) :
    Represents (fun i => crossHat (p₀ i)) (crossHat p) := by
  intro a b
  simp only [crossHat, Matrix.of_apply]
  split_ifs
  · exact Represents.zero
  · exact (hp _).neg
  · exact hp _

private theorem represents_one : Represents
    (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) (1 : AsymptoticMatrix3) := by
  simpa [MRep] using MRep.one (d := 3)

theorem represents_den (hp : Represents p₀ p) : Represents (fun i => den (p₀ i)) (den p) :=
  represents_one.sub (((Represents.ofNat 2).inv two_ne_zero).smul (represents_crossHat hp))

private theorem represents_denInv (hp : Represents p₀ p) :
    Represents (fun i => (den (p₀ i))⁻¹) (den p)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((represents_den hp).det.inv (det_den_ne _)).smul (represents_den hp).adjugate

theorem represents_cay (hp : Represents p₀ p) : Represents (fun i => cay (p₀ i)) (cay p) :=
  ((Represents.ofNat 2).smul (represents_denInv hp)).sub represents_one

theorem represents_rot (hp : Represents p₀ p) : MRep (fun i => Raw.rot (p₀ i)) (cay p) := by
  simp only [MRep, Raw.rot, LinearEquiv.symm_apply_apply]
  exact represents_cay hp

theorem represents_dcay (hp : Represents p₀ p) (hv : Represents v₀ v) :
    Represents (fun i => dcay (p₀ i) (v₀ i)) (dcay p v) :=
  ((represents_denInv hp).matMul (represents_crossHat hv)).matMul (represents_denInv hp)

end Representatives

theorem represents_lin {p : Sim 𝓡} {p₀ : RepresentativeSequence (Sim ℝ)} (hp : Represents p₀ p) :
    MRep (fun i => Raw.lin (p₀ i)) (lin p) := by
  simp only [MRep, Raw.lin, LinearEquiv.symm_apply_apply]
  exact hp.snd.fst.smul (represents_cay hp.fst)

theorem represents_dlin {p v : Sim 𝓡} {p₀ v₀ : RepresentativeSequence (Sim ℝ)}
    (hp : Represents p₀ p) (hv : Represents v₀ v) :
    MRep (fun i => Raw.dlin (p₀ i) (v₀ i)) (dlin p v) := by
  simp only [MRep, Raw.dlin, LinearEquiv.symm_apply_apply]
  exact (hv.snd.fst.smul (represents_cay hp.fst)).add
    (hp.snd.fst.smul (represents_dcay hp.fst hv.fst))

@[fun_prop] theorem regular_den : Regular (den (R := 𝓡)) := by unfold den; fun_prop

@[fun_prop] theorem regular_cay : Regular (cay (R := 𝓡)) := by
  unfold cay
  fun_prop (disch := exact fun _ _ => det_den_ne _)

@[fun_prop] theorem regular_dcay : Regular
    (fun a : AsymptoticVector3 × AsymptoticVector3 => dcay a.1 a.2) := by
  unfold dcay
  fun_prop (disch := (intro x hx; first | trivial | exact det_den_ne _))

@[fun_prop] theorem regular_lin : Regular (lin (R := 𝓡)) := by unfold lin; fun_prop

@[fun_prop] theorem regular_dlin : Regular (fun a : Sim 𝓡 × Sim 𝓡 => dlin a.1 a.2) := by
  unfold dlin
  fun_prop

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {P : Set X} {x : X}

section

variable {p : X → AsymptoticVector3}

private theorem cjet_denInv (h : JetBound P p x 1) :
    JetBound P (fun t => (den (p t))⁻¹) x 1 := by
  have hd : JetBound P (fun t => den (p t)) x 1 := by
    exact ((JetBound.const _).sub ((JetBound.const _).smul h.crossHat)).mono
      (by rw [norm_one, norm_inv, norm_ofNat_col, inv_one, one_mul, max_self])
  refine (hd.matInv (det_den_ne _) ?_).mono (by simp)
  rw [one_pow, ← norm_one (α := 𝓡)]
  apply norm_le_norm_of_abs_le_abs
  rw [abs_one]
  exact (one_le_det_den _).trans (le_abs_self _)

theorem cjet_cay (h : JetBound P p x 1) : JetBound P (fun t => cay (p t)) x 1 :=
  (((JetBound.const _).smul (cjet_denInv h)).sub (JetBound.const _)).mono
    (by rw [norm_one, norm_ofNat_col, one_mul, max_self])

theorem cjet_dcay {a : ℝ} {v : X → AsymptoticVector3} (h : JetBound P p x 1) (k : JetBound P v x a) :
    JetBound P (fun t => dcay (p t) (v t)) x a :=
  (((cjet_denInv h).matMul k.crossHat).matMul (cjet_denInv h)).mono (by simp)

variable {u : X} {v : AsymptoticVector3}

@[jet_rule]
theorem cda_cay (h : HasRegularDerivAlongAt x u p v) :
    HasRegularDerivAlongAt x u (fun t => cay (p t)) (dcay (p x) v) := by
  have hd : HasRegularDerivAlongAt x u (fun t => den (p t)) (-((2 : 𝓡)⁻¹ • crossHat v)) := by
    simpa only [zero_sub, zero_smul, zero_add] using!
      (HasRegularDerivAlongAt.const (1 : AsymptoticMatrix3)).sub
        ((HasRegularDerivAlongAt.const (2 : 𝓡)⁻¹).smul h.crossHat)
  simpa only [dcay, sub_zero, zero_smul, zero_add, mul_neg, neg_mul, neg_neg, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : 𝓡) ≠ 0), one_smul] using!
    ((HasRegularDerivAlongAt.const (2 : 𝓡)).smul (hd.matInv (det_den_ne _))).sub
      (HasRegularDerivAlongAt.const (1 : AsymptoticMatrix3))

end

variable {p v : X → Sim 𝓡}

theorem cjet_lin (h : JetBound P p x 1) : JetBound P (fun t => lin (p t)) x 1 :=
  (h.snd.fst.smul (cjet_cay h.fst)).mono (by simp)

theorem cjet_dlin {a : ℝ} (h : JetBound P p x 1) (k : JetBound P v x a) :
    JetBound P (fun t => dlin (p t) (v t)) x a :=
  ((k.snd.fst.smul (cjet_cay h.fst)).add
    (h.snd.fst.smul (cjet_dcay h.fst k.fst))).mono (by simp)

@[jet_rule]
theorem cda_lin {u : X} {w} (h : HasRegularDerivAlongAt x u p w) :
    HasRegularDerivAlongAt x u (fun t => lin (p t)) (dlin (p x) w) :=
  h.snd.fst.smul (cda_cay h.fst)

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
