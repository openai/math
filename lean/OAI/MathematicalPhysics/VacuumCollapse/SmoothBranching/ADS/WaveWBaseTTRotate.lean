module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterRot

/-!
# Rotation of spin-two harmonics

Spatial algebra for the free spin-two waves of ADS chapter Q.

* The top pairing (`paired`, in `Empty.Peter.Core`) on coherent packets.
  Left and right rotation formula via coherents.
* Rotation of `TT.harmonic` with our wall-centered convention.
* `TT.rotLie` gives the Lie rotation; skew adjoint and sharp frequency bound.
* Therefore properties of mode rotation matrix `GMode.rotCoeff`.

* Exact beam series with these normalizations (`TT.hasSum_harmonic_beam`).

Pairing normalization for probability volume is addressed separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace Spin

/-! ## Coherent packets and their span -/

/-- Rank-one coherent matrix. -/
def ketBra (l r : ℕ) (z w : CV 2) : Matrix (Ix l) (Ix r) ℂ :=
  vecMulVec (spinVec l z) (star (spinVec r w))

@[elab_as_elim]
theorem ketBra_induction {l r : ℕ}
    {motive : Matrix (Ix l) (Ix r) ℂ → Prop} (A : Matrix (Ix l) (Ix r) ℂ)
    (packet : ∀ z w, motive (ketBra l r z w))
    (add : ∀ A B, motive A → motive B → motive (A + B))
    (smul : ∀ (c : ℂ) A, motive A → motive (c • A)) : motive A := by
  have outer (x : CV (l + 1)) (y : CV (r + 1)) : motive (vecMulVec x y) := by
    induction x using spinVec_induction with
    | spin z =>
      induction y using spinVec_induction with
      | spin w => simpa only [ketBra, star_spinVec, star_star] using packet z (star w)
      | add _ _ ih jh => rw [vecMulVec_add]; exact add _ _ ih jh
      | smul _ _ ih => rw [vecMulVec_smul]; exact smul _ _ ih
    | add _ _ ih jh => rw [add_vecMulVec]; exact add _ _ ih jh
    | smul _ _ ih => rw [smul_vecMulVec]; exact smul _ _ ih
  refine Matrix.induction_on A add fun i j c => ?_
  have h : single i j c = vecMulVec (Pi.single i c) (Pi.single j 1) := by
    ext i' j'
    by_cases hi : i = i' <;> by_cases hj : j = j' <;>
      simp [vecMulVec, Pi.single_apply, hi, hj, Ne.symm]
  rw [h]
  exact outer _ _

/-! ## Pairing and rebasing -/

variable (m n : ℕ)

theorem paired_add (A B : Pair m n) (q : S3) :
    paired m n (A + B) q = paired m n A q + paired m n B q := by
  funext a
  simp only [paired, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Finset.sum_add_distrib,
    Pi.add_apply]

theorem paired_smul (c : ℂ) (A : Pair m n) (q : S3) :
    paired m n (c • A) q = c • paired m n A q := by
  funext a
  simp only [paired, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    Pi.smul_apply, Finset.smul_sum]

theorem rebase_add (p r : S3) (A B : Pair m n) :
    rebase m n p r (A + B) = rebase m n p r A + rebase m n p r B := by
  rw [rebase, Matrix.mul_add, Matrix.add_mul]; rfl

theorem rebase_smul (p r : S3) (c : ℂ) (A : Pair m n) :
    rebase m n p r (c • A) = c • rebase m n p r A := by
  rw [rebase, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem rebase_one (A : Pair m n) : rebase m n 1 1 A = A := by
  rw [rebase, S3.spin_one, S3.spin_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem rebase_rebase (p r s t : S3) (A : Pair m n) :
    rebase m n p r (rebase m n s t A) = rebase m n (p * s) (r * t) A := by
  unfold rebase
  rw [S3.spin_mul, S3.spin_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem hsSq_rebase (p r : S3) (A : Pair m n) :
    hsSq (rebase m n p r A) = hsSq A := by
  rw [rebase, ← S3.spin_inv, hsSq_mul_spin, hsSq_spin_mul]

theorem trace_rebase_rebase (p r : S3) (A B : Pair m n) :
    ((rebase m n p r A)ᴴ * rebase m n p r B).trace = (Aᴴ * B).trace := by
  unfold rebase
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc _ (S3.spin n r), S3.spin_unitary,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ, S3.spin_unitary, Matrix.mul_one]

theorem rebase_packet (p r : S3) (z w : CV 2) :
    rebase m n p r (ketBra _ _ z w) =
      ketBra _ _ (qmat p.1 *ᵥ z) (qmat r.1 *ᵥ w) := by
  rw [rebase, ketBra, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
    S3.spin_mulVec_spinVec, S3.spin_mulVec_spinVec]; rfl

theorem paired_packet (z w : CV 2) (q : S3) :
    paired m n (ketBra _ _ z w) q =
      (star w ⬝ᵥ (qmat q.1)ᴴ *ᵥ z) ^ n • spinVec m z := by
  funext a
  rw [paired, ketBra, vecMulVec_mul, mul_vecMulVec, cup_mulVec_spinVec, ← qmat_inv,
    Pi.smul_apply, smul_eq_mul, ← star_dot_spinVec,
    ← S3.spin_mulVec_spinVec, dotProduct_mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_apply, tensor]
  ring

theorem paired_rebase (p r : S3) (A : Pair m n) (q : S3) :
    paired m n (rebase m n p r A) q =
      S3.spin m p *ᵥ paired m n A (p⁻¹ * q * r) := by
  induction A using ketBra_induction with
  | packet z w =>
    rw [rebase_packet, paired_packet, paired_packet, mulVec_smul, S3.spin_mulVec_spinVec,
      S3.val_mul, S3.val_mul, qmat_mulQ, qmat_mulQ, qmat_inv,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  | add _ _ ha hb =>
    rw [rebase_add, paired_add, paired_add, mulVec_add, ha, hb]
  | smul _ _ h =>
    rw [rebase_smul, paired_smul, paired_smul, mulVec_smul, h]

end Spin

namespace TT

open Spin

/-! ## Harmonic algebra -/

variable (n : ℕ)

theorem harmonic_add (A B : Pair 4 n) (q : S3) :
    harmonic n (A + B) q = harmonic n A q + harmonic n B q := by
  rw [harmonic, rebase_add, paired_add, toSTF_add, smul_add]; rfl

theorem harmonic_smul (c : ℂ) (A : Pair 4 n) (q : S3) :
    harmonic n (c • A) q = c • harmonic n A q := by
  rw [harmonic, rebase_smul, paired_smul, toSTF_smul, smul_comm]; rfl

def harmonicL (q : S3) : Pair 4 n →L[ℂ] CM 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => harmonic n A q
    map_add' := fun _ _ => harmonic_add ..
    map_smul' := fun _ _ => harmonic_smul ..
  }

theorem harmonicL_apply (q : S3) (A : Pair 4 n) :
    harmonicL n q A = harmonic n A q := rfl

theorem isSTF_harmonic (A : Pair 4 n) (q : S3) :
    IsSTF (harmonic n A q) := (isSTF_toSTF _).smul _

theorem harmonic_packet (z w : CV 2) (q : S3) :
    let z' := Grav.wallQuarter *ᵥ z
    let w' := Grav.wallQuarterᴴ *ᵥ w
    harmonic n (ketBra _ _ z w) q =
      ((modeScale n : ℂ) * ((star w' ⬝ᵥ (qmat q.1)ᴴ *ᵥ z') ^ n * 2⁻¹)) • pol z' := by
  dsimp only
  rw [harmonic, rebase_packet, paired_packet, toSTF_smul, toSTF_spinVec,
    qmat_inv, smul_smul, smul_smul, mul_assoc]; rfl

theorem modeScale_pos : 0 < modeScale n := by
  unfold modeScale
  positivity

theorem rot_add (r : S3) (A B : Pair 4 n) :
    rot n r (A + B) = rot n r A + rot n r B := rebase_add ..

theorem rot_smul (r : S3) (c : ℂ) (A : Pair 4 n) :
    rot n r (c • A) = c • rot n r A := rebase_smul ..

theorem rot_one (A : Pair 4 n) : rot n 1 A = A := by simp [rot, rebase_one]

theorem rot_mul (r s : S3) (A : Pair 4 n) :
    rot n (r * s) A = rot n s (rot n r A) := by
  unfold rot
  rw [rebase_rebase]
  simp [mul_assoc]

theorem hsSq_rot (r : S3) (A : Pair 4 n) :
    hsSq (rot n r A) = hsSq A := hsSq_rebase ..

theorem trace_rot_rot (r : S3) (A B : Pair 4 n) :
    ((rot n r A)ᴴ * rot n r B).trace = (Aᴴ * B).trace := trace_rebase_rebase ..

theorem harmonic_rot (r : S3) (A : Pair 4 n) (q : S3) :
    harmonic n (rot n r A) q = turn r⁻¹ (harmonic n A (r * q * r⁻¹)) := by
  have e : rebase 4 n wallTurn wallTurn⁻¹ (rot n r A) =
      rebase 4 n r⁻¹ r⁻¹ (rebase 4 n wallTurn wallTurn⁻¹ A) := by
    rw [rot, rebase_rebase, rebase_rebase]
    simp [mul_assoc]
  rw [harmonic, e, paired_rebase, toSTF_spin, inv_inv, harmonic, turn_smul]

/-! ## Rotation generator -/

variable (w v : V 3)

theorem axisGen_eq : axisGen n w = (2 : ℂ)⁻¹ • axis n w := by
  rw [axisGen, axis, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]

theorem axisGen_add : axisGen n (w + v) = axisGen n w + axisGen n v := by
  rw [axisGen_eq, axis_add, smul_add, ← axisGen_eq, ← axisGen_eq]

theorem axisGen_smul (c : ℝ) : axisGen n (c • w) = (c : ℂ) • axisGen n w := by
  rw [axisGen_eq, axis_smul, smul_comm, ← axisGen_eq]

theorem conjTranspose_axisGen : (axisGen n w)ᴴ = -axisGen n w := by
  rw [axisGen_eq, conjTranspose_smul, axis_conjTranspose, smul_neg]
  simp

theorem rotLie_add (A B : Pair 4 n) :
    rotLie n w (A + B) = rotLie n w A + rotLie n w B := by
  unfold rotLie
  rw [Matrix.add_mul, Matrix.mul_add]; abel

theorem rotLie_smul (c : ℂ) (A : Pair 4 n) :
    rotLie n w (c • A) = c • rotLie n w A := by
  rw [rotLie, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]; rfl

theorem rotLie_add_axis (A : Pair 4 n) :
    rotLie n (w + v) A = rotLie n w A + rotLie n v A := by
  unfold rotLie
  rw [mulVec_add, mulVec_add, axisGen_add, axisGen_add, Matrix.mul_add, Matrix.add_mul]
  abel

theorem rotLie_smul_axis (c : ℝ) (A : Pair 4 n) :
    rotLie n (c • w) A = (c : ℂ) • rotLie n w A := by
  rw [rotLie, mulVec_smul, mulVec_smul, axisGen_smul, axisGen_smul, Matrix.mul_smul,
    Matrix.smul_mul, ← smul_sub]; rfl

def rotLieL : Pair 4 n →L[ℂ] Pair 4 n :=
  LinearMap.toContinuousLinearMap {
    toFun := rotLie n w
    map_add' := rotLie_add n w
    map_smul' := rotLie_smul n w
  }

theorem rotLieL_apply (A : Pair 4 n) : rotLieL n w A = rotLie n w A := rfl

theorem rotLie_skew (A B : Pair 4 n) :
    ((rotLie n w A)ᴴ * B).trace = -(Aᴴ * rotLie n w B).trace := by
  rw [rotLie, rotLie, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_axisGen, conjTranspose_axisGen, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, trace_sub,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg, trace_neg]
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

theorem hsSq_rotLie_le (A : Pair 4 n) :
    hsSq (rotLie n w A) ≤ (((n : ℝ) + 2) * rad w) ^ 2 * hsSq A := by
  rw [rotLie, axisGen_eq, axisGen_eq, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, hsSq_smul, norm_inv, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (hsSq_axis_sub_le _ _ A) (sq_nonneg _)).trans ?_
  rw [S3.rotate_rad, S3.rotate_rad, ← mul_assoc, ← mul_pow]
  have h : (2 : ℝ)⁻¹ * (((n + 4 : ℕ) : ℝ) * rad w + n * rad w) =
      ((n : ℝ) + 2) * rad w := by
    push_cast
    ring
  rw [h]

theorem norm_rotLie_single_le (i k : Ix (n + 4)) (j l : Ix n) :
    ‖rotLie n w (single k l 1) i j‖ ≤ ((n : ℝ) + 2) * rad w := by
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (rad_nonneg _))
  refine (sq_le_hsSq _ i j).trans ?_
  refine (hsSq_rotLie_le n w _).trans ?_
  rw [hsSq_single, norm_one, one_pow, mul_one]

/-! ## Lie derivative -/

private def based (p r : S3) : CM (n + 1) :=
  S3.spin n p * S3.spin n r * (S3.spin n p)ᴴ

variable {r : ℝ → S3} {t : ℝ} {w}

private theorem based_deriv (p : S3)
    (hr : HasDerivAt (fun s => (r s).1) (mulQ (r t).1 (packQ ((2 : ℝ)⁻¹ • w) 0)) t) :
    HasDerivAt (fun s => based n p (r s))
      (based n p (r t) * axisGen n (S3.rotate p *ᵥ w)) t := by
  refine (hasDerivAt_mul_const (hasDerivAt_const_mul (S3.spin n p)
    (S3.hasDerivAt_spin_right n hr)) (S3.spin n p)ᴴ).congr_deriv ?_
  rw [axis_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
    axisGen_eq, axis_rotate, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul]
  unfold based
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (S3.spin n p)ᴴ (S3.spin n p), S3.spin_unitary, Matrix.mul_one]

private theorem rot_eq (r : S3) (A : Pair 4 n) :
    rot n r A = (based (n + 4) wallTurn⁻¹ r)ᴴ * A * based n wallTurn r := by
  rw [rot, rebase, based, based,
    S3.spin_mul, S3.spin_mul, S3.spin_mul, S3.spin_mul,
    S3.spin_inv, S3.spin_inv, S3.spin_inv, S3.spin_inv]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem hasDerivAt_H {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℂ} {A' : Matrix ι ι ℂ}
    (h : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s)ᴴ) A'ᴴ t :=
  hasDerivAt_matrix.mpr fun i j =>
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix.mp h j i)

/-- Rotation derivative along a path with angular velocity w in body coordinates. -/
theorem hasDerivAt_rot
    (hr : HasDerivAt (fun s => (r s).1) (mulQ (r t).1 (packQ ((2 : ℝ)⁻¹ • w) 0)) t)
    (A : Pair 4 n) :
    HasDerivAt (fun s => rot n (r s) A) (rotLie n w (rot n (r t) A)) t := by
  rw [rot_eq, show (fun s => rot n (r s) A) = _ from funext fun s => rot_eq n _ _]
  refine (hasDerivAt_matrix_mul (hasDerivAt_mul_const
    (hasDerivAt_H (based_deriv (n + 4) wallTurn⁻¹ hr)) A)
    (based_deriv n wallTurn hr)).congr_deriv ?_
  rw [rotLie, conjTranspose_mul, conjTranspose_axisGen]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

theorem harmonic_rotate_deriv (hr0 : r t = 1)
    (hr : HasDerivAt (fun s => (r s).1) (packQ ((2 : ℝ)⁻¹ • w) 0) t)
    (A : Pair 4 n) (q : S3) :
    HasDerivAt
      (fun s => turn (r s)⁻¹ (harmonic n A (r s * q * (r s)⁻¹)))
      (harmonic n (rotLie n w A) q) t := by
  have h := hasDerivAt_rot n (r := r) (t := t) (w := w)
    (by rw [hr0, S3.val_one, one_mulQ]; exact hr) A
  rw [hr0, rot_one] at h
  refine (((harmonicL n q).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  exact (harmonic_rot n _ _ _).symm

end TT

/-! ## Component basis -/

namespace GMode

open Spin TT

abbrev SpatialIx (n : ℕ) := Fin (n + 5) × Fin (n + 1)

private theorem matrix_basis {n : ℕ} (A : Pair 4 n) :
    A = ∑ i : SpatialIx n, A i.1 i.2 • single i.1 i.2 1 := by
  rw [Fintype.sum_prod_type]
  exact (matrix_eq_sum_single A).trans (by simp [smul_single])

theorem harmonic_eq_sum_spatial (n : ℕ) (A : Pair 4 n) (q : S3) :
    harmonic n A q =
      ∑ i : SpatialIx n, A i.1 i.2 • spatial ⟨n, i⟩ q := by
  refine (congrArg (harmonicL n q) (matrix_basis A)).trans ?_
  simp only [map_sum, map_smul]
  rfl

theorem rotCoeff_add (u v : V 3) (i j : GMode) :
    rotCoeff (u + v) i j = rotCoeff u i j + rotCoeff v i j := by
  rw [rotCoeff, rotLie_add_axis]; rfl

theorem rotCoeff_smul (c : ℝ) (w : V 3) (i j : GMode) :
    rotCoeff (c • w) i j = (c : ℂ) * rotCoeff w i j := by
  rw [rotCoeff, rotLie_smul_axis]; rfl

theorem norm_rotCoeff_le (w : V 3) (i j : GMode) :
    ‖rotCoeff w i j‖ ≤ ((i.1 : ℝ) + 2) * rad w := by
  by_cases h : i.1 = j.1
  · obtain ⟨n, i⟩ := i
    obtain ⟨k, j⟩ := j
    obtain rfl : n = k := h
    rw [rotCoeff_level]
    exact norm_rotLie_single_le ..
  · rw [rotCoeff_of_ne _ _ _ h, norm_zero]
    exact mul_nonneg (by positivity) (rad_nonneg _)

theorem rotCoeff_skew (w : V 3) (i j : GMode) :
    conj (rotCoeff w i j) = -rotCoeff w j i := by
  by_cases h : i.1 = j.1
  · obtain ⟨n, i⟩ := i
    obtain ⟨k, j⟩ := j
    obtain rfl : n = k := h
    rw [rotCoeff_level, rotCoeff_level]
    have e := rotLie_skew n w (single j.1 j.2 1) (single i.1 i.2 1)
    rw [trace_mul_comm, trace_single_mul, conjTranspose_single,
      trace_single_mul, star_one, one_smul, one_smul] at e
    exact e
  · rw [rotCoeff_of_ne _ _ _ h, rotCoeff_of_ne _ _ _ (Ne.symm h), map_zero, neg_zero]

theorem rotLie_eq_sum (n : ℕ) (w : V 3) (A : Pair 4 n) (i : SpatialIx n) :
    rotLie n w A i.1 i.2 =
      ∑ j : SpatialIx n, rotCoeff w ⟨n, i⟩ ⟨n, j⟩ * A j.1 j.2 := by
  have e := congrArg (rotLieL n w) (matrix_basis A)
  simp only [map_sum, map_smul] at e
  rw [← rotLieL_apply, e, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotCoeff_level, mul_comm]; rfl

theorem sum_sq_rotCoeff_le (n : ℕ) (w : V 3) (x : SpatialIx n → ℂ) :
    ∑ i : SpatialIx n, ‖∑ j : SpatialIx n, rotCoeff w ⟨n, i⟩ ⟨n, j⟩ * x j‖ ^ 2 ≤
      (((n : ℝ) + 2) * rad w) ^ 2 * ∑ i : SpatialIx n, ‖x i‖ ^ 2 := by
  let A : Pair 4 n := of fun i j => x (i, j)
  have hs (B : Pair 4 n) : hsSq B = ∑ i : SpatialIx n, ‖B i.1 i.2‖ ^ 2 := by
    rw [hsSq, Fintype.sum_prod_type]
  have e := hsSq_rotLie_le n w A
  rw [hs, hs] at e
  simp only [rotLie_eq_sum n w A] at e
  exact e

/-- Derivative of pulled-back spatial harmonic at the identity. -/
theorem spatial_rotate_deriv {r : ℝ → S3} {t : ℝ} {w : V 3} (hr0 : r t = 1)
    (hr : HasDerivAt (fun s => (r s).1) (packQ ((2 : ℝ)⁻¹ • w) 0) t)
    (j : GMode) (q : S3) :
    HasDerivAt
      (fun s => turn (r s)⁻¹ (spatial j (r s * q * (r s)⁻¹)))
      (∑ i : SpatialIx j.1, rotCoeff w ⟨j.1, i⟩ j • spatial ⟨j.1, i⟩ q) t := by
  obtain ⟨n, j⟩ := j
  refine (harmonic_rotate_deriv n hr0 hr (single j.1 j.2 1) q).congr_deriv ?_
  rw [harmonic_eq_sum_spatial]
  exact Finset.sum_congr rfl fun i _ => by rw [rotCoeff_level]

end GMode

/-! ## Beam normalization

A check already at the harmonic level: synthesis of the coefficients
assigned to a Fock beam gives precisely the advertised coherent field.
-/

namespace TT

open Spin
open scoped Real

private def beamDen (n : ℕ) : ℂ :=
  Real.sqrt (((n + 4).factorial : ℝ) * n.factorial)

private theorem beam_scale (n : ℕ) :
    (π : ℂ) / beamDen n * modeScale n = 16 * (π : ℂ) ^ 2 / n.factorial := by
  let r := (n + 1 : ℝ) * (n + 2) * (n + 3) * (n + 4)
  have h : ((n + 4).factorial : ℝ) * n.factorial = r * (n.factorial : ℝ) ^ 2 := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    dsimp [r]
    ring
  have hr : 0 < r := by unfold r; positivity
  rw [beamDen, h, Real.sqrt_mul hr.le, Real.sqrt_sq (by positivity)]
  change _ * ((16 * π * Real.sqrt r : ℝ) : ℂ) = _
  push_cast
  have hs : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos_of_pos hr).ne'
  have ht : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

private theorem beam_matrix (n : ℕ) (z w : CV 2) :
    (of fun i j => π * GMode.monomial ⟨n, i, j⟩ z w : Pair 4 n) =
      ((π : ℂ) / beamDen n) • ketBra _ _ z w := by
  ext i j
  rw [of_apply, Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]; rfl

private theorem beam_phase (n : ℕ) (t : ℝ) :
    axPhase (n + 3) t = Complex.exp (-3 * Complex.I * t) *
      Complex.exp (-Complex.I * t) ^ n := by
  rw [axPhase, ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem beam_sum_exp (a b : ℂ) (M : CM 3) :
    HasSum (fun n : ℕ => (a * (b ^ n / n.factorial)) • M) ((a * Complex.exp b) • M) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact ((NormedSpace.expSeries_div_hasSum_exp b).mul_left a).smul_const M

theorem hasSum_harmonic_beam (z w : CV 2) (t : ℝ) (q : S3) :
    HasSum
      (fun n : ℕ => axPhase ((n : ℝ) + 3) t •
        harmonic n (of fun i j => π * GMode.monomial ⟨n, i, j⟩ z w) q)
      (Grav.beamField z w (t, q)) := by
  dsimp only [Grav.beamField]
  rw [Complex.exp_add, ← mul_assoc]
  refine (beam_sum_exp _ _ _).congr_fun fun n => ?_
  rw [beam_matrix, harmonic_smul, harmonic_packet]
  rw [smul_smul _ ((modeScale n : ℂ) * _), smul_smul,
    ← mul_assoc (_ / beamDen n), beam_scale, beam_phase, mul_pow]
  congr 1
  ring

end TT

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
