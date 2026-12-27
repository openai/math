module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatrixCenter
public import Mathlib.Topology.Algebra.Group.Units

/-! Two-state systems: elementary matrices and diagonal spins. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped _root_.Matrix Matrix.Norms.Elementwise

@[expose] def sign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl

@[simp] theorem sign_one : sign 1 = -1 := rfl

@[simp] theorem norm_sign (i) : ‖sign i‖ = 1 := by
  unfold sign
  split <;> simp

@[simp] theorem sign_sq (i) : sign i ^ 2 = 1 := by
  unfold sign
  split <;> simp

/-- Exchange matrix (Pauli X). -/
@[expose] def flip : MatU (Fin 2) := perm (Equiv.swap 0 1)

@[simp] theorem mat_flip : flip.mat = !![0,1; 1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip, perm_apply]

@[simp] theorem Unitary.flip : flip.Unitary := .perm _

@[simp] theorem flip_inv : flip⁻¹ = flip := by simp [flip, ← perm_symm]

@[simp] theorem flip_mul : flip * flip = 1 := by
  calc
    _ = flip⁻¹ * flip := by simp
    _ = 1 := inv_mul_cancel _


@[expose] def spin (u : ℂˣ) : MatU (Fin 2) :=
  diag (fun i => if i = 0 then u else u⁻¹)

variable (u v : ℂˣ) (z w : ℂ)

theorem spin_expU : spin (expU z) = diag (fun i => expU (z * sign i)) := by
  unfold spin
  refine congrArg diag (funext fun i => ?_)
  simp [sign]
  split <;> simp [expU_neg]

@[simp] theorem spin_one : spin 1 = 1 := by simp [spin]

@[simp] theorem mat_spin : (spin u).mat = !![(u : ℂ),0; 0,(u : ℂ)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin]

theorem spin_mul : spin (u*v) = spin u * spin v := by
  unfold spin
  rw [← diag_mul]
  refine congrArg diag (funext fun i => ?_)
  split <;> simp [mul_comm]

theorem spin_inv : spin u⁻¹ = (spin u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← spin_mul])

@[simp] theorem det_spin : (spin u).det = 1 := by simp [det_eq]

@[simp] theorem unitary_spin : (spin u).Unitary ↔ ‖(u : ℂ)‖ = 1 := by
  simp [spin, Fin.forall_fin_two]

@[simp] theorem bound_spin (a : ℝ) : (spin u).Bound a ↔ |Real.log ‖(u : ℂ)‖| ≤ a := by
  simp [spin, Fin.forall_fin_two]

theorem flip_spin : flip * spin u * flip = (spin u)⁻¹ := by
  rw [← spin_inv]
  exact MatU.ext (by simp [mat_mul])


@[fun_prop] theorem continuous_spin : Continuous spin := by
  unfold spin
  refine continuous_diag.comp (continuous_pi ?_)
  intro i
  by_cases h : i = 0 <;> simp [h] <;> fun_prop

theorem exists_square {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ u : ℂˣ, ‖(u : ℂ)‖ = 1 ∧ (u : ℂ)^2 = z := by
  refine ⟨expU (Complex.log z / 2), ?_, ?_⟩
  · simp [Complex.norm_exp, Complex.log_re, hz]
  · rw [val_expU, sq, ← Complex.exp_add, add_halves,
      Complex.exp_log (norm_ne_zero_iff.mp (hz ▸ one_ne_zero))]

theorem exists_spin_sub {z : ℂ} {R : ℝ} (h : ‖z‖ ≤ 2*R) :
    ∃ u v : ℂˣ, ‖(u : ℂ)‖ = 1 ∧ ‖(v : ℂ)‖ = 1 ∧
      z = (u : ℂ)^2 * R - (v : ℂ)^2 * R := by
  by_cases hz : z = 0
  · exact ⟨1,1, by simp, by simp, by simp [hz]⟩
  have hR : 0 < R := by linarith [norm_pos_iff.mpr hz]
  let s := ‖z‖/(2*R)
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one (by positivity)).mpr h
  let t := Real.sqrt (1-s^2)
  have ht : t^2 = 1-s^2 := Real.sq_sqrt (by nlinarith)
  let d := z / (‖z‖ : ℂ)
  have hd : ‖d‖ = 1 := by simp [d, hz]
  have hn (r : ℝ) (hr : r^2 = s^2) : ‖d * (r + t * Complex.I)‖ = 1 := by
    rw [norm_mul, hd, one_mul]
    suffices ‖(r : ℂ) + t * Complex.I‖^2 = 1 by
      nlinarith [norm_nonneg ((r : ℂ) + t * Complex.I)]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linarith
  obtain ⟨u,hu,hu'⟩ := exists_square (hn s rfl)
  obtain ⟨v,hv,hv'⟩ := exists_square (hn (-s) (neg_sq _))
  refine ⟨u,v,hu,hv,?_⟩
  rw [hu', hv']
  calc
    z = d * s * (2*R) := by
      unfold d s
      push_cast
      have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have hnz : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
      field_simp
    _ = _ := by rw [Complex.ofReal_neg]; ring

@[expose] def high : MatU (Fin 2) := ofDet !![1,z; 0,1] (by simp)

@[expose] def low : MatU (Fin 2) := ofDet !![1,0; z,1] (by simp)

@[simp] theorem mat_high : (high z).mat = !![1,z; 0,1] := rfl

@[simp] theorem mat_low : (low z).mat = !![1,0; z,1] := rfl

@[simp] theorem det_high : (high z).det = 1 := by simp [det_eq]

@[simp] theorem det_low : (low z).det = 1 := by simp [det_eq]

@[simp] theorem high_zero : high 0 = 1 := MatU.ext (by simp [mat_one, Matrix.one_fin_two])

@[simp] theorem low_zero : low 0 = 1 := MatU.ext (by simp [mat_one, Matrix.one_fin_two])

theorem high_add : high (z+w) = high z * high w :=
  MatU.ext (by simp [mat_mul, add_comm])

theorem low_add : low (z+w) = low z * low w :=
  MatU.ext (by simp [mat_mul])

theorem high_neg : high (-z) = (high z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← high_add])

theorem low_neg : low (-z) = (low z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← low_add])

theorem flip_high : flip * high z * flip = low z :=
  MatU.ext (by simp [mat_mul])

theorem flip_low : flip * low z * flip = high z :=
  MatU.ext (by simp [mat_mul])


theorem spin_high : spin u * high z * (spin u)⁻¹ = high ((u : ℂ)^2 * z) := by
  apply MatU.ext
  rw [← spin_inv]
  simp [mat_mul]
  ring

theorem exists_high_split {z : ℂ} {R : ℝ} (h : ‖z‖ ≤ 2*R) :
    ∃ u v : ℂˣ, ‖(u : ℂ)‖ = 1 ∧ ‖(v : ℂ)‖ = 1 ∧
      high z = (spin u * high R * (spin u)⁻¹) * (spin v * high R * (spin v)⁻¹)⁻¹ := by
  obtain ⟨u,v,hu,hv,hz⟩ := exists_spin_sub h
  exact ⟨u,v,hu,hv,by rw [spin_high, spin_high, hz, sub_eq_add_neg, high_add, high_neg]⟩

theorem exists_spin_factor :
    ∃ p : MatU (Fin 2), p.Unitary ∧ ∀ a : ℂˣ,
      spin a = high a * low (-(a : ℂ)⁻¹) * high a * p := by
  let p := ofIso !![(0:ℂ),-1; 1,0] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨p, Unitary.ofIso _ _, fun a => MatU.ext ?_⟩
  simp [mat_mul, p]

theorem opNorm_high : (high z).mat.opNorm ≤ 1 + ‖z‖ := by
  have k : (high z).mat = 1 + (Matrix.diagonal ![z,0]) * flip.mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [k]
  refine (Matrix.opNorm_add_le ..).trans ?_
  rw [Matrix.opNorm_one, Matrix.opNorm_mul_of_coiso _ Unitary.flip.coiso]
  simp [Matrix.opNorm_diagonal_le _ (norm_nonneg _), Fin.forall_fin_two]

theorem Bound.high {z : ℂ} {a : ℝ} (h : 1 + ‖z‖ ≤ Real.exp a) : (high z).Bound a := by
  refine ⟨(opNorm_high z).trans h, ?_⟩
  rw [← high_neg]
  exact (opNorm_high _).trans (by simpa)

theorem bound_high : (high z).Bound ‖z‖ :=
  .high (by rw [add_comm]; apply Real.add_one_le_exp)

theorem Bound.low {z : ℂ} {a : ℝ} (h : 1 + ‖z‖ ≤ Real.exp a) : (low z).Bound a := by
  rw [← flip_high]
  exact (Unitary.flip.bound_mul (.high h)).mul_unitary Unitary.flip

theorem isometry_high : Isometry high := by
  refine Isometry.of_dist_eq fun z w => le_antisymm
    ((dist_le_iff _ _ dist_nonneg).mpr ?_) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Complex.dist_eq]
  · simpa [Complex.dist_eq] using entry_le_dist (high z) (high w) 0 1

theorem isometry_low : Isometry low := by
  refine Isometry.of_dist_eq fun z w => le_antisymm
    ((dist_le_iff _ _ dist_nonneg).mpr ?_) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Complex.dist_eq]
  · simpa [Complex.dist_eq] using entry_le_dist (low z) (low w) 1 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU
