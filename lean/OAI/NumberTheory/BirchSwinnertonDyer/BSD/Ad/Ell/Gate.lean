module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.MatrixOps

/-!
# Theta transformations in bit gates

The ordinary double-theta matrix M and the normalized matrix J lifted
to group-valued bit gates. Modular covariance; shift laws; exact
projective periodicity at deep level for rational labels.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Theta MatU Filter Topology
open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise

abbrev Gl := MatU (Fin 2)

/-- Lift an ordinary bit matrix to a group element; arbitrary outside
the invertible locus. -/
def unitize (m : Mat2) : Gl :=
  if h : m.det ≠ 0 then ofDet _ h else 1

lemma unitize_mat {m : Mat2} (h : IsUnit m) : (unitize m).mat = m := by
  have := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)
  rw [unitize, _root_.dite_eq_left this, mat_ofDet]

def mg (τ : ℍ) (v w : V) := unitize (M τ v w)

def jg (τ : ℍ) (z : ℂ) (w : V) := unitize (J τ z w)

/-- Fixed Pauli right correction for a shift of v by z. -/
def right (z : Z) := ofIso (P z) (laws.P_unitary z).1

/-- Diagonal left correction. Resonates with the Fourier transform
in a. -/
def left (z : Z) (v w : V) : Gl :=
  scalar _ (ph (br (zcast z) v / 4)) *
  diag (fun i => ph (sgn i * br (zcast z) w))

lemma unitary_right (z : Z) : (right z).Unitary := .ofIso ..

lemma unitary_left (z v w) : (left z v w).Unitary :=
  (.mul (.scalar (ph_norm _)) (.diag (fun _ => ph_norm _)))

variable {τ : ℍ} {v w : V} {z : ℂ}

lemma mg_mat (hv : 0 < dlat v) (hw : 0 < dlat ((2:ℝ) • w)) :
    (mg τ v w).mat = M τ v w :=
  unitize_mat (isUnit_M hv hw)

lemma jg_mat (hz : 0 < dlat ((ell τ).symm z)) (hw : 0 < dlat ((2:ℝ) • w)) :
    (jg τ z w).mat = J τ z w :=
  unitize_mat (isUnit_J hz hw)


lemma mg_add (hv : 0 < dlat v) (hw : 0 < dlat ((2:ℝ) • w)) (n : Z) :
    mg τ (v + zcast n) w = left n v w * mg τ v w * right n := by
  apply MatU.ext
  rw [mg_mat (by simpa) hw, laws.add_left, left, mul_assoc (scalar ..), mul_assoc (scalar ..),
    mat_scalar_mul, mat_mul, mat_mul, mg_mat hv hw, mat_diag, right, mat_ofIso]

lemma jg_add (hz : 0 < dlat ((ell τ).symm z)) (hw : 0 < dlat ((2:ℝ) • w)) (n : Z) :
    jg τ (z + ell τ (zcast n)) w =
      left n ((ell τ).symm z) w * jg τ z w * right n := by
  apply MatU.ext
  rw [jg_mat (by simpa) hw, left, mul_assoc (scalar ..), mul_assoc (scalar ..),
    mat_scalar_mul, mat_mul, mat_mul, jg_mat hz hw, mat_diag, right, mat_ofIso,
    J, J, map_add, ContinuousLinearEquiv.symm_apply_apply, laws.N_add, laws.add_left,
    Matrix.mul_smul, Matrix.smul_mul, smul_comm]


lemma jg_ell (hv : 0 < dlat v) (hw : 0 < dlat ((2:ℝ) • w))
    (c : ℂˣ) (hc : (c:ℂ) = N τ v) :
    jg τ (ell τ v) w = mg τ v w * scalar _ c := by
  apply MatU.ext
  rw [jg_mat (by simpa) hw, J, ContinuousLinearEquiv.symm_apply_apply, mat_mul_scalar,
    hc, mg_mat hv hw]


lemma mg_analytic (hv : 0 < dlat v) (hw : 0 < dlat ((2:ℝ) • w)) (τ : ℍ) :
    AnalyticAt ℂ (fun z => (mg (UpperHalfPlane.ofComplex z) v w).mat) τ := by
  simp only [mg_mat hv hw]
  exact laws.analytic ..


lemma jg_cont (hz : 0 < dlat ((ell τ).symm z)) (hw : 0 < dlat ((2:ℝ) • w)) :
    ContinuousAt (fun x => jg τ x w) z := by
  rw [ContinuousAt, MatU.tendsto_iff, jg_mat hz hw]
  apply (laws.J_continuous _ _ hz).congr'
  filter_upwards [(continuous_dlat.comp (ell τ).symm.continuous).continuousAt.eventually
    (lt_mem_nhds hz)] with x hx
  exact (jg_mat hx hw).symm

lemma jg_phase (hz : 0 < dlat ((ell τ).symm z)) :
    ∃ c : ℂ → ℂˣ, (∀ ζ, ‖(c ζ : ℂ)‖ = 1) ∧
      ∀ w : V, 0 < dlat ((2:ℝ) • w) →
      AnalyticAt ℂ (fun ζ => (jg τ ζ w * scalar _ (c ζ)).mat) z := by
  obtain ⟨a,ha,h⟩ := laws.phase hz
  refine ⟨fun x => Units.mk0 (a x) (norm_ne_zero_iff.mp (by simp [ha])), ha, fun w hw => ?_⟩
  apply (h w).congr
  filter_upwards [(continuous_dlat.comp (ell τ).symm.continuous).continuousAt.eventually
    (lt_mem_nhds hz)] with x hx
  rw [mat_mul_scalar, jg_mat hx hw]
  rfl


lemma mg_modular (g : SL(2,ℤ)) :
    ∃ (c : ℍ → ℂˣ) (u : Gl), u.Unitary ∧
      ∀ (τ : ℍ) (v w : V), 0 < dlat v → 0 < dlat ((2:ℝ) • w) →
      mg (g • τ) v w =
        scalar _ (c τ) * mg τ ((↑(labelSL g⁻¹) : SL(2,ℝ)) • v)
          ((↑(labelSL g⁻¹) : SL(2,ℝ)) • w) * u := by
  obtain ⟨c,U,hU,-,h⟩ := laws.modular g
  refine ⟨c,ofIso U hU.1, .ofIso .., fun τ v w hv hw => MatU.ext ?_⟩
  let L := (↑(labelSL g⁻¹) : SL(2,ℝ))
  have hw' : 0 < dlat ((2:ℝ) • (L • w)) := by
    rw [← real_smul_comm]
    exact dlat_smul_pos _ _ hw
  rw [mg_mat hv hw, mul_assoc, mat_scalar_mul, mat_mul,
    mg_mat (dlat_smul_pos _ _ hv) hw', mat_ofIso]
  simpa only [L,map_inv,smul_inv_smul] using h τ (L • v) (L • w)

private lemma M_change {n : ℕ} (hv : Deno n v) (hw : Deno n w) (a b : Z) :
    M τ (v + zcast ((4*n) • a)) (w + zcast ((4*n) • b)) = M τ v w := by
  have hw' : Deno (4*n) w := hw.of_dvd (dvd_mul_left ..)
  have hP : P ((4*n) • a) = 1 := by
    rw [show 4*n = 2*(2*n) by omega, mul_smul, laws.P_twice]
  have hph (i) : ph (sgn i * br (zcast ((4*n) • a)) w) = 1 :=
    (ph_sgn ..).mpr (hw'.ph_br a)
  rw [laws.add_right, laws.add_left, hw'.ph_br, hv.ph_quarter, hP]
  simp only [hph]
  simp


/-- Level controlling denominator n. -/
@[expose] def level (n : ℕ) := n * (4*n)

instance {n : ℕ} [NeZero n] : NeZero (level n) := by unfold level; infer_instance

lemma mg_period (g : SL(2,ℤ)) (n : ℕ) [NeZero n]
    (hg : (↑(labelSL g) : SL(2,ZMod (level n))) = 1) :
    ∃ (c : ℍ → ℂˣ), ∀ (τ : ℍ) (v w : V), Deno n v → Deno n w →
      0 < dlat v → 0 < dlat ((2:ℝ) • w) →
      mg (g • τ) v w = scalar _ (c τ) * mg τ v w := by
  obtain ⟨c,U,-,hU,h⟩ := laws.modular g
  have he : U = 1 := by
    refine hU (fun z => ?_)
    obtain ⟨w,hw⟩ := (res_eq (level n) (labelSL g • z) z).mp (by rw [res_smul,hg,one_smul])
    rw [level, mul_left_comm n, mul_smul] at hw
    exact ⟨_,hw⟩
  refine ⟨c, fun τ v w hv hw hv' hw' => MatU.ext ?_⟩
  rw [mg_mat hv' hw', mat_scalar_mul, mg_mat hv' hw']
  obtain ⟨a,ha⟩ := hv.move_shift _ hg
  obtain ⟨b,hb⟩ := hw.move_shift _ hg
  specialize h τ v w
  rwa [ha,hb,M_change hv hw,he,mul_one] at h


/-- Left correction when w ranges on a rational grid:
character phase times a unitary bit gate independent of frequency. -/
lemma left_tile {n : ℕ} [NeZero n] (g : SL(2,ℤ)) (d : Z) (v b : V) :
    ∃ r : Gl, r.Unitary ∧ ∀ a : Sq n,
      left d v ((g : SL(2,ℝ)) • tile b a) =
        diag (fun i => chi i (res n (g⁻¹ • d)) a) * r := by
  refine ⟨left d v ((g : SL(2,ℝ)) • (n:ℝ)⁻¹ • b), unitary_left .., fun a => ?_⟩
  rw [left, left]
  simp only [ph_tile]
  rw [diag_mul, (scalar_comm ..).left_comm]


/-! ## Column rates and log costs

The log costs are in the unscaled operator norm.
-/

private lemma op_le (m : Mat2) : m.opNorm ≤ 2*‖m‖ := by
  apply m.opNorm_le_hsNorm.trans
  rw [← sq_le_sq₀ m.hsNorm_nonneg (by positivity), Matrix.hsNorm_sq_row]
  simp only [l2_sq]
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ‖m‖^2 := by
      gcongr
      exact Matrix.norm_entry_le_entrywise_sup_norm m
    _ = _ := by simp; ring


lemma cost_exp {C d b : ℝ} (hd : Real.exp (-b) ≤ d) :
    C / d ≤ Real.exp (C + b) := by
  rw [Real.exp_add, ← neg_neg b, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp C])
    (Real.exp_pos _) hd


lemma cost_both {m : Gl} {C d b : ℝ}
    (hm : Both m.mat (C/d)) (hd : Real.exp (-b) ≤ d) :
    m.Bound (2*C+b) := by
  rw [Bound, mat_inv]
  have he : 2*(C/d) ≤ Real.exp (2*C+b) := by
    rw [← mul_div_assoc]
    exact cost_exp hd
  exact ⟨((op_le _).trans (mul_le_mul_of_nonneg_left hm.norm_le (by norm_num))).trans he,
    ((op_le _).trans (mul_le_mul_of_nonneg_left hm.inv_le (by norm_num))).trans he⟩

lemma cost_unitize {m : Mat2} {C d b : ℝ} (hm : Both m (C/d))
    (hd : Real.exp (-b) ≤ d) :
    (unitize m).Bound (2*C+b) :=
  cost_both (by rwa [unitize_mat hm.isUnit]) hd

lemma cost_scalar {c : ℂˣ} {C d b : ℝ} (hc : ‖(c : ℂ)‖ ≤ C/d)
    (hc' : ‖(c : ℂ)‖⁻¹ ≤ C/d) (hd : Real.exp (-b) ≤ d) :
    (scalar (Fin 2) c).Bound (C+b) := by
  have hp : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.ne_zero
  apply Bound.scalar
  rw [abs_le, neg_le, ← Real.log_inv, Real.log_le_iff_le_exp hp,
    Real.log_le_iff_le_exp (inv_pos.mpr hp)]
  exact ⟨hc'.trans (cost_exp hd), hc.trans (cost_exp hd)⟩

private def grow (x : ℝ) : ℂˣ := Units.mk0 (Real.exp x : ℂ) (by simp)

/-- Positive ray from column rate. -/
def rise (t : ℝ) (v w : V) : Gl := diag (fun i => grow (t * rates v w i))

private lemma grow_log (x : ℝ) : Real.log ‖(grow x : ℂ)‖ = x := by simp [grow]

lemma rise_bound (t : ℝ) (v w : V) : (rise t v w).Bound (8*|t|) := by
  refine Bound.diag (fun i => ?_)
  rw [grow_log, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (laws.rate_bound ..) (abs_nonneg _)

private lemma rise_quot {s t b : ℝ} {v' : V}
    (h : ∀ i, |s * rates v w i - t * rates v' w i| ≤ b) :
    ((rise t v' w)⁻¹ * rise s v w).Bound b := by
  rw [rise, rise, ← diag_inv, ← diag_mul]
  refine Bound.diag (fun i => ?_)
  rw [Units.val_mul, norm_mul, Real.log_mul (by simp) (by simp),
    Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, grow_log, grow_log, neg_add_eq_sub]
  exact h i

lemma rise_diff (t : ℝ) (v v' w : V) :
    ((rise t v' w)⁻¹ * rise t v w).Bound (8 * |t| * dist v v') := by
  refine rise_quot fun i => ?_
  rw [← mul_sub, abs_mul, mul_comm 8, mul_assoc]
  exact mul_le_mul_of_nonneg_left (laws.rate_lip ..) (abs_nonneg _)

lemma mg_cusp :
    ∃ C ≥ 1, ∀ (τ : ℍ), 1 ≤ τ.im → ∀ t : ℝ, |t - τ.im| ≤ 1 →
    ∀ (v w : V), 0 < dlat v → 0 < dlat ((2:ℝ) • w) →
    ∀ b, Real.exp (-b) ≤ dstar v * dstar ((2:ℝ) • w) →
      (mg τ v w * rise t v w).Bound (C+b) := by
  obtain ⟨C,hC,hm⟩ := laws.cusp
  refine ⟨2*C+8, by linarith, fun τ hτ t ht v w hv hw b hd => ?_⟩
  have hq : ((rise τ.im v w)⁻¹ * rise t v w).Bound 8 := by
    refine rise_quot fun i => ?_
    rw [← sub_mul, abs_mul]
    simpa using mul_le_mul ht (laws.rate_bound v w i) (abs_nonneg _) zero_le_one
  have h : (mg τ v w * rise τ.im v w).Bound (2*C+b) := by
    refine cost_both ?_ hd
    rw [mat_mul, mg_mat hv hw, rise, mat_diag]
    exact hm hτ hv hw
  simpa [add_right_comm (2*C), mul_assoc] using h.mul hq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
