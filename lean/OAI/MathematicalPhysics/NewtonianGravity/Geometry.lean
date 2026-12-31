module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Symmetries of the N-body vector field

Time reversal, Galilean increments (here a fixed translation in position and velocity;
along trajectories the position increment will include time dependence), similarity,
orthogonal transformations, relabeling. Also actions on the integrals.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set
open scoped RealInnerProductSpace

variable {ι κ : Type} {d : ℕ} {n : WithTop ℕ∞}

/-! ## Separation under scaling -/

section
variable [Fintype ι] {x y : Config ι d} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, ‖x i - x j‖ = a * ‖y i - y j‖)
include ha h

lemma diameter_of_scale : diameter x = a * diameter y := by
  apply le_antisymm
  · apply diameter_le x (mul_nonneg ha (diameter_nonneg y))
    exact fun i j => (h i j).trans_le (mul_le_mul_of_nonneg_left (le_diameter y i j) ha)
  cases isEmpty_or_nonempty ι
  · have : diameter y ≤ 0 := diameter_le y le_rfl fun i => isEmptyElim i
    exact (mul_nonpos_of_nonneg_of_nonpos ha this).trans (diameter_nonneg x)
  obtain ⟨i, j, heq⟩ := exists_diameter y
  rw [heq, ← h]
  exact le_diameter x i j

lemma minSep_of_scale : minSep x = a * minSep y := by
  cases subsingleton_or_nontrivial ι
  · rw [minSep_of_subsingleton, minSep_of_subsingleton, mul_zero]
  apply le_antisymm
  · obtain ⟨i, j, hij, heq⟩ := exists_minSep y
    rw [heq, ← h]
    exact minSep_le x hij
  obtain ⟨i, j, hij, heq⟩ := exists_minSep x
  rw [heq, h]
  exact mul_le_mul_of_nonneg_left (minSep_le y hij) ha

end

/-! ## Time reversal -/

section

@[simp] lemma reversePhase_fst (z : Phase ι d) : (reversePhase z).1 = z.1 := rfl

@[simp] lemma reversePhase_snd (z : Phase ι d) : (reversePhase z).2 = -z.2 := rfl

@[simp] lemma reversePhase_mem {z : Phase ι d} :
    reversePhase z ∈ ordinary ↔ z ∈ ordinary := Iff.rfl

@[simp] lemma reversePhase_reversePhase (z : Phase ι d) : reversePhase (reversePhase z) = z :=
  Prod.ext rfl (neg_neg _)

namespace Mass
variable [Fintype ι] (m : Mass ι)

@[simp] lemma K_neg (v : Config ι d) : m.K (-v) = m.K v := by
  simp only [K_apply, Pi.neg_apply, norm_neg]

@[simp] lemma H_reversePhase (z : Phase ι d) : m.H (reversePhase z) = m.H z := by
  rw [H, H, reversePhase_fst, reversePhase_snd, K_neg]

@[simp] lemma J_reversePhase (z : Phase ι d) : m.J (reversePhase z) = -m.J z :=
  map_neg _ _

lemma com_reversePhase (z : Phase ι d) :
    m.com (reversePhase z) = ((m.com z).1, -(m.com z).2) := by
  simp only [com_apply, reversePhase_fst, reversePhase_snd, map_neg, smul_neg]

lemma vec_reversePhase (z : Phase ι d) :
    (m.vf d).vec (reversePhase z) = -reversePhase ((m.vf d).vec z) :=
  Prod.ext rfl (neg_neg _).symm

end Mass
end

/-! ## Galilean translations -/

section

def constConfig : V d →L[ℝ] Config ι d := .pi fun _ => 1

def constPhase : (V d × V d) →L[ℝ] Phase ι d := constConfig.prodMap constConfig

@[simp] lemma constConfig_apply (x : V d) (i : ι) : constConfig x i = x := rfl

lemma galilean_apply (w : V d × V d) (z : Phase ι d) :
    galilean w z = z + constPhase w := rfl

lemma galilean_fst (w : V d × V d) (z : Phase ι d) :
    (galilean w z).1 = z.1 + constConfig w.1 := rfl

lemma galilean_snd (w : V d × V d) (z : Phase ι d) :
    (galilean w z).2 = z.2 + constConfig w.2 := rfl

lemma galilean_galilean (u w : V d × V d) (z : Phase ι d) :
    galilean u (galilean w z) = galilean (u + w) z := by
  rw [galilean_apply, galilean_apply, galilean_apply, add_assoc, map_add, add_comm (constPhase u)]

@[simp] lemma galilean_zero (z : Phase ι d) : galilean 0 z = z := by
  rw [galilean_apply, map_zero, add_zero]

lemma add_constConfig_mem {q : Config ι d} (x : V d) :
    q + constConfig x ∈ regularConfig ↔ q ∈ regularConfig := by
  simp only [mem_regularConfig, Pi.add_apply, constConfig_apply, ne_eq, add_left_inj]

@[simp] lemma galilean_mem (w : V d × V d) {z : Phase ι d} :
    galilean w z ∈ ordinary ↔ z ∈ ordinary := add_constConfig_mem w.1

variable [Fintype ι]

lemma diameter_add_constConfig (q : Config ι d) (x : V d) :
    diameter (q + constConfig x) = diameter q := by
  rw [← one_mul (diameter q)]
  apply diameter_of_scale zero_le_one
  intro i j
  simp only [Pi.add_apply, constConfig_apply, add_sub_add_right_eq_sub, one_mul]

lemma minSep_add_constConfig (q : Config ι d) (x : V d) :
    minSep (q + constConfig x) = minSep q := by
  rw [← one_mul (minSep q)]
  apply minSep_of_scale zero_le_one
  intro i j
  simp only [Pi.add_apply, constConfig_apply, add_sub_add_right_eq_sub, one_mul]

namespace Mass
variable (m : Mass ι)

lemma U_add_constConfig (q : Config ι d) (x : V d) : m.U (q + constConfig x) = m.U q := by
  simp only [U, Pi.add_apply, constConfig_apply, add_sub_add_right_eq_sub]

lemma accel_add_constConfig (q : Config ι d) (x : V d) :
    m.accel (q + constConfig x) = m.accel q := by
  funext i
  simp only [accel_apply, Pi.add_apply, constConfig_apply, add_sub_add_right_eq_sub]

lemma central_eq (q : Config ι d) : m.central q = q + constConfig (-m.cm q) :=
  funext fun _ => sub_eq_add_neg _ _

lemma centralPhase_eq (z : Phase ι d) :
    m.centralPhase z = galilean (-m.cm z.1, -m.cm z.2) z :=
  Prod.ext (m.central_eq _) (m.central_eq _)

@[simp] lemma central_mem {q : Config ι d} :
    m.central q ∈ regularConfig ↔ q ∈ regularConfig := by
  rw [central_eq, add_constConfig_mem]

@[simp] lemma centralPhase_mem {z : Phase ι d} :
    m.centralPhase z ∈ ordinary ↔ z ∈ ordinary := m.central_mem

@[simp] lemma diameter_central (q : Config ι d) : diameter (m.central q) = diameter q := by
  rw [central_eq, diameter_add_constConfig]

@[simp] lemma minSep_central (q : Config ι d) : minSep (m.central q) = minSep q := by
  rw [central_eq, minSep_add_constConfig]

lemma vec_galilean (w : V d × V d) (z : Phase ι d) :
    (m.vf d).vec (galilean w z) = galilean (w.2, 0) ((m.vf d).vec z) := by
  simp only [vf_vec, Prod.ext_iff, galilean_fst, galilean_snd, accel_add_constConfig, map_zero,
    add_zero, true_and]

lemma vec_centralPhase (z : Phase ι d) :
    (m.vf d).vec (m.centralPhase z) = m.centralPhase ((m.vf d).vec z) :=
  Prod.ext rfl ((m.accel_central _).trans
    (m.central_of_cm_zero (m.cm_accel _)).symm)

namespace Pos
variable [Nonempty ι] {m} (hm : m.Pos)
include hm

lemma cm_add_constConfig (q : Config ι d) (x : V d) :
    m.cm (q + constConfig x) = m.cm q + x := by
  rw [map_add]
  exact congrArg _ (hm.cm_const x)

lemma com_galilean (w : V d × V d) (z : Phase ι d) :
    m.com (galilean w z) = m.com z + Real.sqrt m.total • w := by
  rw [com_apply, com_apply, galilean_fst, galilean_snd, hm.cm_add_constConfig,
    hm.cm_add_constConfig, smul_add, smul_add]
  rfl

lemma surjective_com : Function.Surjective (m.com (d := d)) := by
  intro w
  use galilean ((Real.sqrt m.total)⁻¹ • w) 0
  rw [hm.com_galilean, map_zero, zero_add, smul_inv_smul₀ (Real.sqrt_pos_of_pos hm.total_pos).ne']

lemma centralPhase_galilean (w : V d × V d) (z : Phase ι d) :
    m.centralPhase (galilean w z) = m.centralPhase z := by
  have h (q : Config ι d) (x : V d) : m.central (q + constConfig x) = m.central q := by
    funext i
    rw [central_apply, hm.cm_add_constConfig, Pi.add_apply, constConfig_apply,
      add_sub_add_right_eq_sub]
    rfl
  exact Prod.ext (h ..) (h ..)

lemma galilean_centralPhase (z : Phase ι d) :
    galilean ((Real.sqrt m.total)⁻¹ • m.com z) (m.centralPhase z) = z := by
  change galilean ((Real.sqrt m.total)⁻¹ • (Real.sqrt m.total • (m.cm z.1, m.cm z.2))) _ = _
  rw [inv_smul_smul₀ (Real.sqrt_pos_of_pos hm.total_pos).ne', centralPhase_eq,
    galilean_galilean]
  change galilean (_ + - (m.cm z.1, m.cm z.2)) _ = _
  rw [add_neg_cancel, galilean_zero]

end Pos
end Mass
end

/-! ## Similarity -/

section

@[simp] lemma similarity_fst (a : ℝ) (z : Phase ι d) :
    (similarity a z).1 = a ^ 2 • z.1 := rfl

@[simp] lemma similarity_snd (a : ℝ) (z : Phase ι d) :
    (similarity a z).2 = a⁻¹ • z.2 := rfl

@[simp] lemma similarity_one (z : Phase ι d) : similarity 1 z = z := by
  apply Prod.ext <;> simp only [similarity_fst, similarity_snd, one_pow, inv_one, one_smul]

lemma similarity_similarity (a b : ℝ) (z : Phase ι d) :
    similarity a (similarity b z) = similarity (a * b) z := by
  apply Prod.ext <;>
    simp only [similarity_fst, similarity_snd, smul_smul, mul_pow, mul_inv]

lemma smul_regularConfig {a : ℝ} (ha : a ≠ 0) {q : Config ι d} :
    a • q ∈ regularConfig ↔ q ∈ regularConfig := by
  simp only [mem_regularConfig, Pi.smul_apply, ne_eq, smul_right_inj ha]

lemma similarity_mem {a : ℝ} (ha : 0 < a) {z : Phase ι d} :
    similarity a z ∈ ordinary ↔ z ∈ ordinary :=
  smul_regularConfig (pow_ne_zero _ ha.ne')

lemma grav_smul {a : ℝ} (ha : 0 ≤ a) (x : V d) :
    grav (a • x) = (a ^ 2)⁻¹ • grav x := by
  rw [grav, grav, norm_smul, Real.norm_of_nonneg ha, mul_pow, mul_inv, smul_smul, smul_smul,
    mul_right_comm]
  congr 2
  rw [pow_succ, mul_inv, mul_assoc]
  rcases ha.eq_or_lt with rfl | h
  · norm_num
  rw [inv_mul_cancel₀ h.ne', mul_one]

variable [Fintype ι]

lemma contDiffAt_similarity {a : ℝ} (ha : a ≠ 0) :
    ContDiffAt ℝ n (similarity (ι := ι) (d := d)) a := by
  refine ContDiffOn.contDiffAt ?_ (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ha)
  refine contDiffOn_clm_apply.mpr fun z =>
    ((contDiffOn_id.pow 2).smul (contDiffOn_const (c := z.1))).prodMk
      ((contDiffOn_id.inv (fun _ hx => hx)).smul (contDiffOn_const (c := z.2)))

lemma diameter_smul (a : ℝ) (q : Config ι d) : diameter (a • q) = |a| * diameter q := by
  refine diameter_of_scale (abs_nonneg _) fun i j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]

lemma minSep_smul (a : ℝ) (q : Config ι d) : minSep (a • q) = |a| * minSep q := by
  refine minSep_of_scale (abs_nonneg _) fun i j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]

namespace Mass
variable (m : Mass ι)

lemma inertia_smul (a : ℝ) (q : Config ι d) : m.inertia (a • q) = a ^ 2 * m.inertia q := by
  rw [inertia, inertia, map_smul, map_smul, smul_apply, smul_smul, sq,
    smul_eq_mul]

lemma radius_smul (a : ℝ) (q : Config ι d) : m.radius (a • q) = |a| * m.radius q := by
  rw [radius, radius, inertia_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma U_smul (a : ℝ) (q : Config ι d) : m.U (a • q) = |a|⁻¹ * m.U q := by
  simp only [U, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_left_comm (2⁻¹ : ℝ) |a|⁻¹,
    Finset.mul_sum, div_eq_inv_mul, mul_inv, mul_assoc]

lemma accel_smul {a : ℝ} (ha : 0 ≤ a) (q : Config ι d) :
    m.accel (a • q) = (a ^ 2)⁻¹ • m.accel q := by
  funext i
  simp only [accel_apply, Pi.smul_apply, ← smul_sub, grav_smul ha, Finset.smul_sum,
    smul_comm ((a ^ 2)⁻¹)]

lemma K_smul (a : ℝ) (v : Config ι d) : m.K (a • v) = a ^ 2 * m.K v := by
  rw [K, K, inertia_smul, mul_div_assoc]

lemma H_similarity (a : ℝ) (z : Phase ι d) :
    m.H (similarity a z) = (a ^ 2)⁻¹ * m.H z := by
  rw [H, H, similarity_fst, similarity_snd, K_smul, U_smul, abs_of_nonneg (sq_nonneg _),
    inv_pow, mul_sub]

lemma J_similarity (a : ℝ) (z : Phase ι d) :
    m.J (similarity a z) = a • m.J z := by
  rw [J, J, similarity_fst, similarity_snd, map_smul (m.form wedge), smul_apply,
    map_smul, smul_smul, sq, mul_right_comm, mul_inv_mul_cancel]

lemma com_similarity (a : ℝ) (z : Phase ι d) :
    m.com (similarity a z) = (a ^ 2 • (m.com z).1, a⁻¹ • (m.com z).2) := by
  simp only [com_apply, similarity_fst, similarity_snd, map_smul, smul_comm (Real.sqrt _)]

lemma vec_similarity (a : ℝ) (z : Phase ι d) :
    (m.vf d).vec (similarity a z) = (a ^ 3)⁻¹ • similarity a ((m.vf d).vec z) := by
  have h : a⁻¹ = (a ^ 3)⁻¹ * a ^ 2 := by
    by_cases ha : a = 0
    · simp [ha]
    rw [pow_succ', mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
  simp only [vf_vec, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, similarity_fst, similarity_snd,
    smul_smul, ← h, true_and]
  rw [← mul_inv, ← pow_succ, accel_smul m (sq_nonneg _), ← pow_mul]

end Mass
end

/-! ## Orthogonal transformations -/

section
variable (R S : V d →L[ℝ] V d)

@[simp] lemma rotateConfig_apply (q : Config ι d) (i : ι) :
    rotateConfig R q i = R (q i) := rfl

@[simp] lemma rotatePhase_fst (z : Phase ι d) :
    (rotatePhase R z).1 = rotateConfig R z.1 := rfl

@[simp] lemma rotatePhase_snd (z : Phase ι d) :
    (rotatePhase R z).2 = rotateConfig R z.2 := rfl

lemma rotatePhase_rotatePhase (z : Phase ι d) :
    rotatePhase R (rotatePhase S z) = rotatePhase (R * S) z := rfl

@[simp] lemma rotateConfig_one (q : Config ι d) : rotateConfig 1 q = q := rfl

@[simp] lemma rotatePhase_one (z : Phase ι d) : rotatePhase 1 z = z := rfl

section
variable {R} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

lemma rotateConfig_mem {q : Config ι d} :
    rotateConfig R q ∈ regularConfig ↔ q ∈ regularConfig := by
  let L : V d →ₗᵢ[ℝ] V d := ⟨R.toLinearMap, hR⟩
  have h : Function.Injective R := L.injective
  simp only [mem_regularConfig, rotateConfig_apply, ne_eq, h.eq_iff]

lemma rotatePhase_mem {z : Phase ι d} :
    rotatePhase R z ∈ ordinary ↔ z ∈ ordinary := rotateConfig_mem hR

lemma grav_map (x : V d) : grav (R x) = R (grav x) := by
  rw [grav, grav, hR, map_smul]

variable [Fintype ι]

lemma diameter_rotateConfig (q : Config ι d) : diameter (rotateConfig R q) = diameter q := by
  rw [← one_mul (diameter q)]
  refine diameter_of_scale zero_le_one fun i j => ?_
  rw [rotateConfig_apply, rotateConfig_apply, ← map_sub, hR, one_mul]

lemma minSep_rotateConfig (q : Config ι d) : minSep (rotateConfig R q) = minSep q := by
  rw [← one_mul (minSep q)]
  refine minSep_of_scale zero_le_one fun i j => ?_
  rw [rotateConfig_apply, rotateConfig_apply, ← map_sub, hR, one_mul]

lemma norm_rotateConfig (q : Config ι d) : ‖rotateConfig R q‖ = ‖q‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun i =>
      (hR (q i)).trans_le (norm_le_pi_norm q i)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (hR (q i)).symm.trans_le (norm_le_pi_norm (rotateConfig R q) i)

lemma norm_rotatePhase (z : Phase ι d) : ‖rotatePhase R z‖ = ‖z‖ := by
  simp only [Prod.norm_def, rotatePhase_fst, rotatePhase_snd, norm_rotateConfig hR]

end

variable [Fintype ι]

lemma contDiff_rotateConfig : ContDiff ℝ n (rotateConfig (ι := ι) (d := d)) :=
  contDiff_clm_apply_iff.mpr fun q =>
    contDiff_pi.mpr fun i => contDiff_id.clm_apply (contDiff_const (c := q i))

lemma contDiff_rotatePhase : ContDiff ℝ n (rotatePhase (ι := ι) (d := d)) :=
  contDiff_clm_apply_iff.mpr fun z =>
    ((contDiff_clm_apply_iff.mp contDiff_rotateConfig) z.1).prodMk
      ((contDiff_clm_apply_iff.mp contDiff_rotateConfig) z.2)

end

namespace Mass
variable [Fintype ι] (m : Mass ι) (R : V d →L[ℝ] V d)

lemma cm_rotateConfig (q : Config ι d) :
    m.cm (rotateConfig R q) = R (m.cm q) := by
  simp only [cm_apply, rotateConfig_apply, map_smul, map_sum]

lemma com_rotatePhase (z : Phase ι d) :
    m.com (rotatePhase R z) = (R (m.com z).1, R (m.com z).2) := by
  simp only [com_apply, rotatePhase_fst, rotatePhase_snd, cm_rotateConfig, map_smul]

lemma J_rotatePhase (z : Phase ι d) :
    m.J (rotatePhase R z) = wedgeMap R (m.J z) := by
  simp only [J_apply, rotatePhase_fst, rotatePhase_snd, rotateConfig_apply, map_sum, map_smul,
    wedgeMap_wedge]

variable {R} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

lemma pairing_rotateConfig (q v : Config ι d) :
    m.pairing (rotateConfig R q) (rotateConfig R v) = m.pairing q v := by
  let L : V d →ₗᵢ[ℝ] V d := ⟨R.toLinearMap, hR⟩
  have h (x y) : ⟪R x, R y⟫ = ⟪x, y⟫ := L.inner_map_map _ _
  simp only [pairing_apply, rotateConfig_apply, h]

lemma U_rotateConfig (q : Config ι d) : m.U (rotateConfig R q) = m.U q := by
  simp only [U, rotateConfig_apply, ← map_sub, hR]

lemma accel_rotateConfig (q : Config ι d) :
    m.accel (rotateConfig R q) = rotateConfig R (m.accel q) := by
  funext i
  simp only [accel_apply, rotateConfig_apply, ← map_sub, grav_map hR, map_sum, map_smul]

lemma K_rotateConfig (v : Config ι d) : m.K (rotateConfig R v) = m.K v := by
  rw [K, K, inertia, inertia, m.pairing_rotateConfig hR]

lemma H_rotatePhase (z : Phase ι d) : m.H (rotatePhase R z) = m.H z := by
  rw [H, H, rotatePhase_fst, rotatePhase_snd, m.K_rotateConfig hR, m.U_rotateConfig hR]

lemma vec_rotatePhase (z : Phase ι d) :
    (m.vf d).vec (rotatePhase R z) = rotatePhase R ((m.vf d).vec z) := by
  simp only [vf_vec, Prod.ext_iff, rotatePhase_fst, rotatePhase_snd, m.accel_rotateConfig hR,
    true_and]

end Mass

/-! ## Relabeling -/

section
variable (e : ι ≃ κ)

@[simp] lemma relabelConfig_apply (q : Config ι d) (i : κ) :
    relabelConfig e q i = q (e.symm i) := rfl

@[simp] lemma relabelPhase_fst (z : Phase ι d) :
    (relabelPhase e z).1 = relabelConfig e z.1 := rfl

@[simp] lemma relabelPhase_snd (z : Phase ι d) :
    (relabelPhase e z).2 = relabelConfig e z.2 := rfl

@[simp] lemma relabelConfig_symm_apply_apply (q : Config ι d) :
    relabelConfig e.symm (relabelConfig e q) = q := by
  funext i
  rw [relabelConfig_apply, relabelConfig_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

@[simp] lemma relabelConfig_apply_symm_apply (q : Config κ d) :
    relabelConfig e (relabelConfig e.symm q) = q := relabelConfig_symm_apply_apply e.symm _

@[simp] lemma relabelPhase_symm_apply_apply (z : Phase ι d) :
    relabelPhase e.symm (relabelPhase e z) = z := by
  simp only [Prod.ext_iff, relabelPhase_fst, relabelPhase_snd, relabelConfig_symm_apply_apply,
    true_and]

@[simp] lemma relabelPhase_apply_symm_apply (z : Phase κ d) :
    relabelPhase e (relabelPhase e.symm z) = z := relabelPhase_symm_apply_apply e.symm _

@[simp] lemma relabelConfig_mem {q : Config ι d} :
    relabelConfig e q ∈ regularConfig ↔ q ∈ regularConfig := by
  simp only [mem_regularConfig, e.forall_congr_left, relabelConfig_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

@[simp] lemma relabelPhase_mem {z : Phase ι d} :
    relabelPhase e z ∈ ordinary ↔ z ∈ ordinary := relabelConfig_mem e

@[simp] lemma diameter_relabelConfig (q : Config ι d) :
    diameter (relabelConfig e q) = diameter q :=
  congrArg Metric.diam (e.symm.surjective.range_comp q)

@[simp] lemma minSep_relabelConfig (q : Config ι d) :
    minSep (relabelConfig e q) = minSep q := by
  simp only [minSep, e.exists_congr_left, relabelConfig_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

variable [Fintype ι] [Fintype κ]

@[simp] lemma norm_relabelConfig (q : Config ι d) : ‖relabelConfig e q‖ = ‖q‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun i => norm_le_pi_norm q (e.symm i)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _), e.forall_congr_left]
  exact norm_le_pi_norm (relabelConfig e q)

@[simp] lemma norm_relabelPhase (z : Phase ι d) : ‖relabelPhase e z‖ = ‖z‖ := by
  simp only [Prod.norm_def, relabelPhase_fst, relabelPhase_snd, norm_relabelConfig]

end

namespace Mass
variable (m : Mass ι) (e : ι ≃ κ)

@[simp] lemma relabel_apply (i : κ) : m.relabel e i = m (e.symm i) := rfl

@[simp] lemma relabel_relabel_symm : (m.relabel e).relabel e.symm = m := by
  funext i
  rw [relabel_apply, relabel_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

@[simp] lemma relabel_symm_relabel (k : Mass κ) : (k.relabel e.symm).relabel e = k :=
  k.relabel_relabel_symm e.symm

lemma Pos.relabel {m : Mass ι} (hm : m.Pos) (e : ι ≃ κ) : (m.relabel e).Pos :=
  fun _ => hm _

variable [Fintype ι] [Fintype κ]

@[simp] lemma total_relabel : (m.relabel e).total = m.total :=
  e.symm.sum_comp m

lemma cm_relabelConfig (q : Config ι d) :
    (m.relabel e).cm (relabelConfig e q) = m.cm q := by
  simp only [cm_apply, relabelConfig_apply, total_relabel, relabel_apply, ← e.symm.sum_comp]

lemma com_relabelPhase (z : Phase ι d) :
    (m.relabel e).com (relabelPhase e z) = m.com z := by
  simp only [com_apply, relabelPhase_fst, relabelPhase_snd, cm_relabelConfig, total_relabel]

lemma U_relabelConfig (q : Config ι d) :
    (m.relabel e).U (relabelConfig e q) = m.U q := by
  simp only [U, relabelConfig_apply, relabel_apply, ← e.symm.sum_comp]

lemma accel_relabelConfig (q : Config ι d) :
    (m.relabel e).accel (relabelConfig e q) = relabelConfig e (m.accel q) := by
  funext i
  simp only [accel_apply, relabelConfig_apply, relabel_apply, ← e.symm.sum_comp]

lemma pairing_relabelConfig (q v : Config ι d) :
    (m.relabel e).pairing (relabelConfig e q) (relabelConfig e v) = m.pairing q v := by
  simp only [pairing_apply, relabelConfig_apply, relabel_apply, ← e.symm.sum_comp]

lemma K_relabelConfig (v : Config ι d) :
    (m.relabel e).K (relabelConfig e v) = m.K v := by
  rw [K, K, inertia, inertia, pairing_relabelConfig]

lemma H_relabelPhase (z : Phase ι d) :
    (m.relabel e).H (relabelPhase e z) = m.H z := by
  rw [H, H, relabelPhase_fst, relabelPhase_snd, K_relabelConfig, U_relabelConfig]

lemma J_relabelPhase (z : Phase ι d) :
    (m.relabel e).J (relabelPhase e z) = m.J z := by
  simp only [J_apply, relabelPhase_fst, relabelPhase_snd, relabelConfig_apply, relabel_apply,
    ← e.symm.sum_comp]

lemma vec_relabelPhase (z : Phase ι d) :
    ((m.relabel e).vf d).vec (relabelPhase e z) = relabelPhase e ((m.vf d).vec z) := by
  simp only [vf_vec, Prod.ext_iff, relabelPhase_fst, relabelPhase_snd, accel_relabelConfig,
    true_and]

end Mass
end OAI.MathematicalPhysics.NewtonianGravity
