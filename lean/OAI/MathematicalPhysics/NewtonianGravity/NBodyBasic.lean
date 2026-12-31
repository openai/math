module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Center
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Newtonian N-body coordinates

Basic estimates, positive mass bounds, quadratic identities and splitting
of the center of mass. Also analytic regularity, including dependence on masses,
and values of derivatives. In particular the differentials of the integrals,
giving infinitesimal conservation laws; and nonvanishing of the energy differential.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set
open scoped RealInnerProductSpace

variable {ι : Type} {d : ℕ} {n : WithTop ℕ∞} [Fintype ι] (m : Mass ι)

/-! ## Separations -/

section

variable (q : Config ι d)

omit [Fintype ι] in
lemma diameter_nonneg : 0 ≤ diameter q :=
  Metric.diam_nonneg

lemma le_diameter (i j : ι) : ‖q i - q j‖ ≤ diameter q := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (finite_range q).isBounded (mem_range_self i) (mem_range_self j)

omit [Fintype ι] in
lemma diameter_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ i j, ‖q i - q j‖ ≤ a) :
    diameter q ≤ a := by
  apply Metric.diam_le_of_forall_dist_le ha
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [dist_eq_norm]
  exact h i j

lemma exists_diameter [Nonempty ι] : ∃ i j, diameter q = ‖q i - q j‖ := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun ij : ι × ι => ‖q ij.1 - q ij.2‖
  exact ⟨i, j, le_antisymm (diameter_le q (norm_nonneg _) fun a b => h (a, b))
    (le_diameter q i j)⟩

lemma diameter_le_norm : diameter q ≤ 2 * ‖q‖ := by
  rw [two_mul]
  exact diameter_le q (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun i j =>
    (norm_sub_le ..).trans (add_le_add (norm_le_pi_norm q i) (norm_le_pi_norm q j))

private lemma sep_le (x y : Config ι d) (i j : ι) :
    ‖x i - x j‖ ≤ ‖y i - y j‖ + 2 * ‖x - y‖ := by
  refine (norm_le_insert' _ (y i - y j)).trans (add_le_add le_rfl ?_)
  rw [sub_sub_sub_comm]
  exact (le_diameter (x - y) i j).trans (diameter_le_norm _)

lemma lipschitzWith_diameter : LipschitzWith 2 (diameter : Config ι d → ℝ) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  rw [NNReal.coe_ofNat, dist_eq_norm]
  exact diameter_le x
    (add_nonneg (diameter_nonneg y) (mul_nonneg zero_le_two (norm_nonneg _))) fun i j =>
      (sep_le x y i j).trans (add_le_add (le_diameter y i j) le_rfl)

lemma continuous_diameter : Continuous (diameter : Config ι d → ℝ) :=
  lipschitzWith_diameter.continuous

omit [Fintype ι] in
lemma minSep_le {i j : ι} (h : i ≠ j) : minSep q ≤ ‖q i - q j‖ := by
  refine csInf_le ?_ ⟨i, j, h, rfl⟩
  use 0
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [Fintype ι] in
lemma minSep_of_subsingleton [Subsingleton ι] : minSep q = 0 := by
  have h : {r | ∃ i j, i ≠ j ∧ ‖q i - q j‖ = r} = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨_, i, j, hij, _⟩
    exact hij (Subsingleton.elim _ _)
  rw [minSep, h, Real.sInf_empty]

lemma exists_minSep [Nontrivial ι] : ∃ i j, i ≠ j ∧ minSep q = ‖q i - q j‖ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let P := {ij : ι × ι // ij.1 ≠ ij.2}
  have : Nonempty P := ⟨⟨(a, b), hab⟩⟩
  obtain ⟨⟨⟨i, j⟩, hij⟩, h⟩ := Finite.exists_min fun p : P => ‖q p.1.1 - q p.1.2‖
  refine ⟨i, j, hij, le_antisymm (minSep_le q hij) (le_csInf ⟨_, i, j, hij, rfl⟩ ?_)⟩
  rintro _ ⟨k, l, hkl, rfl⟩
  exact h ⟨(k, l), hkl⟩

lemma minSep_nonneg : 0 ≤ minSep q := by
  cases subsingleton_or_nontrivial ι
  · exact (minSep_of_subsingleton q).ge
  obtain ⟨_, _, _, h⟩ := exists_minSep q
  exact h ▸ norm_nonneg _

lemma minSep_le_diameter : minSep q ≤ diameter q := by
  cases subsingleton_or_nontrivial ι
  · rw [minSep_of_subsingleton]; exact diameter_nonneg q
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact (minSep_le q hij).trans (le_diameter q i j)

lemma lipschitzWith_minSep : LipschitzWith 2 (minSep : Config ι d → ℝ) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  rw [NNReal.coe_ofNat, dist_eq_norm]
  cases subsingleton_or_nontrivial ι
  · rw [minSep_of_subsingleton, minSep_of_subsingleton, zero_add]
    exact mul_nonneg zero_le_two (norm_nonneg _)
  obtain ⟨i, j, hij, h⟩ := exists_minSep y
  rw [h]
  exact (minSep_le x hij).trans (sep_le x y i j)

lemma continuous_minSep : Continuous (minSep : Config ι d → ℝ) :=
  lipschitzWith_minSep.continuous

variable [Nontrivial ι] {q}

lemma minSep_pos_iff : 0 < minSep q ↔ q ∈ regularConfig := by
  rw [mem_regularConfig]
  constructor
  · exact fun h i j hij => sub_ne_zero.mp (norm_pos_iff.mp (h.trans_le (minSep_le q hij)))
  intro h
  obtain ⟨i, j, hij, heq⟩ := exists_minSep q
  rw [heq]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (h hij))

lemma diameter_pos (hq : q ∈ regularConfig) : 0 < diameter q :=
  (minSep_pos_iff.mpr hq).trans_le (minSep_le_diameter q)

omit [Fintype ι] in
lemma regularConfig_ne_zero (hq : q ∈ regularConfig) : q ≠ 0 := by
  rintro rfl
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact mem_regularConfig.mp hq hij rfl

end

/-! ## Center of mass -/

namespace Mass

lemma cm_apply (q : Config ι d) :
    m.cm q = m.total⁻¹ • ∑ i, m i • q i :=
  m.center_apply _ q

lemma central_apply (q : Config ι d) (i : ι) :
    m.central q i = q i - m.cm q := rfl

lemma com_apply (z : Phase ι d) :
    m.com z = (Real.sqrt m.total • m.cm z.1, Real.sqrt m.total • m.cm z.2) := rfl

lemma centralPhase_apply (z : Phase ι d) :
    m.centralPhase z = (m.central z.1, m.central z.2) := rfl

@[simp] lemma centralPhase_fst (z : Phase ι d) : (m.centralPhase z).1 = m.central z.1 := rfl

@[simp] lemma centralPhase_snd (z : Phase ι d) : (m.centralPhase z).2 = m.central z.2 := rfl

@[simp] lemma central_sub (q : Config ι d) (i j : ι) :
    m.central q i - m.central q j = q i - q j :=
  sub_sub_sub_cancel_right _ _ (m.cm q)

lemma central_of_cm_zero {q : Config ι d} (h : m.cm q = 0) : m.central q = q := by
  funext i; rw [central_apply, h, sub_zero]

lemma Pos.smul_cm {m : Mass ι} (hm : m.Pos) (q : Config ι d) :
    m.total • m.cm q = ∑ i, m i • q i :=
  hm.smul_center _ q

namespace Pos
variable [Nonempty ι] {m} (hm : m.Pos)
include hm

lemma cm_const (x : V d) : m.cm (fun _ => x) = x :=
  hm.center_const Finset.univ_nonempty x

lemma cm_central (q : Config ι d) : m.cm (m.central q) = 0 := by
  change m.cm (q - fun _ => m.cm q) = 0
  rw [map_sub, hm.cm_const, sub_self]

lemma com_centralPhase (z : Phase ι d) : m.com (m.centralPhase z) = 0 := by
  simp only [com_apply, centralPhase_fst, centralPhase_snd, hm.cm_central, smul_zero]
  rfl

lemma com_eq_zero {z : Phase ι d} :
    m.com z = 0 ↔ m.cm z.1 = 0 ∧ m.cm z.2 = 0 := by
  rw [com_apply, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, smul_eq_zero, (Real.sqrt_pos_of_pos hm.total_pos).ne',
    false_or]

lemma centralPhase_of_com_zero {z : Phase ι d} (h : m.com z = 0) : m.centralPhase z = z := by
  obtain ⟨h₁, h₂⟩ := hm.com_eq_zero.mp h
  exact Prod.ext (m.central_of_cm_zero h₁) (m.central_of_cm_zero h₂)

omit [Nonempty ι] in
lemma norm_cm_le (q : Config ι d) : ‖m.cm q‖ ≤ ‖q‖ :=
  hm.norm_center_le_norm Finset.univ q

lemma norm_central_le (q : Config ι d) : ‖m.central q‖ ≤ diameter q :=
  (pi_norm_le_iff_of_nonneg (diameter_nonneg q)).mpr fun i =>
    hm.norm_sub_center_le Finset.univ_nonempty (fun j _ => le_diameter q i j)

lemma norm_le_cm_add_diameter (q : Config ι d) : ‖q‖ ≤ ‖m.cm q‖ + diameter q := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (diameter_nonneg q))]
  intro i
  refine (norm_le_insert' _ (m.cm q)).trans (add_le_add le_rfl ?_)
  exact (norm_le_pi_norm (m.central q) i).trans (hm.norm_central_le q)

end Pos

/-! ## Quadratic identities -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Pos
variable {m} (hm : m.Pos)
include hm

lemma form_const_left (B : V d →L[ℝ] V d →L[ℝ] F) (x : V d) (q : Config ι d) :
    m.form B (fun _ => x) q = m.total • B x (m.cm q) := by
  rw [form_apply, ← map_smul, hm.smul_cm, map_sum]
  simp only [map_smul]

lemma form_const_right (B : V d →L[ℝ] V d →L[ℝ] F) (q : Config ι d) (y : V d) :
    m.form B q (fun _ => y) = m.total • B (m.cm q) y := by
  rw [form_apply]
  change _ = m.total • B.flip y (m.cm q)
  rw [← map_smul, hm.smul_cm, map_sum]
  simp only [map_smul, ContinuousLinearMap.flip_apply]

lemma form_split [Nonempty ι] (B : V d →L[ℝ] V d →L[ℝ] F) (q v : Config ι d) :
    m.form B q v = m.form B (m.central q) (m.central v) + m.total • B (m.cm q) (m.cm v) := by
  have h₁ : m.form B (m.central q) v =
      m.form B q v - m.total • B (m.cm q) (m.cm v) := by
    change m.form B (q - fun _ => m.cm q) v = _
    rw [map_sub, sub_apply, hm.form_const_left]
  have h₂ : m.form B (m.central q) (m.central v) = m.form B (m.central q) v := by
    change m.form B _ (v - fun _ => m.cm v) = _
    rw [map_sub, hm.form_const_right, hm.cm_central, map_zero, zero_apply, smul_zero, sub_zero]
  rw [h₂, h₁, sub_add_cancel]

end Pos
end

lemma pairing_comm (q v : Config ι d) : m.pairing q v = m.pairing v q := by
  rw [pairing_apply, pairing_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (q i)]

@[simp] lemma form_wedge_self (q : Config ι d) : m.form wedge q q = 0 := by
  simp only [form_apply, wedge_self, smul_zero, Finset.sum_const_zero]

lemma form_wedge_swap (q v : Config ι d) : m.form wedge q v = -m.form wedge v q := by
  rw [form_apply, form_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [wedge_swap (q i), smul_neg]

lemma inertia_apply (q : Config ι d) :
    m.inertia q = ∑ i, m i * ‖q i‖ ^ 2 := by
  simp only [inertia, pairing_apply, real_inner_self_eq_norm_sq]

lemma K_apply (v : Config ι d) :
    m.K v = (∑ i, m i * ‖v i‖ ^ 2) / 2 := by
  rw [K, inertia_apply]

lemma two_mul_K (v : Config ι d) : 2 * m.K v = m.inertia v :=
  mul_div_cancel₀ _ (by norm_num)

lemma K_eq_H_add_U (z : Phase ι d) : m.K z.2 = m.H z + m.U z.1 := by
  rw [H, sub_add_cancel]

lemma radius_nonneg (q : Config ι d) : 0 ≤ m.radius q := Real.sqrt_nonneg _

/-- Smallest mass (for nonempty systems). -/
def minMass : ℝ := sInf (range m)

lemma minMass_le (i : ι) : m.minMass ≤ m i :=
  csInf_le (finite_range m).bddBelow (mem_range_self i)

namespace Pos
variable {m} (hm : m.Pos)
include hm

lemma minMass_pos [Nonempty ι] : 0 < m.minMass := by
  obtain ⟨i, hi⟩ := Finite.exists_min m
  refine (hm i).trans_le (le_csInf (range_nonempty m) ?_)
  rintro _ ⟨j, rfl⟩
  exact hi j

lemma inertia_nonneg (q : Config ι d) : 0 ≤ m.inertia q := by
  rw [inertia_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)

lemma radius_sq (q : Config ι d) : (m.radius q) ^ 2 = m.inertia q :=
  Real.sq_sqrt (hm.inertia_nonneg _)

lemma K_nonneg (v : Config ι d) : 0 ≤ m.K v :=
  div_nonneg (hm.inertia_nonneg _) zero_le_two

lemma inertia_pos {q : Config ι d} (hq : q ≠ 0) : 0 < m.inertia q := by
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := not_forall.mp (fun h => hq (funext h))
  rw [inertia_apply]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hm i) (pow_pos (norm_pos_iff.mpr hi) _)⟩

lemma norm_form_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : V d →L[ℝ] V d →L[ℝ] F) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (q v : Config ι d) :
    ‖m.form B q v‖ ≤ m.radius q * m.radius v := by
  rw [form_apply, radius, radius, inertia_apply, inertia_apply]
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le _
    (fun i => mul_nonneg (hm i).le (sq_nonneg _))
    (fun i => mul_nonneg (hm i).le (sq_nonneg _)))
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (hm i).le, Real.sqrt_mul (hm i).le,
    Real.sqrt_mul (hm i).le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    mul_mul_mul_comm (Real.sqrt _) _ _ _, Real.mul_self_sqrt (hm i).le]
  exact mul_le_mul_of_nonneg_left (hB _ _) (hm i).le

lemma radius_pos {q : Config ι d} (hq : q ≠ 0) : 0 < m.radius q :=
  Real.sqrt_pos_of_pos (hm.inertia_pos hq)

lemma radius_pos_of_mem [Nontrivial ι] {q : Config ι d} (hq : q ∈ regularConfig) :
    0 < m.radius q :=
  hm.radius_pos (regularConfig_ne_zero hq)

lemma abs_pairing_le (q v : Config ι d) :
    |m.pairing q v| ≤ m.radius q * m.radius v :=
  hm.norm_form_le (innerSL ℝ) norm_inner_le_norm q v

lemma norm_J_le (z : Phase ι d) :
    ‖m.J z‖ ≤ m.radius z.1 * m.radius z.2 :=
  hm.norm_form_le wedge norm_wedge_le z.1 z.2

lemma radSpeed_sq_le (z : Phase ι d) :
    (m.radSpeed z) ^ 2 ≤ 2 * m.K z.2 := by
  rw [two_mul_K, ← hm.radius_sq, sq_le_sq, radSpeed, abs_div,
    abs_of_nonneg (m.radius_nonneg _), abs_of_nonneg (m.radius_nonneg _)]
  apply div_le_of_le_mul₀ (m.radius_nonneg _) (m.radius_nonneg _)
  rw [mul_comm]
  exact hm.abs_pairing_le _ _

lemma le_inertia (q : Config ι d) (i : ι) :
    m i * ‖q i‖ ^ 2 ≤ m.inertia q := by
  rw [inertia_apply]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hm j).le (sq_nonneg ‖q j‖))
    (Finset.mem_univ i)

lemma inertia_le (q : Config ι d) : m.inertia q ≤ m.total * ‖q‖ ^ 2 := by
  rw [inertia_apply, total, weight, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm q i) _) (hm i).le

lemma radius_le (q : Config ι d) : m.radius q ≤ Real.sqrt m.total * ‖q‖ := by
  have h := Real.sqrt_le_sqrt (hm.inertia_le q)
  rwa [Real.sqrt_mul (hm.weight_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

variable [Nonempty ι]

lemma norm_le_radius (q : Config ι d) : ‖q‖ ≤ (Real.sqrt m.minMass)⁻¹ * m.radius q := by
  have hp := Real.sqrt_pos_of_pos hm.minMass_pos
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le) (m.radius_nonneg _))]
  intro i
  rw [le_inv_mul_iff₀ hp]
  apply le_of_sq_le_sq _ (m.radius_nonneg _)
  rw [mul_pow, Real.sq_sqrt hm.minMass_pos.le, hm.radius_sq]
  exact (mul_le_mul_of_nonneg_right (m.minMass_le i) (sq_nonneg _)).trans (hm.le_inertia q i)

lemma diameter_le_radius (q : Config ι d) :
    diameter q ≤ (2 / Real.sqrt m.minMass) * m.radius q := by
  rw [div_eq_mul_inv, mul_assoc]
  exact (diameter_le_norm q).trans (mul_le_mul_of_nonneg_left (hm.norm_le_radius q) zero_le_two)

lemma radius_le_diameter {q : Config ι d} (hq : m.cm q = 0) :
    m.radius q ≤ Real.sqrt m.total * diameter q := by
  have h := hm.norm_central_le q
  rw [m.central_of_cm_zero hq] at h
  exact (hm.radius_le q).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

lemma pairing_split (q v : Config ι d) :
    m.pairing q v = m.pairing (m.central q) (m.central v) + m.total * ⟪m.cm q, m.cm v⟫ :=
  hm.form_split (innerSL ℝ) q v

lemma inertia_split (q : Config ι d) :
    m.inertia q = m.inertia (m.central q) + m.total * ‖m.cm q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact hm.pairing_split q q

lemma inertia_central_le (q : Config ι d) : m.inertia (m.central q) ≤ m.inertia q := by
  rw [hm.inertia_split q]
  exact le_add_of_nonneg_right (mul_nonneg hm.total_pos.le (sq_nonneg _))

lemma K_central_le (v : Config ι d) : m.K (m.central v) ≤ m.K v :=
  div_le_div_of_nonneg_right (hm.inertia_central_le v) zero_le_two

lemma J_split (z : Phase ι d) :
    m.J z = m.J (m.centralPhase z) + wedge (m.com z).1 (m.com z).2 := by
  rw [com_apply]
  simp only [map_smul, smul_apply, smul_smul, Real.mul_self_sqrt hm.total_pos.le]
  exact hm.form_split wedge z.1 z.2

end Pos
end Mass

/-! ## The pairwise kernel -/

@[simp] lemma grav_zero : grav (0 : V d) = 0 :=
  smul_zero _

@[simp] lemma grav_neg (x : V d) : grav (-x) = -grav x := by
  rw [grav, norm_neg, smul_neg]; rfl

lemma norm_grav (x : V d) : ‖grav x‖ = (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [grav, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ, mul_inv,
    mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

lemma inner_grav (x : V d) : ⟪x, grav x⟫ = ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [grav, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_succ', mul_inv,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)), mul_one]

lemma wedge_grav (x : V d) : wedge x (grav x) = 0 := by
  rw [grav, map_smul, wedge_self, smul_zero]

private lemma grav_bound {u v a D : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v)
    (hd : |u - v| ≤ D) :
    |(u ^ 3)⁻¹ - (v ^ 3)⁻¹| * u + |(v ^ 3)⁻¹| * D ≤ 4 * D / a ^ 3 := by
  have pu := ha.trans_le hu
  have pv := ha.trans_le hv
  have iv := inv_anti₀ ha hv
  have im : max u⁻¹ v⁻¹ ≤ a⁻¹ := max_le (inv_anti₀ ha hu) iv
  have pD := (abs_nonneg _).trans hd
  rw [abs_of_pos (show 0 < (v ^ 3)⁻¹ by positivity), ← inv_pow, ← inv_pow]
  have h := abs_pow_sub_pow_le u⁻¹ v⁻¹ 3
  rw [abs_of_pos (inv_pos.mpr pu), abs_of_pos (inv_pos.mpr pv), inv_sub_inv' pu.ne' pv.ne',
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr pu), abs_of_pos (inv_pos.mpr pv),
    abs_sub_comm v, Nat.cast_ofNat, show 3-1 = (2:ℕ) by rfl] at h
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h pu.le) le_rfl)
  calc
    _ ≤ u⁻¹ * D * a⁻¹ * 3 * a⁻¹ ^ 2 * u + a⁻¹ ^ 3 * D := by gcongr
    _ = _ := by field_simp; ring

lemma norm_grav_sub_le {x y : V d} {a : ℝ} (ha : 0 < a) (hx : a ≤ ‖x‖) (hy : a ≤ ‖y‖) :
    ‖grav x - grav y‖ ≤ 4 * ‖x - y‖ / a ^ 3 := by
  unfold grav
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((‖y‖ ^ 3)⁻¹ • x) _).trans ?_
  rw [← sub_smul, ← smul_sub, norm_smul, norm_smul]
  exact grav_bound ha hx hy (abs_norm_sub_norm_le x y)

private lemma dx_inv_norm {x : V d} (hx : x ≠ 0) (y : V d) :
    Dx x y (fun z => ‖z‖⁻¹) (-⟪grav x, y⟫) := by
  apply (((Dx.id x y).norm hx).inv (norm_ne_zero_iff.mpr hx)).congr
  rw [grav, real_inner_smul_left, neg_div, div_div, ← pow_succ', div_eq_inv_mul]

lemma fderiv_inv_norm_apply {x : V d} (hx : x ≠ 0) (y : V d) :
    fderiv ℝ (fun z => ‖z‖⁻¹) x y = -⟪grav x, y⟫ :=
  (dx_inv_norm hx y).eq

lemma fderiv_grav_apply {x : V d} (hx : x ≠ 0) (y : V d) :
    fderiv ℝ grav x y = (‖x‖ ^ 3)⁻¹ • y - (3 * ⟪x, y⟫ / ‖x‖ ^ 5) • x := by
  have hn := norm_ne_zero_iff.mpr hx
  have hd := (((Dx.id x y).norm hx).pow 3).inv (pow_ne_zero 3 hn)
  refine ((hd.smul (Dx.id x y)).congr ?_).eq
  rw [add_comm, sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  field_simp

/-! ## Potential and acceleration -/

namespace Mass

lemma vf_dom : (m.vf d).dom = ordinary := rfl

lemma vf_vec (z : Phase ι d) : (m.vf d).vec z = (z.2, m.accel z.1) := rfl

lemma accel_apply (q : Config ι d) (i : ι) :
    m.accel q i = ∑ j, m j • grav (q j - q i) := rfl

@[simp] lemma U_central (q : Config ι d) : m.U (m.central q) = m.U q := by
  simp only [U, central_sub]

@[simp] lemma accel_central (q : Config ι d) : m.accel (m.central q) = m.accel q := by
  funext i; simp only [accel_apply, central_sub]

private lemma symmetrize {F : Type*} [AddCommGroup F] [Module ℝ F] (f : ι → ι → F) :
    ∑ i, ∑ j, f i j = (2⁻¹ : ℝ) • ∑ i, ∑ j, (f i j + f j i) := by
  simp only [Finset.sum_add_distrib]
  rw [show ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j from Finset.sum_comm,
    ← two_smul ℝ, inv_smul_smul₀ (NeZero.ne (2 : ℝ))]

lemma U_eq_sum [LinearOrder ι] (q : Config ι d) :
    m.U q = ∑ i, ∑ j with i < j, m i * m j / ‖q i - q j‖ := by
  rw [U, div_eq_inv_mul]
  simp only [Finset.sum_filter]
  symm
  rw [symmetrize, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · simp
  · rw [ite_eq_left h, ite_eq_right h.not_gt, zero_add, mul_comm (m j), norm_sub_rev]

namespace Pos
variable {m} (hm : m.Pos)
include hm

lemma H_split [Nonempty ι] (z : Phase ι d) :
    m.H z = m.H (m.centralPhase z) + ‖(m.com z).2‖ ^ 2 / 2 := by
  rw [H, H, K, K, hm.inertia_split z.2, centralPhase_fst, U_central, centralPhase_snd,
    add_div, add_sub_right_comm, com_apply]
  simp only [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hm.total_pos.le]

omit [Fintype ι] in
private lemma pair_nonneg (q : Config ι d) (i j : ι) :
    0 ≤ m i * m j / ‖q i - q j‖ :=
  div_nonneg (mul_nonneg (hm i).le (hm j).le) (norm_nonneg _)

lemma U_nonneg (q : Config ι d) : 0 ≤ m.U q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hm.pair_nonneg ..)
    zero_le_two

lemma le_U (q : Config ι d) (i j : ι) : m i * m j / ‖q i - q j‖ ≤ m.U q := by
  by_cases hij : i = j
  · rw [hij, sub_self, norm_zero, div_zero]
    exact hm.U_nonneg q
  rw [U, le_div_iff₀' zero_lt_two, two_mul]
  refine le_trans ?_ (Finset.add_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => hm.pair_nonneg ..)
    (Finset.mem_univ _) (Finset.mem_univ _) hij)
  apply add_le_add
  · exact Finset.single_le_sum (fun k _ => hm.pair_nonneg q i k) (Finset.mem_univ j)
  · rw [mul_comm, norm_sub_rev]
    exact Finset.single_le_sum (fun k _ => hm.pair_nonneg q j k) (Finset.mem_univ i)

variable [Nontrivial ι] {q : Config ι d}

lemma le_U_minSep : m.minMass ^ 2 / minSep q ≤ m.U q := by
  obtain ⟨i, j, _, heq⟩ := exists_minSep q
  rw [heq, sq]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (m.minMass_le i) (m.minMass_le j) hm.minMass_pos.le (hm i).le)
    (norm_nonneg _)).trans (hm.le_U q i j)

lemma U_pos (hq : q ∈ regularConfig) : 0 < m.U q :=
  lt_of_lt_of_le (div_pos (pow_pos hm.minMass_pos _) (minSep_pos_iff.mpr hq)) hm.le_U_minSep

lemma U_le (hq : q ∈ regularConfig) : m.U q ≤ m.total ^ 2 / (2 * minSep q) := by
  rw [mul_comm 2, ← div_div, sq, U]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [total, weight, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := mul_nonneg (hm i).le (hm j).le
  by_cases hij : i = j
  · subst j
    rw [sub_self, norm_zero, div_zero]
    exact div_nonneg h (minSep_nonneg q)
  exact div_le_div_of_nonneg_left h (minSep_pos_iff.mpr hq) (minSep_le q hij)

lemma norm_accel_le (hq : q ∈ regularConfig) :
    ‖m.accel q‖ ≤ m.total / minSep q ^ 2 := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hm.total_pos.le (sq_nonneg _))).mpr fun i => ?_
  rw [accel_apply, total, weight, Finset.sum_div]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (hm j).le, norm_grav, ← div_eq_mul_inv]
  by_cases hij : j = i
  · subst j
    rw [sub_self, norm_zero, sq, zero_mul, div_zero]
    exact div_nonneg (hm i).le (sq_nonneg _)
  exact div_le_div_of_nonneg_left (hm j).le (pow_pos (minSep_pos_iff.mpr hq) _)
    (pow_le_pow_left₀ (minSep_nonneg q) (minSep_le q hij) _)

end Pos

lemma sum_accel (q : Config ι d) : ∑ i, m i • m.accel q i = 0 := by
  simp only [accel_apply, Finset.smul_sum, smul_smul]
  rw [symmetrize]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [mul_comm (m j), ← neg_sub (q j) (q i), grav_neg, smul_neg, add_neg_cancel]

@[simp] lemma cm_accel (q : Config ι d) : m.cm (m.accel q) = 0 := by
  rw [cm_apply, sum_accel, smul_zero]

lemma form_accel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : V d →L[ℝ] V d →L[ℝ] F) (q v : Config ι d) :
    m.form B v (m.accel q) =
      (2⁻¹ : ℝ) • ∑ i, ∑ j, (m i * m j) • B (v i - v j) (grav (q j - q i)) := by
  conv_lhs => simp only [form_apply, accel_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [symmetrize]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm (m j), ← neg_sub (q j) (q i), grav_neg, map_neg, ← smul_add, map_sub, sub_apply,
    ← sub_eq_add_neg]

lemma pairing_accel (q : Config ι d) :
    m.pairing q (m.accel q) = -m.U q := by
  rw [pairing, form_accel, U, div_eq_inv_mul, ← mul_neg, ← Finset.sum_neg_distrib,
    smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [innerSL_apply_apply, ← neg_sub (q i) (q j), grav_neg, inner_neg_right, inner_grav,
    smul_eq_mul, mul_neg, div_eq_mul_inv]

lemma form_wedge_accel (q : Config ι d) :
    m.form wedge q (m.accel q) = 0 := by
  rw [form_accel]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [← neg_sub (q i) (q j), grav_neg, map_neg, wedge_grav, neg_zero, smul_zero]

variable {q : Config ι d} {z : Phase ι d}

/-! ## Smoothness, jointly in masses -/

lemma isOpen_pos : IsOpen {m : Mass ι | m.Pos} := by
  have : {m : Mass ι | m.Pos} = ⋂ i, {m | 0 < m i} := by
    ext; simp only [mem_ofPred, mem_iInter, Pos]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

lemma contDiff_total : ContDiff ℝ n (fun m : Mass ι => m.total) := by
  unfold total weight
  exact ContDiff.sum fun i _ => contDiff_apply _ _ i

lemma contDiff_form {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : V d →L[ℝ] V d →L[ℝ] F) :
    ContDiff ℝ n (fun m : Mass ι => m.form B) := by
  refine contDiff_clm_apply_iff.mpr fun x => contDiff_clm_apply_iff.mpr fun y => ?_
  simp only [form_apply]
  exact ContDiff.sum fun i _ => (contDiff_apply _ _ i).smul contDiff_const

lemma contDiff_pairing :
    ContDiff ℝ n (fun m : Mass ι => m.pairing (d := d)) :=
  contDiff_form (innerSL ℝ)

private lemma clmAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : Mass ι → E →L[ℝ] F} (hm : m.total ≠ 0)
    (h : ∀ y a, a.total ≠ 0 → ContDiffAt ℝ n (fun m => f m y) a) :
    ContDiffAt ℝ n f m := by
  have h' : ContDiffOn ℝ n f {a | a.total ≠ 0} :=
    contDiffOn_clm_apply.mpr fun y a ha => (h y a ha).contDiffWithinAt
  exact h'.contDiffAt
    ((isOpen_ne_fun (contDiff_total (n := 0)).continuous continuous_const).mem_nhds hm)

lemma contDiffAt_cm (hm : m.total ≠ 0) :
    ContDiffAt ℝ n (fun m : Mass ι => m.cm (d := d)) m := by
  refine clmAt m hm fun y a ha => ?_
  simp only [cm_apply]
  cd [@contDiff_total]; exact ha

lemma contDiffAt_central (hm : m.total ≠ 0) :
    ContDiffAt ℝ n (fun m : Mass ι => m.central (d := d)) m := by
  refine clmAt m hm fun y a ha => contDiffAt_pi.mpr fun i => ?_
  simp only [central_apply]
  cd [@contDiffAt_cm]; exact ha

lemma contDiffAt_centralPhase (hm : m.total ≠ 0) :
    ContDiffAt ℝ n (fun m : Mass ι => m.centralPhase (d := d)) m := by
  refine clmAt m hm fun y a ha => ?_
  simp only [centralPhase_apply]
  cd [@contDiffAt_central]; exact ha

lemma contDiffAt_com (hm : m.total ≠ 0) :
    ContDiffAt ℝ n (fun m : Mass ι => m.com (d := d)) m := by
  refine clmAt m hm fun y a ha => ?_
  simp only [com_apply]
  cd [@contDiff_total, @contDiffAt_cm]; exact ha

lemma contDiff_inertia_joint :
    ContDiff ℝ n (fun p : Mass ι × Config ι d => p.1.inertia p.2) := by
  unfold inertia; cd [@contDiff_pairing]

lemma contDiff_K_joint : ContDiff ℝ n (fun p : Mass ι × Config ι d => p.1.K p.2) :=
  contDiff_inertia_joint.div_const 2

lemma contDiff_J_joint : ContDiff ℝ n (fun p : Mass ι × Phase ι d => p.1.J p.2) := by
  unfold J; cd [@contDiff_form]

lemma contDiffAt_U_joint (hq : q ∈ regularConfig) :
    ContDiffAt ℝ n (fun p : Mass ι × Config ι d => p.1.U p.2) (m, q) := by
  unfold U
  refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_).div_const _
  by_cases hij : i = j
  · simp only [hij, sub_self, norm_zero, div_zero]
    exact contDiffAt_const
  have hn := sub_ne_zero.mpr (mem_regularConfig.mp hq hij)
  cd; exacts [hn, norm_ne_zero_iff.mpr hn]

lemma contDiffAt_H_joint (hz : z ∈ ordinary) :
    ContDiffAt ℝ n (fun p : Mass ι × Phase ι d => p.1.H p.2) (m, z) := by
  unfold H; cd [@contDiff_K_joint, @contDiffAt_U_joint]; exact hz

lemma contDiffAt_accel_joint (hq : q ∈ regularConfig) :
    ContDiffAt ℝ n (fun p : Mass ι × Config ι d => p.1.accel p.2) (m, q) := by
  unfold accel
  refine contDiffAt_pi.mpr fun i => ContDiffAt.sum fun j _ => ?_
  by_cases h : j = i
  · simp only [h, sub_self]; cd
  cd [@contDiffAt_grav]
  exact sub_ne_zero.mpr (mem_regularConfig.mp hq h)

lemma contDiffAt_vec_joint (hz : z ∈ ordinary) :
    ContDiffAt ℝ n (fun p : Mass ι × Phase ι d => (p.1.vf d).vec p.2) (m, z) := by
  simp only [vf]; cd [@contDiffAt_accel_joint]; exact hz

lemma contDiffAt_radius_joint (hq : m.inertia q ≠ 0) :
    ContDiffAt ℝ n (fun p : Mass ι × Config ι d => p.1.radius p.2) (m, q) :=
  contDiff_inertia_joint.contDiffAt.sqrt hq

private lemma div_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hx : g x ≠ 0) :
    ContDiffAt ℝ n (fun y => f y / Real.sqrt (g y)) x := by
  rcases hx.lt_or_gt with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp only [Real.sqrt_eq_zero_of_nonpos (show g y ≤ 0 from le_of_lt hy), div_zero]
  exact hf.div (hg.sqrt hx) (Real.sqrt_pos_of_pos h).ne'

lemma contDiffAt_radSpeed_joint (hz : m.inertia z.1 ≠ 0) :
    ContDiffAt ℝ n (fun p : Mass ι × Phase ι d => p.1.radSpeed p.2) (m, z) := by
  unfold radSpeed radius
  refine div_sqrt ?_ ?_ hz
  · cd [@contDiff_pairing]
  · cd [@contDiff_inertia_joint]

/-! ## Smoothness at fixed masses -/

lemma contDiff_inertia : ContDiff ℝ n (m.inertia (d := d)) :=
  contDiff_inertia_joint.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_K : ContDiff ℝ n (m.K (d := d)) :=
  m.contDiff_inertia.div_const 2

lemma contDiff_J : ContDiff ℝ n (m.J (d := d)) :=
  contDiff_J_joint.comp (contDiff_const.prodMk contDiff_id)

lemma contDiffAt_U (hq : q ∈ regularConfig) : ContDiffAt ℝ n m.U q :=
  (m.contDiffAt_U_joint hq).comp q (contDiff_const.prodMk contDiff_id).contDiffAt

lemma contDiffAt_H (hz : z ∈ ordinary) : ContDiffAt ℝ n m.H z :=
  (m.contDiffAt_H_joint hz).comp z (contDiff_const.prodMk contDiff_id).contDiffAt

lemma contDiffAt_vec (hz : z ∈ ordinary) : ContDiffAt ℝ n (m.vf d).vec z :=
  (m.contDiffAt_vec_joint hz).comp z (contDiff_const.prodMk contDiff_id).contDiffAt

lemma contDiffAt_radius (hq : m.inertia q ≠ 0) : ContDiffAt ℝ n m.radius q :=
  (m.contDiffAt_radius_joint hq).comp q (contDiff_const.prodMk contDiff_id).contDiffAt

lemma contDiffAt_radSpeed (hz : m.inertia z.1 ≠ 0) : ContDiffAt ℝ n m.radSpeed z :=
  (m.contDiffAt_radSpeed_joint hz).comp z (contDiff_const.prodMk contDiff_id).contDiffAt

lemma contDiffOn_vec : ContDiffOn ℝ n (m.vf d).vec (m.vf d).dom :=
  fun _ hz => (m.contDiffAt_vec hz).contDiffWithinAt

lemma continuous_radius : Continuous (m.radius (d := d)) :=
  (m.contDiff_inertia (n := 0)).continuous.sqrt

lemma differentiableAt_H (hz : z ∈ ordinary) : DifferentiableAt ℝ m.H z :=
  (m.contDiffAt_H hz).differentiableAt one_ne_zero

lemma differentiableAt_U (hq : q ∈ regularConfig) : DifferentiableAt ℝ m.U q :=
  (m.contDiffAt_U hq).differentiableAt one_ne_zero

lemma differentiable_J : Differentiable ℝ (m.J (d := d)) :=
  m.contDiff_J.differentiable one_ne_zero

lemma Pos.contDiffAt_radius [Nontrivial ι] {m : Mass ι} (hm : m.Pos)
    (hq : q ∈ regularConfig) : ContDiffAt ℝ n m.radius q :=
  m.contDiffAt_radius (hm.inertia_pos (regularConfig_ne_zero hq)).ne'

lemma Pos.contDiffAt_radSpeed [Nontrivial ι] {m : Mass ι} (hm : m.Pos)
    (hz : z ∈ ordinary) : ContDiffAt ℝ n m.radSpeed z :=
  m.contDiffAt_radSpeed (hm.inertia_pos (regularConfig_ne_zero hz)).ne'

/-! ## Differentials -/

private lemma dx_inertia (q v : Config ι d) :
    Dx q v m.inertia (2 * m.pairing q v) :=
  (Dx.bilinear m.pairing (Dx.id q v) (Dx.id q v)).congr (by rw [two_mul, m.pairing_comm v])

lemma hasDerivAt_inertia_path {f : ℝ → Config ι d} {v : Config ι d} {s : ℝ}
    (hf : HasDerivAt f v s) :
    HasDerivAt (fun t => m.inertia (f t)) (2 * m.pairing (f s) v) s :=
  ((m.dx_inertia _ _).comp ((Dx.of_hasDerivAt hf 1).congr (one_smul ℝ _))).hasDerivAt

lemma fderiv_inertia_apply (q v : Config ι d) :
    fderiv ℝ m.inertia q v = 2 * m.pairing q v :=
  (m.dx_inertia q v).eq

private lemma dx_K (q v : Config ι d) : Dx q v m.K (m.pairing q v) :=
  ((m.dx_inertia q v).div_const 2).congr (mul_div_cancel_left₀ _ two_ne_zero)

lemma fderiv_K_apply (q v : Config ι d) : fderiv ℝ m.K q v = m.pairing q v :=
  (m.dx_K q v).eq

lemma fderiv_radius_apply (hq : 0 < m.inertia q) (v : Config ι d) :
    fderiv ℝ m.radius q v = m.pairing q v / m.radius q :=
  (((m.dx_inertia q v).sqrt hq.ne').congr (mul_div_mul_left _ _ two_ne_zero)).eq

private lemma dx_U (hq : q ∈ regularConfig) (v : Config ι d) :
    Dx q v m.U (m.pairing (m.accel q) v) := by
  rw [pairing_comm, pairing, form_accel, smul_eq_mul, ← div_eq_inv_mul]
  unfold U
  apply Dx.div_const
  refine Dx.sum fun i _ => Dx.sum fun j _ => ?_
  simp only [div_eq_mul_inv, smul_eq_mul]
  rw [innerSL_apply_apply]
  apply Dx.const_mul
  by_cases hij : i = j
  · subst j
    simp only [sub_self, inner_zero_left]
    exact Dx.const _ _ _
  rw [← neg_sub (q i), grav_neg, inner_neg_right, real_inner_comm]
  exact (dx_inv_norm (sub_ne_zero.mpr (mem_regularConfig.mp hq hij)) _).comp
    (f := fun q : Config ι d => q i - q j) (((Dx.id q v).apply i).sub ((Dx.id q v).apply j))

lemma fderiv_U_apply (hq : q ∈ regularConfig) (v : Config ι d) :
    fderiv ℝ m.U q v = m.pairing (m.accel q) v :=
  (m.dx_U hq v).eq

lemma fderiv_accel_apply (hq : q ∈ regularConfig) (v : Config ι d) (i : ι) :
    fderiv ℝ m.accel q v i =
      ∑ j, m j • fderiv ℝ grav (q j - q i) (v j - v i) := by
  refine congrFun (Dx.eq (df := fun k =>
    ∑ j, m j • fderiv ℝ grav (q j - q k) (v j - v k)) ?_) i
  refine Dx.pi fun k => Dx.sum fun j _ => Dx.const_smul ?_ _
  by_cases hjk : j = k
  · subst k; simp only [sub_self, map_zero]
    exact Dx.const _ _ _
  have hn := sub_ne_zero.mpr (mem_regularConfig.mp hq hjk)
  exact (Dx.mk ((contDiffAt_grav hn).differentiableAt one_ne_zero) rfl).comp
    (f := fun q : Config ι d => q j - q k) (((Dx.id q v).apply j).sub ((Dx.id q v).apply k))

lemma fderiv_H_apply (hz : z ∈ ordinary) (w : Phase ι d) :
    fderiv ℝ m.H z w = m.pairing z.2 w.2 - m.pairing (m.accel z.1) w.1 :=
  (((m.dx_K _ _).comp (Dx.id z w).snd).sub ((m.dx_U hz _).comp (Dx.id z w).fst)).eq

lemma fderiv_J_apply (z w : Phase ι d) :
    fderiv ℝ m.J z w = m.form wedge w.1 z.2 + m.form wedge z.1 w.2 :=
  (Dx.bilinear (m.form wedge) (Dx.id z w).fst (Dx.id z w).snd).eq

lemma fderiv_H_radial (hz : z ∈ ordinary) :
    fderiv ℝ m.H z (z.1, 0) = m.U z.1 := by
  rw [m.fderiv_H_apply hz]
  change m.pairing z.2 0 - m.pairing (m.accel z.1) z.1 = _
  rw [map_zero, m.pairing_comm, m.pairing_accel, zero_sub, neg_neg]

lemma fderiv_H_vec (hz : z ∈ ordinary) :
    fderiv ℝ m.H z ((m.vf d).vec z) = 0 := by
  rw [m.fderiv_H_apply hz, m.pairing_comm, sub_eq_zero]
  rfl

lemma fderiv_J_vec (z : Phase ι d) : fderiv ℝ m.J z ((m.vf d).vec z) = 0 := by
  rw [m.fderiv_J_apply]
  change m.form wedge z.2 z.2 + m.form wedge z.1 (m.accel z.1) = _
  rw [form_wedge_self, form_wedge_accel, add_zero]

lemma com_vec (z : Phase ι d) :
    m.com ((m.vf d).vec z) = ((m.com z).2, 0) := by
  rw [com_apply]
  exact Prod.ext rfl (show Real.sqrt m.total • m.cm (m.accel z.1) = 0 by
    rw [cm_accel, smul_zero])

lemma Pos.surjective_fderiv_H [Nontrivial ι] {m : Mass ι} (hm : m.Pos)
    (hz : z ∈ ordinary) : Function.Surjective (fderiv ℝ m.H z) := by
  intro y
  refine ⟨(y / m.U z.1) • (z.1, 0), ?_⟩
  rw [map_smul, m.fderiv_H_radial hz, smul_eq_mul,
    div_mul_cancel₀ _ (hm.U_pos hz).ne']

lemma Pos.vec_ne_zero [Nontrivial ι] {m : Mass ι} (hm : m.Pos)
    (hz : z ∈ ordinary) : (m.vf d).vec z ≠ 0 := by
  intro h
  have ha : m.accel z.1 = 0 := congrArg Prod.snd h
  have heq := m.pairing_accel z.1
  rw [ha, map_zero] at heq
  exact (hm.U_pos hz).ne' (neg_eq_zero.mp heq.symm)

end Mass
end OAI.MathematicalPhysics.NewtonianGravity
