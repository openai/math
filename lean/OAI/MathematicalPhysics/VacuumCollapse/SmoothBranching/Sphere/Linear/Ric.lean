module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import Mathlib.Tactic.LinearCombination

/-!
# Linearized Ricci algebra in the product gauge

V.C6.2, SB.Ab1.5. Panel chart at angular frame, shrinking coordinate `s` (slot 0),
ray coordinate `y` (slot 1), angular coordinates (slots 2,3). Physical metric
`Ω² (2 q ds² - 2 ds dy + γ)`, `Ω = exp(-s) / R`.

* Algebraic splitting for radial gauge perturbations.
* Ricci principal symbol at `dy` maps our regular/indicial slots to the selected
  equations with coefficients `1` and `q`, resp.
* At `q = 0`, contribution of a pure angular slope to angular trace-free
  and ray-time Ricci. Used both for the regular-singular ODE and for
  the leading order layer asymptotics.
* Constraint symbol injectivity.
* Lower-order operators for both equations in terms of radial data, when
  perturbation (or constraint) field is linear in finite-dimensional data.

All pointwise identities using physical metric 2-jet Ricci, even in the last
computation (one could also use conformal curvature).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

public section

noncomputable section

open SmoothBranching.Extensions

open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev M := Mat 4 4
abbrev Ix := Fin 4

/-- Angular index. -/
@[expose] def Ang (i : Ix) : Prop := i ≠ 0 ∧ i ≠ 1
instance (i : Ix) : Decidable (Ang i) := inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≠ _))

lemma ang2 : Ang 2 := ⟨by decide, by decide⟩
lemma ang3 : Ang 3 := ⟨by decide, by decide⟩

variable {i j : Ix}

lemma Ang.cases (hi : Ang i) : i = 2 ∨ i = 3 := by
  revert i
  decide

lemma ang_cases (i : Ix) : i = 0 ∨ i = 1 ∨ Ang i := by revert i; decide
lemma not_ang0 : ¬Ang 0 := by decide
lemma not_ang1 : ¬Ang 1 := by decide

/-- Kronecker delta. -/
@[expose] def kd (i j : Ix) : ℝ := if i = j then 1 else 0

lemma kd_self (i : Ix) : kd i i = 1 := ite_eq_left rfl

lemma kd_comm (i j : Ix) : kd i j = kd j i := by simp only [kd, eq_comm]

/-! ### Tensor slots -/

variable {h k : M}

structure Gauge (h : M) : Prop where
  symm : h.IsSymm
  row (i : Ix) : h 1 i = 0

lemma Gauge.col (hh : Gauge h) (i : Ix) : h i 1 = 0 := (hh.symm.apply 1 i).trans (hh.row i)

lemma Gauge.zero : Gauge 0 := ⟨Matrix.isSymm_zero, fun _ => rfl⟩
lemma Gauge.add (hh : Gauge h) (hk : Gauge k) : Gauge (h+k) :=
  ⟨hh.symm.add hk.symm, fun i => by rw [Matrix.add_apply, hk.row, add_zero, hh.row]⟩
lemma Gauge.smul (hh : Gauge h) (c : ℝ) : Gauge (c • h) :=
  ⟨hh.symm.smul c, fun i => by rw [Matrix.smul_apply, hh.row, smul_zero]⟩

structure Orb (h : M) : Prop extends Gauge h where
  row0 (i : Ix) : h 0 i = 0

lemma Orb.col0 (hh : Orb h) (i : Ix) : h i 0 = 0 := (hh.symm.apply 0 i).trans (hh.row0 i)

lemma Orb.zero : Orb 0 := ⟨Gauge.zero, fun _ => rfl⟩
lemma Orb.add (hh : Orb h) (hk : Orb k) : Orb (h+k) :=
  ⟨hh.toGauge.add hk.toGauge, fun i => by rw [Matrix.add_apply, hk.row0, add_zero, hh.row0]⟩
lemma Orb.smul (hh : Orb h) (c : ℝ) : Orb (c • h) :=
  ⟨hh.toGauge.smul c, fun i => by rw [Matrix.smul_apply, hh.row0, smul_zero]⟩

lemma Orb.ext (hh : Orb h) (hk : Orb k)
    (e : ∀ ⦃i j⦄, Ang i → Ang j → h i j = k i j) : h = k := by
  ext i j
  rcases ang_cases i with rfl|rfl|hi
  · rw [hh.row0, hk.row0]
  · rw [hh.row, hk.row]
  rcases ang_cases j with rfl|rfl|hj
  · rw [hh.col0, hk.col0]
  · rw [hh.col, hk.col]
  exact e hi hj

/-- Angular trace. -/
def tr : M →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun h := h 2 2 + h 3 3
    map_add' h k := by simp only [Matrix.add_apply]; abel
    map_smul' c h := (smul_add c (h 2 2) (h 3 3)).symm }

lemma tr_apply (h : M) : tr h = h 2 2 + h 3 3 := by rfl

/-- Angular trace-free part. -/
def tf : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap {
    toFun h := Matrix.of fun i j =>
      if Ang i ∧ Ang j then h i j - tr h / 2 * kd i j else 0
    map_add' h k := by
      ext i j
      simp only [Matrix.add_apply, Matrix.of_apply, map_add]
      split <;> ring
    map_smul' c h := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.of_apply, map_smul, RingHom.id_apply, smul_eq_mul]
      split <;> ring }

lemma tf_apply (h : M) (i j : Ix) :
    tf h i j = if Ang i ∧ Ang j then h i j - tr h / 2 * kd i j else 0 := by rfl

lemma tf_ang (h : M) (hi : Ang i) (hj : Ang j) :
    tf h i j = h i j - tr h / 2 * kd i j := by rw [tf_apply, ite_eq_left ⟨hi,hj⟩]

lemma tf_eq_zero_of_ang {c : ℝ}
    (hh : ∀ ⦃i j⦄, Ang i → Ang j → h i j = c * kd i j) : tf h = 0 := by
  have ht : tr h / 2 = c := by
    rw [tr_apply, hh ang2 ang2, hh ang3 ang3, kd, kd, ite_eq_left rfl, ite_eq_left rfl]; ring
  ext i j
  rw [tf_apply, Matrix.zero_apply]
  split
  · next e => rw [hh e.1 e.2, ht, sub_self]
  · rfl

structure Reg (h : M) : Prop extends Gauge h where
  tf_zero : tf h = 0

lemma Reg.zero : Reg 0 := ⟨Gauge.zero, map_zero _⟩
lemma Reg.add (hh : Reg h) (hk : Reg k) : Reg (h+k) :=
  ⟨hh.toGauge.add hk.toGauge, by rw [map_add, hh.tf_zero, hk.tf_zero, add_zero]⟩
lemma Reg.smul (hh : Reg h) (c : ℝ) : Reg (c • h) :=
  ⟨hh.toGauge.smul c, by rw [map_smul, hh.tf_zero, smul_zero]⟩

lemma Reg.ang (hh : Reg h) (hi : Ang i) (hj : Ang j) : h i j = tr h / 2 * kd i j := by
  have h := tf_ang h hi hj
  rw [hh.tf_zero] at h
  exact sub_eq_zero.mp h.symm

lemma Reg.ext (hh : Reg h) (hk : Reg k)
    (e : ∀ i, i ≠ 1 → h 0 i = k 0 i) (t : tr h = tr k) : h = k := by
  have e' (i) : h 0 i = k 0 i := by
    by_cases hi : i = 1
    · rw [hi, hh.col, hk.col]
    · exact e i hi
  ext i j
  rcases ang_cases i with rfl|rfl|hi
  · exact e' _
  · rw [hh.row, hk.row]
  rcases ang_cases j with rfl|rfl|hj
  · rw [hh.symm.apply, e', hk.symm.apply]
  · rw [hh.col, hk.col]
  rw [hh.ang hi hj, t, hk.ang hi hj]

structure Sing (h : M) : Prop extends Orb h where
  tr_zero : tr h = 0

lemma Sing.zero : Sing 0 := ⟨Orb.zero, map_zero _⟩
lemma Sing.add (hh : Sing h) (hk : Sing k) : Sing (h+k) :=
  ⟨hh.toOrb.add hk.toOrb, by rw [map_add, hh.tr_zero, hk.tr_zero, add_zero]⟩
lemma Sing.smul (hh : Sing h) (c : ℝ) : Sing (c • h) :=
  ⟨hh.toOrb.smul c, by rw [map_smul, hh.tr_zero, smul_zero]⟩

lemma tf_sing (hh : h.IsSymm) : Sing (tf h) := by
  refine ⟨⟨⟨Matrix.IsSymm.ext ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    rw [tf_apply, tf_apply, hh.apply i j, kd_comm j i]
    simp only [and_comm]
  · intro i; rw [tf_apply, ite_eq_right (fun e => not_ang1 e.1)]
  · intro i; rw [tf_apply, ite_eq_right (fun e => not_ang0 e.1)]
  · rw [tr_apply, tf_ang h ang2 ang2, tf_ang h ang3 ang3, tr_apply, kd, kd,
      ite_eq_left rfl, ite_eq_left rfl]; ring

lemma Sing.tf_eq (hh : Sing h) : tf h = h := by
  apply (tf_sing hh.symm).toOrb.ext hh.toOrb
  intro i j hi hj
  rw [tf_ang h hi hj, hh.tr_zero, zero_div, zero_mul, sub_zero]

/-- Encode as regular tensor a column datum: slots (00,trace,02,03). -/
def pack : V 4 →L[ℝ] M :=
  LinearMap.toContinuousLinearMap {
    toFun v := Matrix.of fun i j =>
      if i = 1 ∨ j = 1 then 0
      else if i = 0 then v j else if j = 0 then v i else v 1 / 2 * kd i j
    map_add' v w := by
      ext i j
      simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
      split_ifs <;> ring
    map_smul' c v := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> ring }

lemma pack_apply (v : V 4) (i j : Ix) :
    pack v i j = if i = 1 ∨ j = 1 then 0
      else if i = 0 then v j else if j = 0 then v i else v 1 / 2 * kd i j := by rfl

lemma pack_ang (v : V 4) (hi : Ang i) (hj : Ang j) :
    pack v i j = v 1 / 2 * kd i j := by
  rw [pack_apply, ite_eq_right (not_or.mpr ⟨hi.2,hj.2⟩), ite_eq_right hi.1, ite_eq_right hj.1]

lemma pack_entry (v : V 4) (hi : i ≠ 1) : pack v 0 i = v i := by
  rw [pack_apply, ite_eq_right (not_or.mpr ⟨by decide,hi⟩), ite_eq_left rfl]

lemma pack_tr (v : V 4) : tr (pack v) = v 1 := by
  rw [tr_apply, pack_ang v ang2 ang2, pack_ang v ang3 ang3, kd, kd, ite_eq_left rfl, ite_eq_left rfl]; ring

lemma pack_reg (v : V 4) : Reg (pack v) := by
  refine ⟨⟨Matrix.IsSymm.ext ?_, ?_⟩, tf_eq_zero_of_ang (fun _ _ => pack_ang v)⟩
  · intro i j
    simp only [pack_apply, or_comm]
    split_ifs with _ hj hi
    · rfl
    · rw [hi,hj]
    · rfl
    · rfl
    · rw [kd_comm]
  · intro i; rw [pack_apply, ite_eq_left (.inl rfl)]

/-- Angular pure trace tensor of given angular trace. -/
def circle : ℝ →L[ℝ] M :=
  pack.comp (LinearMap.toContinuousLinearMap {
    toFun c i := if i = 1 then c else 0
    map_add' v w := by funext i; rw [Pi.add_apply]; split; rfl; rw [add_zero]
    map_smul' c v := by funext i; rw [Pi.smul_apply]; split; rfl; rw [smul_zero] })

lemma circle_apply (c : ℝ) : circle c = pack (fun i => if i = 1 then c else 0) := by rfl

lemma circle_reg (c : ℝ) : Reg (circle c) := pack_reg _
lemma circle_tr (c : ℝ) : tr (circle c) = c := by rw [circle_apply, pack_tr, ite_eq_left rfl]
lemma circle_orb (c : ℝ) : Orb (circle c) := by
  refine ⟨(circle_reg c).toGauge, fun i => ?_⟩
  by_cases hi : i = 1
  · rw [hi, (circle_reg c).col]
  rw [circle_apply, pack_entry _ hi, ite_eq_right hi]

/-- Ray row equation, normalized to unit principal coefficient. -/
def regrow : M →L[ℝ] M :=
  pack.comp (LinearMap.toContinuousLinearMap {
    toFun h i := -2 * h 1 i
    map_add' h k := by funext i; rw [Pi.add_apply, Matrix.add_apply, mul_add]
    map_smul' c h := by
      funext i
      simp only [Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
      rw [mul_left_comm] })

lemma regrow_apply (h : M) : regrow h = pack (fun i => -2 * h 1 i) := by rfl

lemma regrow_reg (h : M) : Reg (regrow h) := by rw [regrow_apply]; exact pack_reg _
lemma regrow_entry (h : M) (hi : i ≠ 1) : regrow h 0 i = -2 * h 1 i := by
  rw [regrow_apply, pack_entry _ hi]
lemma regrow_tr (h : M) : tr (regrow h) = -2 * h 1 1 := by rw [regrow_apply, pack_tr]

lemma reg_kernel (hh : h.IsSymm) (hr : regrow h = 0) (ht : tf h = 0) : Reg h := by
  refine ⟨⟨hh, fun i => (mul_eq_zero.mp (show -2 * h 1 i = 0 from ?_)).resolve_left
    (by norm_num)⟩, ht⟩
  by_cases hi : i = 1
  · rw [hi, ← regrow_tr, hr, map_zero]
  · rw [← regrow_entry _ hi, hr, Matrix.zero_apply]

/-! ### Angular frame change -/

lemma symm_pull (hh : h.IsSymm) (r : M) : (pull h r).IsSymm := by
  rw [Matrix.IsSymm, pull, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hh.eq, Matrix.mul_assoc]

structure IsRoll (r : M) : Prop where
  ortho : rᵀ * r = 1
  col {i : Ix} : ¬Ang i → ∀ j, r j i = kd j i
  row {i : Ix} : ¬Ang i → ∀ j, r i j = kd j i

namespace IsRoll

variable {r : M}

lemma pull_row (hr : IsRoll r) (h : M) (hi : ¬Ang i) (j) :
    pull h r i j = ∑ k, h i k * r k j := by
  simp [pull, Matrix.mul_apply, hr.col hi, kd, ite_mul]

lemma pull_block (hr : IsRoll r) (h : M) (hi : ¬Ang i) (hj : ¬Ang j) :
    pull h r i j = h i j := by
  rw [hr.pull_row h hi]
  simp [hr.col hj, kd, mul_ite]

lemma gauge_pull (hr : IsRoll r) (hh : Gauge h) : Gauge (pull h r) :=
  ⟨symm_pull hh.symm r, fun j => by simp [hr.pull_row h not_ang1, hh.row]⟩

lemma orb_pull (hr : IsRoll r) (hh : Orb h) : Orb (pull h r) :=
  ⟨hr.gauge_pull hh.toGauge, fun j => by simp [hr.pull_row h not_ang0, hh.row0]⟩

lemma tr_pull (hr : IsRoll r) (h : M) : tr (pull h r) = tr h := by
  have aux (x : M) : x.trace = x 0 0 + x 1 1 + tr x := by
    rw [Matrix.trace, Fin.sum_univ_four, add_assoc (_ + _), tr_apply]
    rfl
  have e : (pull h r).trace = h.trace := by
    rw [pull, Matrix.trace_mul_cycle, mul_eq_one_comm.mp hr.ortho, one_mul]
  rwa [aux, aux, hr.pull_block h not_ang0 not_ang0, hr.pull_block h not_ang1 not_ang1,
    add_right_inj] at e

lemma tf_pull (hr : IsRoll r) (hh : h.IsSymm) : tf (pull h r) = pull (tf h) r := by
  apply (tf_sing (symm_pull hh r)).toOrb.ext (hr.orb_pull (tf_sing hh).toOrb)
  intro i j hi hj
  let b := h - (tr h / 2) • (1 : M)
  have eb : pull b r = pull h r - (tr h / 2) • (1 : M) := by
    unfold b
    rw [pull, pull, mul_sub, sub_mul, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, hr.ortho]
  rw [tf_ang _ hi hj, hr.tr_pull]
  have lhs : pull h r i j - tr h / 2 * kd i j = pull b r i j := by rw [eb]; rfl
  rw [lhs, pull, pull]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hk : Ang k
  · by_cases hl : Ang l
    · rw [tf_ang _ hl hk]; rfl
    rw [hr.row hl, kd, ite_eq_right (by rintro rfl; exact hl hi)]
    simp only [zero_mul]
  rw [hr.row hk, kd, ite_eq_right (by rintro rfl; exact hk hj), mul_zero, mul_zero]

lemma reg_pull (hr : IsRoll r) (hh : Reg h) : Reg (pull h r) := by
  refine ⟨hr.gauge_pull hh.toGauge, ?_⟩
  rw [hr.tf_pull hh.symm, hh.tf_zero, pull, mul_zero, zero_mul]

lemma circle_pull (hr : IsRoll r) (c : ℝ) : pull (circle c) r = circle c :=
  (hr.reg_pull (circle_reg c)).ext (circle_reg c)
    (fun i _ => by rw [(hr.orb_pull (circle_orb c)).row0, (circle_orb c).row0])
    (hr.tr_pull _)

lemma regrow_pull (hr : IsRoll r) (h : M) : regrow (pull h r) = pull (regrow h) r := by
  apply (regrow_reg _).ext (hr.reg_pull (regrow_reg h))
  · intro i hi
    rw [regrow_entry _ hi, hr.pull_row _ not_ang1, hr.pull_row _ not_ang0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 1
    · rw [hk, hr.row not_ang1, kd, ite_eq_right hi, mul_zero, mul_zero, mul_zero]
    rw [regrow_entry _ hk, mul_assoc]
  · rw [hr.tr_pull, regrow_tr, regrow_tr, hr.pull_block h not_ang1 not_ang1]

end IsRoll

/-! ### Point metric -/

@[expose] def base (q : ℝ) : M := !![2*q,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1]
@[expose] def dual (q : ℝ) : M := !![0,-1,0,0; -1,-2*q,0,0; 0,0,1,0; 0,0,0,1]

lemma dual_mul_base (q : ℝ) : dual q * base q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [base, dual]

lemma smul_base_inv {a : ℝ} (ha : a ≠ 0) (q : ℝ) : (a • base q)⁻¹ = a⁻¹ • dual q := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ ha, dual_mul_base]

lemma contract_dual (q : ℝ) (f : Ix → Ix → ℝ) :
    ∑ i, ∑ j, dual q i j * f i j =
      -f 0 1 + (-f 1 0 + (-2*q) * f 1 1) + f 2 2 + f 3 3 := by
  simp [dual, Fin.sum_univ_four]

/-! ### Constraint symbol

Divergence of trace-reversed residual, symbol at `dy`, is injective on the
kernel of the selected equations (indeed onto, diagonal). Explicit recovery
`recover`, with scale correction needed at physical metric.
-/

def recover : V 4 →L[ℝ] M :=
  pack.comp (LinearMap.toContinuousLinearMap {
    toFun v i := (if i = 1 then -2 else -1) * v i
    map_add' v w := by funext i; rw [Pi.add_apply, Pi.add_apply, mul_add]
    map_smul' c v := by
      funext i
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      rw [mul_left_comm] })

lemma recover_symbol (q : ℝ) (hh : Reg h) :
    recover (fun i => ∑ j, dual q 1 j * (h - (tr h/2) • base q) j i) = h := by
  have e (i : Ix) : ∑ j, dual q 1 j * (h - (tr h/2) • base q) j i =
      -h 0 i - tr h/2 * kd 1 i := by
    have p : ∑ j, dual q 1 j * base q j i = kd 1 i := by
      rw [← Matrix.mul_apply, dual_mul_base]; rfl
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
      mul_left_comm (dual q 1 _) (tr h / 2), Finset.sum_sub_distrib, ← Finset.mul_sum,
      p]
    simp [dual, Fin.sum_univ_four, hh.row]
  simp_rw [e]
  change pack (fun i => (if i = 1 then -2 else -1) * (-h 0 i - tr h/2 * kd 1 i)) = h
  apply (pack_reg _).ext hh
  · intro i hi
    rw [pack_entry _ hi, ite_eq_right hi, kd, ite_eq_right (Ne.symm hi), mul_zero, sub_zero]
    ring
  · rw [pack_tr, hh.col, kd, ite_eq_left rfl, ite_eq_left rfl]; ring

lemma Gauge.contract (q : ℝ) (hh : Gauge h) :
    ∑ i, ∑ j, dual q i j * h i j = tr h := by
  rw [contract_dual q (fun i j => h i j), hh.col, hh.row, hh.row, tr_apply]; ring

/-! ### Reduced formula when perturbation value vanishes -/

open Coord

variable {x y : G2 4}

lemma dric_zero_value (hy : y.1.1 = 0) :
    dRicExpr x y = ricContract x.1.1⁻¹ (riem2 y.2) +
      ricContract x.1.1⁻¹ (riemPair (christL x.1.1⁻¹ y.1.2) x.1.2) +
      ricContract x.1.1⁻¹ (riemPair (christL x.1.1⁻¹ x.1.2) y.1.2) := by
  have hz : dInv x y = 0 := by simp [dInv,hy]
  rw [dRicExpr, dRiemExpr, dChristExpr, christExpr, hz]
  simp [add_assoc]

lemma contract_rows (q : ℝ) (r : T4 4) (i j : Ix) :
    ricContract (dual q) r i j =
      -r 1 i 0 j + (-r 0 i 1 j + (-2*q) * r 1 i 1 j) + r 2 i 2 j + r 3 i 3 j := by
  rw [ricContract_apply]
  exact contract_dual q (fun k l => r l i k j)

/-! ### Principal symbol at dy -/

@[expose] def ray2 (h : M) : DDG 4 := fun i j => if i = 1 ∧ j = 1 then h else 0

/-- Principal contribution row and angular block. -/
lemma ray2_rows (q : ℝ) (hh : Gauge h) :
    let b := ricContract (dual q) (riem2 (ray2 h))
    b 1 1 = -(tr h) / 2 ∧
    (∀ i, i ≠ 1 → b 1 i = -(h 0 i) / 2) ∧
    (∀ i j, Ang i → Ang j → b i j = q * h i j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [contract_rows, riem2_apply, ray2, hh.row, hh.col, tr_apply]
    ring
  · intro i hi
    rw [hh.symm.apply i 0]
    simp [contract_rows, riem2_apply, ray2, hi, hh.col]
    ring
  · intro i j hi hj
    rw [hh.symm.apply j i]
    simp [contract_rows, riem2_apply, ray2, hi.2, hj.2]
    ring

lemma radial_principal {a q : ℝ} (ha : a ≠ 0) (hg : x.1.1 = a • base q)
    (hy : y.1 = 0) (hr : Reg h) (hs : Sing k) (h2 : y.2 = a • ray2 (h+k)) :
    regrow (dRicExpr x y) = h ∧ tf (dRicExpr x y) = q • k := by
  have e : dRicExpr x y = ricContract (dual q) (riem2 (ray2 (h+k))) := by
    rw [dric_zero_value (congrArg Prod.fst hy), (show y.1.2 = 0 from congrArg Prod.snd hy)]
    simp
    rw [hg, smul_base_inv ha, h2, map_smul, map_smul, smul_apply,
      map_smul, inv_smul_smul₀ ha]
  rw [e]
  obtain ⟨t,r,b⟩ := ray2_rows q (hr.toGauge.add hs.toGauge)
  constructor
  · apply (regrow_reg _).ext hr
    · intro i hi
      rw [regrow_entry _ hi, r i hi, Matrix.add_apply, hs.row0]
      ring
    · rw [regrow_tr, t, map_add, hs.tr_zero]
      ring
  · have ez : tf (ricContract (dual q) (riem2 (ray2 (h+k))) - q • (h+k)) = 0 := by
      apply tf_eq_zero_of_ang (c := 0)
      intro i j hi hj
      rw [Matrix.sub_apply, b i j hi hj, Matrix.smul_apply, smul_eq_mul, sub_self, zero_mul]
    rwa [map_sub, map_smul, map_add, hr.tf_zero, zero_add, hs.tf_eq, sub_eq_zero] at ez

/-! ### Indicial term -/

/-- Background first derivative rows we use at horizon, after constant scaling
to unit angular metric. Only a few first-kind Christoffel symbols matter. -/
structure HorizonJet (p : DG 4) (κ : ℝ) : Prop where
  k1 {i j : Ix} : Ang i → Ang j → koszul p 0 i j = kd i j
  k2 {i j : Ix} : Ang i → Ang j → koszul p i 0 j = -kd i j
  k3 {i j : Ix} : Ang i → Ang j → koszul p i j 0 = -kd i j
  k01 : koszul p 0 0 1 = κ
  k10 : koszul p 0 1 0 = κ

/-- Sufficient coordinate data for these rows. -/
lemma HorizonJet.of_coord {p : DG 4} {κ : ℝ}
    (hs : ∀ i, (p i).IsSymm)
    (ht : ∀ ⦃i j⦄, Ang i → Ang j → p 0 i j = -2 * kd i j)
    (ha : ∀ ⦃i j⦄, Ang i → Ang j → p i 0 j = 0)
    (hk : p 1 0 0 = 2 * κ) : HorizonJet p κ := by
  have ha' {i j} (hi : Ang i) (hj : Ang j) : p i j 0 = 0 := by rw [(hs i).apply, ha hi hj]
  constructor
  · intro i j hi hj
    rw [koszul_apply, ha' hi hj, ha' hj hi, ht hi hj]
    ring
  · intro i j hi hj
    rw [koszul_apply, ha hj hi, ha hi hj, ht hj hi, kd_comm]
    ring
  · intro i j hi hj
    rw [koszul_apply, ha hj hi, ha' hi hj, ht hj hi, kd_comm]
    ring
  · rw [koszul_apply, hk, (hs 0).apply]; ring
  · rw [koszul_apply, hk]; ring

@[expose] def ray1 (h : M) : DG 4 := fun i => if i = 1 then h else 0

namespace HorizonJet

private def dot (p q : DG 4) (i j k l : Ix) : ℝ :=
  ∑ a, koszul p a i j * christL (dual 0) q a k l

private lemma dot_apply (p q : DG 4) (i j k l : Ix) :
    dot p q i j k l =
      koszul p 0 i j * -koszul q 1 k l +
      koszul p 1 i j * -koszul q 0 k l +
      koszul p 2 i j * koszul q 2 k l +
      koszul p 3 i j * koszul q 3 k l := by
  simp [dot, christL_apply, Fin.sum_univ_four, dual]

private lemma dot_comm (p q : DG 4) (i j k l : Ix) :
    dot p q i j k l = dot q p k l i j := by
  rw [dot_apply, dot_apply]
  ring

private lemma riem_dot (p q : DG 4) (i j k l : Ix) :
    riemPair (christL (dual 0) q) p i j k l =
      dot p q l i k j - dot p q k i l j := by
  rw [riemPair_apply, Finset.sum_sub_distrib]; rfl

private lemma kos (h : M) (a i j : Ix) :
    koszul (ray1 h) a i j =
      2⁻¹ * (kd i 1 * h j a + kd j 1 * h i a - kd a 1 * h i j) := by
  have e (i j a) : ray1 h i j a = kd i 1 * h j a := by
    rw [ray1, kd]
    split
    · rw [one_mul]
    · rw [Matrix.zero_apply, zero_mul]
  rw [koszul_apply, e, e, e]

variable {p : DG 4}

private lemma d0 (hh : Orb h) (j k l) : dot (ray1 h) p 0 j k l = 0 := by
  simp [dot, kos, kd, hh.row0]

private lemma d0' (hh : Orb h) (i k l) : dot (ray1 h) p i 0 k l = 0 := by
  simp [dot, kos, kd, hh.row0, hh.col0]

private lemma d11 (hh : Orb h) (k l) : dot (ray1 h) p 1 1 k l = 0 := by
  simp [dot, kos, hh.row]

private lemma dang (hi : Ang i) (hj : Ang j) (k l) :
    dot (ray1 h) p i j k l = (h i j / 2) * koszul p 0 k l := by
  simp [dot_apply, kos, kd, hi.2, hj.2]
  left
  ring

private lemma d1 (hh : Orb h) (i k l) :
    dot (ray1 h) p i 1 k l =
      (h i 2 / 2) * koszul p 2 k l + (h i 3 / 2) * koszul p 3 k l := by
  simp [dot_apply, kos, kd, hh.row, hh.col, hh.col0]
  ring

private lemma d1' (hh : Orb h) (i k l) :
    dot (ray1 h) p 1 i k l =
      (h i 2 / 2) * koszul p 2 k l + (h i 3 / 2) * koszul p 3 k l := by
  simp [dot_apply, kos, kd, hh.row, hh.col, hh.col0]
  ring

private def cross (p : DG 4) (h : M) : M :=
  ricContract (dual 0) (riemPair (christL (dual 0) (ray1 h)) p) +
  ricContract (dual 0) (riemPair (christL (dual 0) p) (ray1 h))

variable {κ : ℝ}

private lemma cross10 (hp : HorizonJet p κ) (hh : Orb h) :
    cross p h 1 0 = -(1+κ)/2 * tr h := by
  simp only [cross, Matrix.add_apply, contract_rows, mul_zero, zero_mul, add_zero, riem_dot,
    dot_comm p, d0 hh, d0' hh, d11 hh, dang ang2 ang2, dang ang3 ang3]
  simp [d1 hh, hp.k2 ang2 ang2, hp.k2 ang2 ang3, hp.k2 ang3 ang2, hp.k2 ang3 ang3,
    hp.k01, kd, tr_apply]
  ring

private lemma cross_ang (hp : HorizonJet p κ) (hh : Orb h) (hi : Ang i) (hj : Ang j) :
    cross p h i j = (1+κ)*h i j - tr h / 2 * kd i j := by
  simp only [cross, Matrix.add_apply, contract_rows, mul_zero, zero_mul, add_zero, riem_dot,
    dot_comm p, d0 hh, d0' hh, sub_zero]
  simp (disch := first | assumption | exact ang2 | exact ang3) only
    [dang, d1 hh, d1' hh, hp.k1, hp.k2, hp.k3, hp.k01, hp.k10]
  rw [kd_self, kd_self, kd_comm j i, kd_comm j 2, kd_comm j 3, hh.symm.apply i 2,
    hh.symm.apply i 3, tr_apply]
  have aux (i j) (hj : Ang j) : h i 2 * kd 2 j + h i 3 * kd 3 j = h i j := by
    rcases hj.cases with rfl|rfl <;> simp [kd]
  linear_combination aux i j hj + aux j i hi + κ * hh.symm.apply i j

end HorizonJet

@[expose] def rayMix (b : DG 4) : DDG 4 :=
  fun i j => kd i 1 • b j + kd j 1 • b i

namespace HorizonJet

variable {b : DG 4}

private def curvature2 (b : DG 4) : M := ricContract (dual 0) (riem2 (rayMix b))

private lemma curvature2_10 (hb : ∀ i, Orb (b i)) : curvature2 b 1 0 = -tr (b 0)/2 := by
  simp [curvature2, contract_rows, riem2_apply, rayMix, kd,
    (hb _).row0, (hb _).col, (hb _).row, tr_apply]
  ring

private lemma curvature2_ang (hb : ∀ i, Orb (b i)) (hi : Ang i) (hj : Ang j) :
    curvature2 b i j = b 0 i j := by
  simp [curvature2, contract_rows, riem2_apply, rayMix, kd,
    hi.2, hj.2, (hb _).row0, (hb _).col0]
  rw [(hb 0).symm.apply i j]
  ring

private lemma expand {a : ℝ} (ha : a ≠ 0) (hg : x.1.1 = a • base 0)
    {p : DG 4} (hgp : x.1.2 = a • p)
    (hy : y.1.1 = 0) (hr : y.1.2 = a • ray1 h) (hm : y.2 = a • rayMix b) :
    dRicExpr x y = curvature2 b + cross p h := by
  rw [dric_zero_value hy, hg, smul_base_inv ha, hgp, hr, hm, add_assoc]
  simp only [map_smul, smul_apply, smul_inv_smul₀ ha]
  rfl

/-- Indicial identity at a horizon of the ray chart. `h` is angular slope
of normalized variation, `k` its time derivative (so 0 for stationary,
or skew coupling for a pure frequency). `a` is physical conformal factor
squared. `b` accounts for mixed Hessian entries. -/
lemma indicial {a κ : ℝ} (ha : a ≠ 0) (hg : x.1.1 = a • base 0)
    (hp : HorizonJet (a⁻¹ • x.1.2) κ)
    (hy : y.1.1 = 0) (hr : y.1.2 = a • ray1 h) (hm : y.2 = a • rayMix b)
    (hh : Orb h) (hb : ∀ i, Orb (b i)) (ht : b 0 = (-2 : ℝ) • h + k) :
    tf (dRicExpr x y) = (κ-1) • tf h + tf k ∧
    dRicExpr x y 1 0 = (1-κ)/2 * tr h - tr k/2 := by
  rw [expand ha hg (smul_inv_smul₀ ha x.1.2).symm hy hr hm]
  constructor
  · rw [← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
    apply tf_eq_zero_of_ang (c := -(tr h / 2))
    intro i j hi hj
    rw [Matrix.sub_apply, Matrix.add_apply, curvature2_ang hb hi hj, hp.cross_ang hh hi hj, ht]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [Matrix.add_apply, curvature2_10 hb, hp.cross10 hh, ht, map_add, map_smul, smul_eq_mul]
    ring

end HorizonJet

/-! ### Applying to a field linear in radial data -/

open Topology _root_.Filter
open scoped _root_.ContDiff

variable {m : ℕ∞ω} {E P F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma cd_clm [FiniteDimensional ℝ E] {f : P → E →L[ℝ] F} {p : P}
    (hf : ∀ v, ContDiffAt ℝ m (fun x => f x v) p) : ContDiffAt ℝ m f p := by
  -- as in mathlib's contDiffOn_clm_apply, identify CLMs with tuples
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] V d := .ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let r : (E →L[ℝ] F) ≃L[ℝ] (Fin d → F) := (e.arrowCongr 1).trans (.piRing _)
  have h : ContDiffAt ℝ m (fun x => r (f x)) p := contDiffAt_pi.mpr fun i => hf _
  exact (r.symm.contDiff.contDiffAt.comp p h).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (r.symm_apply_apply _).symm)

@[expose] def clm [FiniteDimensional ℝ E] (f : E → F) (hf : IsLinearMap ℝ f) : E →L[ℝ] F :=
  (IsLinearMap.mk' f hf).toContinuousLinearMap

lemma cd_pd {f : P → V 4 → F} {v : P → V 4} {p : P} (i : Ix)
    (hf : ContDiffAt ℝ (m+1) (Function.uncurry f) (p,v p))
    (hv : ContDiffAt ℝ m v p) :
    ContDiffAt ℝ m (fun x => pd i (f x) (v x)) p :=
  (hf.fderiv hv le_rfl).clm_apply contDiffAt_const

lemma cd_pd_uncurry {f : P → V 4 → F} {p : P} {z : V 4} (i : Ix)
    (hf : ContDiffAt ℝ (m+1) (Function.uncurry f) (p,z)) :
    ContDiffAt ℝ m (Function.uncurry fun x => pd i (f x)) (p,z) :=
  cd_pd (f := fun x => f x.1) (v := Prod.snd) i
    (hf.comp (f := fun x => (x.1.1,x.2)) ((p,z),z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd

lemma cd_jet2 {f : P → V 4 → M} {v : P → V 4} {p : P}
    (hf : ContDiffAt ℝ (m+1+1) (Function.uncurry f) (p,v p))
    (hv : ContDiffAt ℝ m v p) : ContDiffAt ℝ m (fun x => jet2 (f x) (v x)) p := by
  have h₁ : ContDiffAt ℝ (m+1) _ _ := hf.of_le le_self_add
  exact ((h₁.of_le le_self_add |>.comp (f := fun x => (x,v x)) p (contDiffAt_id.prodMk hv)).prodMk
    (contDiffAt_pi.mpr fun i => cd_pd i h₁ hv)).prodMk (contDiffAt_pi.mpr fun i =>
      contDiffAt_pi.mpr fun j => cd_pd i (cd_pd_uncurry j hf) hv)

variable {z : V 4} {d : V 4 → E →L[ℝ] F} {u : ℝ → E}

/-- A typical panel field has the form `d(x) u(x₁)` where d is a decoder CLM field
and u is a finite-dimensional radial grid curve. -/
@[expose] def dress (d : V 4 → E →L[ℝ] F) (u : ℝ → E) (z : V 4) := d z (u (z 1))

lemma cd_dress (hd : ContDiffAt ℝ m d z) (hu : ContDiffAt ℝ m u (z 1)) :
    ContDiffAt ℝ m (dress d u) z :=
  hd.clm_apply (hu.comp z (contDiffAt_apply ..))

lemma diff_dress (hd : DifferentiableAt ℝ d z) (hu : DifferentiableAt ℝ u (z 1)) :
    DifferentiableAt ℝ (dress d u) z :=
  hd.clm_apply (hu.comp z (differentiableAt_apply ..))

lemma pd_dress {b : E} (hd : DifferentiableAt ℝ d z) (hu : HasDerivAt u b (z 1)) (i) :
    pd i (dress d u) z = pd i d z (u (z 1)) + kd i 1 • d z b := by
  have dv : DifferentiableAt ℝ (fun x => x 1) z := differentiableAt_apply ..
  have dc : DifferentiableAt ℝ (fun x => u (x 1)) z := hu.differentiableAt.comp z dv
  have e : pd i (fun x => u (x 1)) z = kd i 1 • b := by
    rw [pd_fun_comp hu.differentiableAt dv, pd_proj,
      hu.hasFDerivAt.fderiv, kd_comm]; rfl
  unfold dress
  rw [pd_clm_apply hd dc, e, map_smul]

lemma pd_pd_dress {b : ℝ → E} {c : E} (hd : ContDiffAt ℝ 2 d z)
    (hu : ∀ᶠ t in 𝓝 (z 1), HasDerivAt u (b t) t) (hb : HasDerivAt b c (z 1)) (i j) :
    pd i (pd j (dress d u)) z =
      pd i (pd j d) z (u (z 1)) + kd i 1 • pd j d z (b (z 1)) +
        kd j 1 • pd i d z (b (z 1)) + kd j 1 • kd i 1 • d z c := by
  have e : pd j (dress d u) =ᶠ[𝓝 z] dress (pd j d) u + kd j 1 • dress d b := by
    have ht : ContinuousAt (fun x => x 1) z := (continuous_apply 1).continuousAt
    filter_upwards [hd.eventually (by decide), ht.eventually hu] with x hd hu
    exact pd_dress (hd.differentiableAt (by decide)) hu j
  have hj : DifferentiableAt ℝ (pd j d) z :=
    (hd.pd (m := 1) _ le_rfl).differentiableAt (by decide)
  have d₁ := hd.differentiableAt (by decide)
  rw [e.pd_eq,
    pd_add (diff_dress hj hu.self_of_nhds.differentiableAt)
      ((diff_dress d₁ hb.differentiableAt).const_smul _),
    pd_const_smul, pd_dress hj hu.self_of_nhds, pd_dress d₁ hb, smul_add, ← add_assoc]

section Lower

variable [FiniteDimensional ℝ E] {d : V 4 → E →L[ℝ] M}

private def parts (d : V 4 → E →L[ℝ] M) (z : V 4) (w : E × E) : G2 4 :=
  ((d z w.1, fun i => pd i d z w.1 + kd i 1 • d z w.2), fun i j =>
    pd i (pd j d) z w.1 + kd i 1 • pd j d z w.2 + kd j 1 • pd i d z w.2)

/-- Lower part of 2-jet (omitting principal radial second derivative). -/
def lowerJet (d : V 4 → E →L[ℝ] M) (z : V 4) : E × E →L[ℝ] G2 4 :=
  clm (parts d z) (by
    constructor
    · intro x y
      refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
      all_goals simp only [parts, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, smul_add]
      · exact add_add_add_comm _ _ _ _
      · rw [add_add_add_comm (pd i (pd j d) z x.1)]
        exact add_add_add_comm _ _ _ _
    · intro c x
      refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
      all_goals simp only [parts, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply,
        smul_add, smul_comm _ c])

lemma lowerJet_apply (z : V 4) (w : E × E) :
    lowerJet d z w =
      ((d z w.1, fun i => pd i d z w.1 + kd i 1 • d z w.2), fun i j =>
        pd i (pd j d) z w.1 + kd i 1 • pd j d z w.2 + kd j 1 • pd i d z w.2) := by rfl

lemma cd_lowerJet {f : P → V 4 → E →L[ℝ] M} {v : P → V 4} {p : P}
    (hf : ContDiffAt ℝ (m+1+1) (Function.uncurry f) (p,v p))
    (hv : ContDiffAt ℝ m v p) :
    ContDiffAt ℝ m (fun x => lowerJet (f x) (v x)) p := by
  apply cd_clm
  intro w
  simp only [lowerJet_apply]
  have h₁ : ContDiffAt ℝ (m+1) _ _ := hf.of_le le_self_add
  have h : ContDiffAt ℝ m (fun x => f x (v x)) p :=
    (h₁.of_le le_self_add).comp (f := fun x => (x, v x)) p (contDiffAt_id.prodMk hv)
  have g (i) (u : E) : ContDiffAt ℝ m (fun x => pd i (f x) (v x) u) p :=
    (cd_pd i h₁ hv).clm_apply contDiffAt_const
  have K (i) : ContDiffAt ℝ m (fun _ => kd i 1) p := contDiffAt_const
  refine ((h.clm_apply contDiffAt_const).prodMk (contDiffAt_pi.mpr fun i => (g i _).add
    ((K _).smul (h.clm_apply contDiffAt_const)))).prodMk ?_
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact (((cd_pd i (cd_pd_uncurry j hf) hv).clm_apply contDiffAt_const).add
    ((K _).smul (g j _))).add ((K _).smul (g i _))

lemma jet2_dress {b : ℝ → E} {c : E} (hd : ContDiffAt ℝ 2 d z)
    (hu : ∀ᶠ t in 𝓝 (z 1), HasDerivAt u (b t) t) (hb : HasDerivAt b c (z 1)) :
    jet2 (dress d u) z = lowerJet d z (u (z 1), b (z 1)) + (0, ray2 (d z c)) := by
  rw [lowerJet_apply, jet2]
  apply Prod.ext
  · rw [Prod.fst_add, add_zero]
    exact Prod.ext rfl (funext fun i =>
      pd_dress (hd.differentiableAt (by decide)) hu.self_of_nhds i)
  · funext i j
    simp only [pd_pd_dress hd hu hb, Prod.snd_add, Pi.add_apply, add_right_inj, ray2]
    by_cases hi : i = 1
    · by_cases hj : j = 1 <;> simp [kd, hi, hj]
    simp [kd, hi]

/-- Ricci lower-order operator in radial variables. -/
def lowerRic (g : V 4 → M) (d : V 4 → E →L[ℝ] M) (z : V 4) : E × E →L[ℝ] M :=
  (fderiv ℝ ricciExpr (jet2 g z)).comp (lowerJet d z)

lemma cd_lowerRic {g : P → V 4 → M} {f : P → V 4 → E →L[ℝ] M} {v : P → V 4} {p : P}
    (hg : ContDiffAt ℝ (m+1+1) (Function.uncurry g) (p,v p)) (hn : (g p (v p)).det ≠ 0)
    (hf : ContDiffAt ℝ (m+1+1) (Function.uncurry f) (p,v p))
    (hv : ContDiffAt ℝ m v p) :
    ContDiffAt ℝ m (fun x => lowerRic (g x) (f x) (v x)) p := by
  have h : ContDiffAt ℝ m (fderiv ℝ ricciExpr) (jet2 (g p) (v p)) :=
    (analyticAt_ricciExpr hn).fderiv.contDiffAt
  exact (h.comp (f := fun x => jet2 (g x) (v x)) p (cd_jet2 hg hv)).clm_comp
    (cd_lowerJet hf hv)

variable {g : V 4 → M} {a q : ℝ}

lemma linRic_split {b : ℝ → E} {c : E} {f : V 4 → M}
    (hd : ContDiffAt ℝ 2 d z)
    (hu : ∀ᶠ t in 𝓝 (z 1), HasDerivAt u (b t) t) (hb : HasDerivAt b c (z 1))
    (hg : IsMetricAt 2 g z) (ha : a ≠ 0) (hm : g z = a • base q)
    (hf : ContDiffAt ℝ 2 f z) (hs : ∀ᶠ x in 𝓝 z, (f x).IsSymm) (heq : f =ᶠ[𝓝 z] dress d u)
    (hc : d z c = a • (h+k)) (hr : Reg h) (hk : Sing k) :
    let r := lowerRic g d z (u (z 1), b (z 1))
    regrow (linRic g f z) = regrow r + h ∧
    tf (linRic g f z) = tf r + q • k := by
  let pp : G2 4 := (0, ray2 (d z c))
  let L := fderiv ℝ ricciExpr (jet2 g z)
  have hL (w : G2 4) : L w = dRicExpr (jet2 g z) w := fderiv_ricciExpr hg.det_ne w
  have ej : jet2 f z = jet2 (dress d u) z :=
    Prod.ext (Prod.ext heq.eq_of_nhds (funext fun _ => heq.pd_eq))
      (funext fun _ => funext fun _ => (heq.pd _).pd_eq)
  have h2 : pp.2 = a • ray2 (h+k) := by
    change ray2 _ = _
    rw [hc]; funext i j
    rw [Pi.smul_apply, Pi.smul_apply, ray2, ray2]
    split
    · rfl
    · rw [smul_zero]
  intro r
  have e : linRic g f z = r + dRicExpr (jet2 g z) pp := by
    rw [hg.linRic_eq hf hs, ← hL, ej, jet2_dress hd hu hb]
    exact (map_add L _ pp).trans (congrArg (r + ·) (hL pp))
  obtain ⟨er,ek⟩ := radial_principal (x := jet2 g z) ha hm rfl hr hk h2
  rw [e, map_add, map_add, er, ek]; exact ⟨rfl, rfl⟩

lemma fderiv_mem {f : P → E} {p : P} (s : Submodule ℝ E)
    (h : ∀ᶠ x in 𝓝 p, f x ∈ s) (v : P) :
    fderiv ℝ f p v ∈ s := by
  by_cases hd : DifferentiableAt ℝ f p
  · have ht : Tendsto (fun t : ℝ => p + t⁻¹ • v) atTop (𝓝 p) := by
      have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa only [zero_smul, add_zero] using
        (hi.smul_const v).const_add p
    have hk : Tendsto (fun t : ℝ => ‖t‖) atTop atTop :=
      tendsto_atTop_mono (fun x => le_abs_self x) tendsto_id
    apply s.closed_of_finiteDimensional.mem_of_tendsto
      (hd.hasFDerivAt.lim v (c := fun t => t) hk)
    exact (ht.eventually h).mono fun t ht => s.smul_mem t (s.sub_mem ht h.self_of_nhds)
  rw [fderiv_zero_of_not_differentiableAt hd]; exact s.zero_mem

@[expose] def orbSpace : Submodule ℝ M where
  carrier := {x | Orb x}
  zero_mem' := Orb.zero
  add_mem' := Orb.add
  smul_mem' c _ hx := Orb.smul hx c

lemma lowerRic_indicial {κ : ℝ} {b : E}
    (hd : DifferentiableAt ℝ d z)
    (ha : a ≠ 0) (hm : g z = a • base 0) (hn : (g z).det ≠ 0)
    (hp : HorizonJet (a⁻¹ • (fun i => pd i g z)) κ)
    (he : d z b = a • h)
    (hb : ∀ᶠ x in 𝓝 z, Orb (d x b))
    (ht : pd 0 (fun x => d x b) z = a • ((-2 : ℝ) • h + k)) :
    tf (lowerRic g d z (0,b)) = (κ-1) • tf h + tf k ∧
    lowerRic g d z (0,b) 1 0 = (1-κ)/2 * tr h - tr k/2 := by
  have e (i) : pd i (fun x => d x b) z = pd i d z b :=
    pd_clm_comp (ContinuousLinearMap.apply ℝ M b) hd
  let w : DG 4 := fun i => a⁻¹ • pd i d z b
  have ew (i) : a • w i = pd i d z b := smul_inv_smul₀ ha _
  rw [lowerRic, ContinuousLinearMap.comp_apply,
    fderiv_ricciExpr (show (jet2 g z).1.1.det ≠ 0 from hn)]
  apply HorizonJet.indicial (b := w) ha hm hp
  · rw [lowerJet_apply]; exact map_zero _
  · funext i
    simp only [lowerJet_apply, map_zero, zero_add, Pi.smul_apply, ray1, he, kd]
    split
    · rw [one_smul]
    rw [zero_smul, smul_zero]
  · funext i j
    simp only [lowerJet_apply, map_zero, zero_add, Pi.smul_apply, rayMix, smul_add]
    rw [smul_comm a (kd i 1), smul_comm a (kd j 1), ew, ew]
  · rw [← inv_smul_smul₀ ha h, ← he]
    exact hb.self_of_nhds.smul _
  · intro i
    have hor : Orb (pd i (fun x => d x b) z) := fderiv_mem (f := fun x => d x b) orbSpace hb _
    rw [e] at hor
    exact hor.smul _
  · dsimp only [w]
    rw [← e, ht, inv_smul_smul₀ ha]

end Lower

/-! ### Constraint propagation operator -/

section Div

private def nab (g : V 4 → M) (d : V 4 → E →L[ℝ] M) (z : V 4) (v : E)
    (i j k : Ix) : ℝ :=
  pd i d z v j k - ∑ l, (christ g z l i j * d z v l k + christ g z l i k * d z v j l)

variable {g : V 4 → M} {d : V 4 → E →L[ℝ] M}

private lemma nab_add (v w : E) (i j k) :
    nab g d z (v+w) i j k = nab g d z v i j k + nab g d z w i j k := by
  simp only [nab, map_add, Matrix.add_apply, mul_add]
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => add_add_add_comm _ _ _ _

private lemma nab_smul (c : ℝ) (v : E) (i j k) :
    nab g d z (c • v) i j k = c * nab g d z v i j k := by
  simp only [nab, map_smul, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm _ c, ← mul_add, ← Finset.mul_sum, ← mul_sub]

variable [FiniteDimensional ℝ E]

private def divLower (g : V 4 → M) (d : V 4 → E →L[ℝ] M) (z : V 4) :
    E →L[ℝ] V 4 :=
  clm (fun v k => ∑ i, ∑ j, (g z)⁻¹ i j * nab g d z v i j k) (by
    constructor
    · intro v w; funext k
      simp only [nab_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]
    · intro c v; funext k
      simp only [nab_smul, mul_left_comm _ c, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul])

private lemma cd_divLower (hg : IsMetricAt (m+1) g z) (hd : ContDiffAt ℝ (m+1) d z) :
    ContDiffAt ℝ m (divLower g d) z := by
  have hc := hg.christ_contDiffAt le_rfl
  have hi := hg.inv_contDiffAt.of_le (show m ≤ m+1 from le_self_add)
  apply cd_clm
  intro v
  have h : ContDiffAt ℝ m (fun x => d x v) z :=
    (hd.of_le le_self_add).clm_apply contDiffAt_const
  change ContDiffAt ℝ m (fun x k => ∑ i, ∑ j, (g x)⁻¹ i j * nab g d x v i j k) z
  unfold nab
  exact contDiffAt_pi.mpr fun k => ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hi.matrix_elem i j).mul ((((hd.pd i le_rfl).clm_apply contDiffAt_const).matrix_elem j k).sub
      (.sum fun l _ => ((hc.t3 l i j).mul (h.matrix_elem l k)).add
        ((hc.t3 l i k).mul (h.matrix_elem j l))))

private lemma div_split {b : E} {f : V 4 → M} (hd : DifferentiableAt ℝ d z)
    (hu : HasDerivAt u b (z 1)) (heq : f =ᶠ[𝓝 z] dress d u) :
    Coord.div g f z = divLower g d z (u (z 1)) + fun k =>
      ∑ j, (g z)⁻¹ 1 j * d z b j k := by
  have h (i j k) : nabla g f z i j k =
      nab g d z (u (z 1)) i j k + kd i 1 * d z b j k := by
    rw [nabla, heq.pd_eq, heq.eq_of_nhds, pd_dress hd hu, Matrix.add_apply, add_sub_right_comm]
    rfl
  funext k
  simp only [Coord.div, h, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (kd _ _), ← Finset.mul_sum, Pi.add_apply]
  simp [kd, ite_mul]
  rfl

/-- Constraint propagation matrix before radial metric scale correction. -/
def propagation (g : V 4 → M) (d : V 4 → E →L[ℝ] M) (z : V 4) :
    E →L[ℝ] M :=
  recover.comp (-divLower g d z)

lemma cd_propagation (hg : IsMetricAt (m+1) g z) (hd : ContDiffAt ℝ (m+1) d z) :
    ContDiffAt ℝ m (propagation g d) z :=
  contDiffAt_const.clm_comp (cd_divLower hg hd).neg

/-- Recovery of derivative datum from value datum. Here `d` includes trace reversal:
`dress d u` is the actual conserved tensor. -/
lemma propagate {b : E} {f : V 4 → M} (hd : DifferentiableAt ℝ d z)
    (hu : HasDerivAt u b (z 1)) (heq : f =ᶠ[𝓝 z] dress d u) (hc : Coord.div g f z = 0)
    {a q : ℝ} (ha : a ≠ 0) (hg : g z = a • base q)
    (hh : Reg h) (her : d z b = h - (tr h/2) • base q) :
    a • propagation g d z (u (z 1)) = h := by
  rw [div_split hd hu heq, hg, smul_base_inv ha, her] at hc
  change a • recover (-(divLower g d z (u (z 1)))) = h
  rw [← map_smul, neg_eq_of_add_eq_zero_right hc]
  refine Eq.trans ?_ (recover_symbol q hh)
  congr 1
  funext k
  rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel_left₀ ha]

end Div

/-! ### Slot estimates -/

lemma entry_le (h : M) (i j) : |h i j| ≤ ‖h‖ :=
  Matrix.norm_entry_le_entrywise_sup_norm h

lemma tr_le (h : M) : |tr h| ≤ 2 * ‖h‖ := by
  rw [tr_apply, two_mul]
  exact (abs_add_le ..).trans (add_le_add (entry_le ..) (entry_le ..))

lemma Reg.sub (hh : Reg h) (hk : Reg k) : Reg (h-k) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hh.add (hk.smul (-1))

lemma Reg.norm_le (hh : Reg h) {r : ℝ} (h0 : ∀ i, |h 0 i| ≤ r)
    (ht : |tr h| ≤ 2*r) : ‖h‖ ≤ r := by
  have hr := (abs_nonneg _).trans (h0 0)
  rw [Matrix.norm_le_iff hr]
  intro i j
  rw [Real.norm_eq_abs]
  rcases ang_cases i with rfl|rfl|hi
  · exact h0 _
  · rw [hh.row, abs_zero]; exact hr
  rcases ang_cases j with rfl|rfl|hj
  · rw [hh.symm.apply]; exact h0 _
  · rw [hh.col, abs_zero]; exact hr
  rw [hh.ang hi hj, kd]
  split
  · rw [mul_one, abs_div, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
    exact (div_le_iff₀' zero_lt_two).mpr ht
  rw [mul_zero, abs_zero]; exact hr

lemma Reg.norm_sub_circle (hh : Reg h) {r : ℝ} (h0 : ∀ i, |h 0 i| ≤ r) :
    ‖h - circle (tr h)‖ ≤ r := by
  have hr := (abs_nonneg _).trans (h0 0)
  apply (hh.sub (circle_reg _)).norm_le
  · intro i; rw [Matrix.sub_apply, (circle_orb _).row0, sub_zero]; exact h0 i
  rw [map_sub, circle_tr, sub_self, abs_zero]; exact mul_nonneg zero_le_two hr

lemma norm_tf_le {r : ℝ} (ha : ∀ ⦃i j⦄, Ang i → Ang j → |h i j| ≤ r) :
    ‖tf h‖ ≤ r := by
  have h2 := ha ang2 ang2
  have h3 := ha ang3 ang3
  have hr := (abs_nonneg _).trans h2
  rw [Matrix.norm_le_iff hr]
  intro i j
  rw [Real.norm_eq_abs, tf_apply]
  split
  · next e =>
    rw [kd]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl, mul_one, tr_apply]
      rw [abs_le] at h2 h3 ⊢
      rcases e.1.cases with rfl|rfl <;> constructor <;> linarith only [h2,h3]
    rw [ite_eq_right he, mul_zero, sub_zero]; exact ha e.1 e.2
  rw [abs_zero]; exact hr

lemma split_le (hh : Reg h) (hk : Sing k) : ‖h‖ ≤ ‖h+k‖ ∧ ‖k‖ ≤ ‖h+k‖ := by
  constructor
  · apply hh.norm_le
    · intro i
      simpa only [Matrix.add_apply, hk.row0, add_zero] using entry_le (h+k) 0 i
    simpa only [map_add, hk.tr_zero, add_zero] using tr_le (h+k)
  have hz : tf (h+k) = k := by rw [map_add, hh.tf_zero, zero_add, hk.tf_eq]
  exact (congrArg norm hz.symm).trans_le (norm_tf_le fun _ _ _ _ => entry_le ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
