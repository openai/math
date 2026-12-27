module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation.Counts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Computable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin

/-!
# Exact conductor from an explicit ceiling

Evaluate the form at one point computed from that ceiling. By Fricke,
the absolute value lands in an explicit narrow interval, and intervals
for distinct candidate levels below the ceiling are disjoint. Thus
detect the level recursively by strict inequalities.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation

open BSD FP Common
open scoped Real Classical
open Finset

private def rad (w : Coefficients) := (model w).Δ.natAbs
private def roof (w : Coefficients) : ℕ := 2^8 * 3^5 * rad w ^ 2 + 1
private def height (w : Coefficients) : ℕ := roof w ^ 2

variable (w : Coefficients)

private lemma high : 0 < height w := by unfold height roof; positivity

private lemma ceil (h : Valid w) : h.ec.conductor ≤ roof w := by
  let := h.1
  have dn := (curve w).isUnit_Δ.ne_zero
  rw [delta, Ne, Int.cast_eq_zero] at dn
  refine Nat.le_succ_of_le (h.ec.conductor_bounds (rad w) (Int.natAbs_pos.mpr dn) ?_)
  intro p hp
  rw [support, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact hp

@[local fun_prop]
private lemma roof_R : R roof := by
  let d w := (model w).Δ
  have : R d := delta_R
  change R (fun w => 2^8 * 3^5 * (d w).natAbs ^ 2 + 1)
  fun_prop

@[local fun_prop]
private lemma height_R : R height := by unfold height; fun_prop

private def q (y : ℝ) := Real.exp (-(2 * π * y))
private def term (w : Coefficients) (y : ℝ) (n : ℕ) := (an w n : ℝ) * q y ^ n
private def song (w : Coefficients) (y : ℝ) := ∑' n, term w y n
private def top (y : ℝ) := q y / (1 - q y)^2

private lemma qp (y) : 0 < q y := Real.exp_pos _

variable {y : ℝ}

private lemma ql (hy : 0 < y) : q y < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

private lemma major (n) : ‖term w y n‖ ≤ ↑n * q y ^ n := by
  rw [term, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (qp _)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (qp _).le _)
  unfold an; split
  · rename_i h
    exact_mod_cast h.ec.abs_an_le n
  · simp

private lemma top_hasSum (hy : 0 < y) :
    HasSum (fun n : ℕ => ↑n * q y ^ n) (top y) :=
  hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_of_nonneg (qp y).le]; exact ql hy)

private lemma song_hasSum (hy : 0 < y) :
    HasSum (term w y) (song w y) :=
  ((top_hasSum hy).summable.of_norm_bounded (major w)).hasSum

private lemma tail (hy : 0 < y) (m : ℕ) :
    |song w y - ∑ n ∈ range m, term w y n| ≤
      top y - ∑ n ∈ range m, ↑n * q y ^ n :=
  ((hasSum_nat_add_iff' m).mpr (song_hasSum w hy)).norm_le_of_bounded
    ((hasSum_nat_add_iff' m).mpr (top_hasSum hy)) (fun _ => major w _)

private def z (w : Coefficients) := |song w (height w : ℝ)⁻¹| / (height w : ℝ)^2

attribute [local fun_prop] an_R valid_R

@[local fun_prop]
private lemma z_CR : CR z := by
  unfold z
  apply CR.div _ (by fun_prop)
  apply CR.absR
  let y x := (height x : ℝ)⁻¹
  have yp (x) : 0 < y x := inv_pos.mpr (by exact_mod_cast high x)
  let e x := q (y x)
  let b x := top (y x)
  have : CR e := by unfold e q y; fun_prop
  have : CR b := this.div ((CR.invPow (CR.inv (CR.one.sub this)
    (fun x => (sub_pos.mpr (ql (yp x))).ne')) (by fun_prop)))
  obtain ⟨m,hm,test⟩ := RE.skolemCR (p := fun x : Coefficients × ℕ => fun j : ℕ =>
      b x.1 - ulp x.2 < ∑ n ∈ range j, ↑n * e x.1 ^ n)
    (by fun_prop)
    (fun x => ((top_hasSum (yp x.1)).tendsto_sum_nat.eventually
      (lt_mem_nhds (sub_lt_self _ (ulp_pos x.2)))).exists)
  apply CR.limit (v := fun x => ∑ n ∈ range (m x), (an x.1 n : ℝ) * e x.1 ^ n) (by fun_prop)
  intro x n
  rw [abs_sub_comm]
  exact (tail x (yp x) (m (x,n))).trans (sub_lt_comm.mp (test (x,n))).le

open Modular P6.Three89

private lemma sound (h : Valid w) (hy : 0 < y) :
    plumb h.ec.form y = (song w y : ℂ) := by
  have rp := Split.rp h.ec
  have sq : Split.q h.ec (Split.root h.ec * y) = q y := by
    unfold Split.q Split.A q
    congr 1; field_simp
  have H := Split.series_f h.ec (mul_pos rp hy)
  rw [Split.f, inv_mul_cancel_left₀ rp.ne', sq] at H
  apply H.unique
  exact (Complex.hasSum_ofReal.mpr (song_hasSum w hy)).congr_fun (fun n => by simp [term,an,h])

private lemma reflect (h : Valid w) :
    z w = |song w ((height w : ℝ) / h.ec.conductor)| / h.ec.conductor := by
  have yp : 0 < (height w : ℝ) := by exact_mod_cast high w
  have np : 0 < (h.ec.conductor : ℝ) := by exact_mod_cast h.ec.conductor_pos
  have eq := h.ec.fricke_plumb (inv_pos.mpr yp)
  rw [mul_inv_rev, inv_inv, ← div_eq_mul_inv, sound w h (by positivity),
      sound w h (by positivity)] at eq
  have norm : |(h.ec.rootNumber : ℝ)| = 1 := by rcases h.ec.rootNumber_eq with g|g <;> simp [g]
  have H := congrArg (fun x => ‖x‖) eq
  simp [norm] at H
  rw [H, z]
  field_simp

private lemma tight (h : Valid w) (hy : 1 ≤ y) :
    q y < 2 * |song w y| ∧ |song w y| < 2 * q y := by
  have yp : 0 < y := by linarith
  have qs : q y ≤ 7⁻¹ := by
    rw [q, Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
    exact le_trans (by nlinarith [Real.pi_gt_three]) (Real.add_one_le_exp (2 * π * y))
  have sharp : top y < q y * (3 / 2) := by
    rw [top, div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr (ql yp))), mul_assoc]
    exact lt_mul_of_one_lt_right (qp _) (by nlinarith)
  have t := tail w yp 2
  simp [sum_range_succ,term,an,h] at t
  have b := (abs_abs_sub_abs_le_abs_sub (song w y) (q y)).trans t
  rw [abs_of_pos (qp _), abs_le] at b
  constructor <;> linarith [qp y]

private def rate (w : Coefficients) (n : ℕ) := q ((height w : ℝ) / n) / n

@[local fun_prop]
private lemma rate_CR : CR (fun x : Coefficients × ℕ => rate x.1 x.2) := by
  unfold rate q; fun_prop

private lemma hit (h : Valid w) :
    rate w h.ec.conductor < 2 * z w ∧ z w < 2 * rate w h.ec.conductor := by
  have np : 0 < (h.ec.conductor : ℝ) := by exact_mod_cast h.ec.conductor_pos
  rw [reflect w h, rate, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right np,
    div_lt_div_iff_of_pos_right np]
  apply tight w h
  rw [one_le_div np]
  exact_mod_cast (ceil w h).trans (show roof w ≤ roof w ^ 2 by nlinarith)

private lemma jump {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ roof w) :
    4 * rate w m ≤ rate w n := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have np : 0 < (n : ℝ) := by exact_mod_cast hm.trans hmn
  have sq : (n : ℝ)^2 ≤ (height w : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left hn 2
  rw [rate, rate, ← mul_div_assoc, div_le_div_iff₀ mp np, mul_right_comm, mul_comm _ (m:ℝ),
      ← le_div_iff₀ (qp _), mul_div_assoc, q, q, ← Real.exp_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) mp.le)
  rw [mul_add]
  apply le_add_of_le_of_nonneg _ (by positivity)
  calc
    (4:ℝ) * n = 4 * n^2 * 1 / n := by field_simp
    _ ≤ 2 * π * height w * (n - (m:ℝ)) / n := by
        have : 1 ≤ n - (m:ℝ) := by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast hmn
        gcongr
        linarith [Real.pi_gt_three]
    _ = _ := by field_simp; ring

@[expose] public def level (w : Coefficients) : ℕ :=
  if h : Valid w then h.ec.conductor else 0

public lemma level_R : R level := by
  apply R.of_graph (p := fun w n =>
    (¬Valid w ∧ n = 0) ∨
    ((Valid w ∧ 0 < n ∧ n ≤ roof w) ∧ rate w n < 2 * z w ∧ z w < 2 * rate w n))
  · apply RE.or (R.re (by fun_prop))
    apply RE.and (R.re (by fun_prop))
    fun_prop
  intro w n
  by_cases h : Valid w
  · simp only [h, not_true_eq_false, false_and, false_or, true_and, level, dite_true]
    symm
    have hit := hit w h
    constructor
    · rintro rfl
      exact ⟨⟨h.ec.conductor_pos, ceil _ h⟩,hit⟩
    · rintro ⟨⟨np,nr⟩,a,b⟩
      by_contra ne
      rcases lt_or_gt_of_ne ne with l|r
      · linarith [jump w h.ec.conductor_pos l nr]
      · linarith [jump w np r (ceil w h)]
  · simp [level,h,eq_comm]

public lemma level_valid : 0 < level w ↔ Valid w := by
  by_cases h : Valid w
  · simpa [level,h] using h.ec.conductor_pos
  · simp [level,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Equation
