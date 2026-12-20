module
public import OAI.NumberTheory.BSD.C02.Base

/-!
# Additive rounding

For the duration shifts and radix widths we need an additive integer
rounding of n times a real number (additivity for any fixed pair,
eventually on the level filter). We will also want to approach strictly
from below, leaving room for endpoint formulas.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter Topology

namespace Rounding
/-! Construction: take a diffusely divisible mesh m→∞ with m³≤n;
round (n-m²)x to multiples of m on a Hamel basis. -/

private def step (n : ℕ+) : ℕ :=
  Nat.findGreatest (fun i => (Nat.factorial i)^3 ≤ n.val) n.val

private def m (n : ℕ+) : ℕ := Nat.factorial (step n)

private lemma m_cube (n : ℕ+) : m n ^ 3 ≤ n.val :=
  Nat.findGreatest_spec (P := fun i => (Nat.factorial i)^3 ≤ n.val)
    (Nat.zero_le _) (by simp; exact n.property)

private lemma grow (i : ℕ) : ∀ᶠ n in divF, i ≤ step n := by
  filter_upwards [tendsto_nat.eventually (eventually_ge_atTop i),
    tendsto_nat.eventually (eventually_ge_atTop (i.factorial ^ 3))]
    with n h g using Nat.le_findGreatest h g

private lemma dvd_m (i : ℕ) (hi : 0 < i) : ∀ᶠ n in divF, i ∣ m n :=
  (grow i).mono fun _ h => Nat.dvd_factorial hi h

private lemma m_pos (n) : 0 < (m n : ℝ) :=
  Nat.cast_pos.mpr (Nat.factorial_pos _)

private lemma tendsto_m : Tendsto (fun n => (m n : ℝ)) divF atTop := by
  rw [tendsto_natCast_atTop_iff, tendsto_atTop]
  exact fun i => (grow i).mono fun _ h => h.trans (Nat.self_le_factorial _)

private lemma little :
    Tendsto (fun n => (m n : ℝ)^2 / n) divF (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) tendsto_m.inv_tendsto_atTop
  have nh : 0 < (n : ℝ) := by positivity
  change _ ≤ (m n : ℝ)⁻¹
  rw [← one_div, div_le_div_iff₀ nh (m_pos _), ← pow_succ, one_mul]
  exact_mod_cast m_cube n

private abbrev b := Module.Free.chooseBasis ℚ ℝ

private def snapped (n : ℕ+) (x : ℝ) : ℤ :=
  ⌊((n : ℝ) - (m n : ℝ)^2) * x / m n⌋

private def lin (n : ℕ+) : ℝ →ₗ[ℚ] ℝ :=
  b.constr ℚ (fun i => (m n : ℝ) * snapped n (b i))

private lemma lin_basis (n i) :
    lin n (b i) = (m n : ℝ) * snapped n (b i) :=
  Module.Basis.constr_basis ..

private lemma induction_b {P : ℝ → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (q : ℚ) i, P (q • b i)) (x : ℝ) : P x := by
  classical
  rw [← b.linearCombination_repr x]
  generalize b.repr x = f
  change P (∑ i ∈ f.support, f i • b i)
  induction f.support using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact add _ _ (single _ _) ih

private lemma integral (x : ℝ) : ∀ᶠ n in divF, ∃ z : ℤ, lin n x = z := by
  revert x
  refine induction_b ?_ ?_ ?_
  · exact .of_forall fun _ => ⟨0, by simp⟩
  · intro x y hx hy
    filter_upwards [hx, hy] with n h k
    obtain ⟨z,h⟩ := h
    obtain ⟨w,k⟩ := k
    exact ⟨z+w, by rw [map_add, h, k, Int.cast_add]⟩
  · intro q i
    filter_upwards [dvd_m q.den q.den_pos] with n hn
    obtain ⟨k,hk⟩ := hn
    refine ⟨q.num * k * snapped n (b i), ?_⟩
    rw [map_smul, lin_basis, Rat.smul_def, hk, Rat.cast_def]
    have qpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    push_cast
    field_simp

private def err (x : ℝ) (n : ℕ+) : ℝ :=
  ((n : ℝ) * x - lin n x) / (m n : ℝ)^2

private lemma tendsto_err_basis (i) : Tendsto (err (b i)) divF (𝓝 (b i)) := by
  let a (n : ℕ+) := ((n : ℝ) - (m n : ℝ)^2) * b i / m n
  have g : Tendsto (fun n => Int.fract (a n) / m n) divF (𝓝 0) := by
    exact squeeze_zero (fun n => div_nonneg (Int.fract_nonneg _) (m_pos n).le)
      (fun n => div_le_div_of_nonneg_right (Int.fract_lt_one _).le (m_pos n).le)
      (tendsto_const_nhds.div_atTop tendsto_m)
  refine (show Tendsto (fun n => b i + Int.fract (a n) / m n) divF (𝓝 (b i)) from
    by simpa using g.const_add (b i)).congr fun n => ?_
  rw [err, lin_basis, ← Int.self_sub_floor]
  unfold snapped a
  have pp := m_pos n
  field_simp
  ring

private lemma tendsto_err (x : ℝ) : Tendsto (err x) divF (𝓝 x) := by
  revert x
  refine induction_b ?_ ?_ ?_
  · exact tendsto_const_nhds.congr fun _ => by simp [err]
  · intro x y a b'
    refine (a.add b').congr fun _ => ?_
    simp only [err, map_add]
    ring
  · intro q i
    rw [Rat.smul_def]
    refine ((tendsto_err_basis i).const_mul (q : ℝ)).congr fun _ => ?_
    simp only [err]
    rw [← Rat.smul_def q (b i), map_smul]
    simp only [Rat.smul_def]
    ring

private lemma tendsto_lin (x : ℝ) : Tendsto (fun n => lin n x / n) divF (𝓝 x) := by
  have h := ((tendsto_err x).mul little).const_sub x
  rw [mul_zero, sub_zero] at h
  refine h.congr fun n => ?_
  simp only [err]
  have pp := m_pos n
  field_simp
  ring

end Rounding
open Rounding
public section

/-- Clip to the positive part, then round. -/
def hrnd (t : ℝ) (n : ℕ+) : ℕ := ⌊lin n (max t 0)⌋₊

lemma hrnd_nonpos {t : ℝ} (ht : t ≤ 0) (n) : hrnd t n = 0 := by
  simp [hrnd, max_eq_right ht]

@[simp] lemma hrnd_zero (n) : hrnd 0 n = 0 := hrnd_nonpos le_rfl n

private lemma hrnd_eq_lin {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n in divF, (hrnd t n : ℝ) = lin n t := by
  rcases ht.eq_or_lt with rfl|h
  · exact .of_forall fun n => by simp
  filter_upwards [integral t, (tendsto_lin t).eventually (lt_mem_nhds h)] with n gn hn
  obtain ⟨z,g⟩ := gn
  have nn : 0 < lin n t := (div_pos_iff_of_pos_right (by positivity : 0 < (n : ℝ))).mp hn
  have zn : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z from g ▸ nn.le)
  have e : lin n t = (z.toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg zn, g]
  rw [hrnd, max_eq_left ht, e, Nat.floor_natCast]

lemma tendsto_hrnd (t : ℝ) :
    Tendsto (fun n => (hrnd t n : ℝ) / n) divF (𝓝 (max t 0)) := by
  rcases le_total 0 t with h|h
  · rw [max_eq_left h]
    exact (tendsto_lin t).congr' ((hrnd_eq_lin h).mono fun _ e => by rw [← e])
  · rw [max_eq_right h]
    simp [hrnd_nonpos h]

lemma hrnd_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᶠ n in divF, hrnd (t+s) n = hrnd t n + hrnd s n := by
  filter_upwards [hrnd_eq_lin ht, hrnd_eq_lin hs, hrnd_eq_lin (add_nonneg ht hs)] with n e f g
  apply_fun (fun i : ℕ => (i : ℝ))
  · beta_reduce; rw [g, map_add, Nat.cast_add, e, f]
  · exact Nat.cast_injective

lemma hrnd_short {t : ℝ} (ht : 0 < t) (C : ℝ) :
    ∀ᶠ n in divF, (hrnd t n : ℝ) + C ≤ n * t := by
  have g : Tendsto (fun n => (m n : ℝ)^2) divF atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_m
  filter_upwards [((tendsto_err t).pos_mul_atTop ht g).eventually (eventually_ge_atTop C),
    hrnd_eq_lin ht.le] with n hn en
  change C ≤ err t n * _ at hn
  rw [err, div_mul_cancel₀ _ (pow_ne_zero _ (m_pos n).ne')] at hn
  rw [en]
  linarith

end
end OAI.NumberTheory.BSD.C02
