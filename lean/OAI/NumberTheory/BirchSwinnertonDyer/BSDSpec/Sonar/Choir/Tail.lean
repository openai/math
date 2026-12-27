module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Laplace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Mass
import Mathlib.Analysis.PSeries

/-!
# Localization

Majorant for the absolute tail of the spectral reading,
from kernel decay and disk mass.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

def coat (w : ℝ) (z : ℂ) : ℝ :=
  1 / (1 + ‖z‖/w)^4

section

private def total : ℝ := ∑' n : ℕ, 1 / ((n : ℝ)+1)^2

private theorem cmp (a : ℕ → ℝ) (nn : ∀ n, 0 ≤ a n) {A : ℝ}
    (ha : ∀ n, a n ≤ A / ((n : ℝ)+1)^2) :
    Summable a ∧ ∑' n, a n ≤ A * total := by
  have s : Summable (fun n : ℕ => A / ((n : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left A
  have t := s.of_nonneg_of_le nn ha
  refine ⟨t,(t.tsum_le_tsum ha s).trans ?_⟩
  rw [total, ← tsum_mul_left]
  simp [div_eq_mul_inv]

variable {ρ : ℂ → ℂ} {T H M C w y : ℝ}

private def shell (ρ : ℂ → ℂ) (w : ℝ) (n : ℕ) (S : Finset ℂ) (y : ℝ) :=
  mass ρ ((n+1)*w) S y / ((n : ℝ)+1)^4

private theorem shell_nn (n : ℕ) (S : Finset ℂ) (y : ℝ) : 0 ≤ shell ρ w n S y :=
  div_nonneg (mass_nonneg _) (by positivity)

private theorem shell_cmp (hb : Bounds ρ T H M C) (hw : 0 < w) (hm : w ≤ M) (hc : 0 ≤ C)
    (n : ℕ) (S : Finset ℂ) :
    (∀ y ∈ Icc T (T+H), shell ρ w n S y ≤ (4*C*M^2) / ((n : ℝ)+1)^2) ∧
    (∫ y, shell ρ w n S y ∂ordinates T H) ≤ (4*C*w*M) / ((n : ℝ)+1)^2 := by
  have hM := hw.trans_le hm
  obtain ⟨h,i⟩ := hb (((n : ℝ)+1)*w) (by positivity) S
  have size : M + ((n : ℝ)+1)*w ≤ 2*M*((n : ℝ)+1) := by
    grw [hm]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hM.le]
  constructor
  · intro y hy
    rw [shell]
    grw [h y hy, size]
    apply le_of_eq
    field_simp
    ring
  · unfold shell
    rw [integral_div]
    have size' := size.trans (show _ ≤ 4*M*((n : ℝ)+1) by gcongr; norm_num)
    grw [i, size']
    apply le_of_eq
    field_simp


private theorem sum_shell (S : ℕ → Finset ℂ) (hw : 0 < w)
    (hs : ∀ n : ℕ, ∀ E, mass ρ ((n+1)*w) E y ≤ mass ρ ((n+1)*w) (S n) y)
    (s : Summable (fun n => shell ρ w n (S n) y)) (F : Finset ℂ) :
    ∑ z ∈ F, ‖ρ z‖ * coat w (z - Complex.I*y) ≤ ∑' n, shell ρ w n (S n) y := by
  let g (z : ℂ) := ⌊‖z - Complex.I*y‖ / w⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := F.image g)
    (fun z hz => Finset.mem_image_of_mem _ hz)]
  refine (Finset.sum_le_sum ?_).trans (s.sum_le_tsum _ (fun _ _ => shell_nn ..))
  intro n _
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (hs n (F.filter (fun z => g z = n))) (show 0 ≤ ((n : ℝ)+1)^4 by positivity))
  rw [mass, Finset.sum_div]
  refine Finset.sum_le_sum (fun z hz => ?_)
  rw [← (Finset.mem_filter.mp hz).2]
  have hhit : y ∈ hit (((g z : ℝ)+1)*w) z := by
    rw [hit, _root_.Set.mem_ofPred, dist_eq_norm, ← div_le_iff₀ hw]
    exact (Nat.lt_floor_add_one _).le
  rw [coat, indicator_of_mem hhit, mul_one_div, add_comm 1]
  gcongr
  exact Nat.floor_le (by positivity)


private theorem envelope (hc : Cloud ρ) (hb : Bounds ρ T H M C)
    (hw : 0 < w) (hm : w ≤ M) (hC : 0 ≤ C) :
    ∃ A : ℝ → ℝ, Measurable A ∧ Integrable A (ordinates T H) ∧
      (∫ y, A y ∂ordinates T H) ≤ 4*C*w*M*total ∧
      ∀ y ∈ Icc T (T+H), A y ≤ 4*C*M^2*total ∧
        ∀ F : Finset ℂ, ∑ z ∈ F, ‖ρ z‖ * coat w (z - Complex.I*y) ≤ A y := by
  choose S hS using fun n : ℕ => hc.all_mass (((n : ℝ)+1)*w) T (T+H)
  let a (n : ℕ) := shell ρ w n (S n)
  have u (n) := shell_cmp hb hw hm hC n (S n)
  have p (y) (hy : y ∈ Icc T (T+H)) :=
    cmp (fun n => a n y) (fun n => shell_nn ..) (fun n => (u n).1 y hy)
  have m : Measurable (fun y => ∑' n, a n y) :=
    Measurable.tsum (fun n => mass_meas.div_const _)
  refine ⟨_,m, ?_, ?_, fun y hy => ⟨(p y hy).2, sum_shell S hw (fun n => hS n y hy) (p y hy).1⟩⟩
  · refine .of_bound m.aestronglyMeasurable (4*C*M^2*total) (ae_ord.mono (fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => shell_nn ..)]
    exact (p y hy).2
  · obtain ⟨s,b⟩ := cmp (fun n => ∫ y, a n y ∂ordinates T H)
      (fun _ => integral_nonneg fun _ => shell_nn ..) (fun n => (u n).2)
    rw [← integral_tsum_of_summable_integral_norm]
    · exact b
    · exact fun n => mass_int.div_const _
    · have h (n y) : ‖a n y‖ = a n y :=
        (Real.norm_eq_abs _).trans (abs_of_nonneg (shell_nn ..))
      simp only [h]
      exact s

end

def loss (q : Pitch) (B : ℝ) : ℝ :=
  Real.exp (-rate*q.D) + Real.exp (-rate*B)

theorem rate_pos : 0 < rate := by unfold rate; norm_num

theorem loss_pos (q : Pitch) (B : ℝ) : 0 < loss q B := by unfold loss; positivity

theorem coat_nn (w : ℝ) (z : ℂ) : 0 ≤ coat w z := by
  unfold coat
  exact one_div_nonneg.mpr (by positivity)

section

variable {q : Pitch} {z : ℂ}

private theorem far_four (hq : q.Valid) (hz : q.w/2 ≤ ‖z‖) :
    (q.w/(8*‖z‖))^4 ≤ coat q.w z := by
  have hw := hq.w_pos
  have hn := (half_pos hw).trans_le hz
  rw [coat, one_div, ← inv_pow, ← one_div]
  gcongr ?_ ^ 4
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_div_cancel₀ _ hw.ne']
  linarith

private theorem far_rest (hq : q.Valid) (hz : q.w/2 ≤ ‖z‖) :
    (q.w/(8*‖z‖))^(q.k-4) ≤ Real.exp (-(rate*q.D)) * Real.exp (-rate*q.D) := by
  have hw := hq.w_pos
  have hn := (half_pos hw).trans_le hz
  have : q.w/(8*‖z‖) ≤ Real.exp (-1/2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  grw [this]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub (by have := hq.k_ge; omega)]
  norm_num [rate]
  linarith [hq.large, Pitch.Valid.k_lo (q := q)]


private theorem absorb (hq : q.Valid) :
    Real.sqrt q.D * Real.exp (-(rate*q.D)) ≤ rate⁻¹ / Real.sqrt q.D := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hq.D_pos),
    Real.mul_self_sqrt hq.D_pos.le, ← div_eq_inv_mul, le_div_iff₀' rate_pos]
  linarith [Real.add_one_le_exp (rate*q.D)]

private theorem far (hq : q.Valid) (hz : q.w/2 ≤ ‖z‖) :
    Real.sqrt q.D * (q.w/(8*‖z‖))^q.k ≤
      (rate⁻¹ / Real.sqrt q.D) * Real.exp (-rate*q.D) * coat q.w z := by
  have hw := hq.w_pos
  have hk : 4 ≤ q.k := by have := hq.k_ge; omega
  rw [← Nat.sub_add_cancel hk, pow_add]
  grw [far_rest hq hz, far_four hq hz]
  rw [← mul_assoc, ← mul_assoc]
  have := coat_nn q.w z
  grw [absorb hq]

private theorem near_coat (hq : q.Valid) (hz : ‖z‖ ≤ q.w/2) :
    1 ≤ 16 * coat q.w z := by
  have hw := hq.w_pos
  have hd : ‖z‖/q.w ≤ 1 := (div_le_iff₀ hw).mpr (by linarith)
  rw [coat, mul_one_div, one_le_div (by positivity)]
  grw [hd]
  norm_num


variable {u B : ℝ} {χ : ℂ → ℝ}

private theorem near (hq : q.Valid) (hz : ‖z‖ ≤ q.w/2) (hl : z.re ≤ 0)
    (hu : u ∈ q.range) (hB : 1 ≤ B) (ht : q.Taper B χ) (hc : χ z ≠ 1) :
    Real.exp (z.re*(u-q.h)) ≤ Real.exp (-rate*B) * (16 * coat q.w z) := by
  grw [← near_coat hq hz, mul_one]
  rw [Real.exp_le_exp]
  have hh : z.re < -(B/(2*q.L)) := lt_of_not_ge (fun h =>
    hc ((ht z hl).2.2 h ((Complex.abs_im_le_norm z).trans hz)))
  have := hq.L_pos
  rw [← neg_div, lt_div_iff₀ (by positivity)] at hh
  have el : q.L/2 ≤ u-q.h := by rw [Pitch.h]; linarith [hu.1]
  refine (mul_le_mul_of_nonpos_left el hl).trans ?_
  unfold rate
  linarith only [hh,hB]

end

variable (P : Profile)

/-- Decay envelope outside the plateau. -/
theorem K_coat :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ B : ℝ, 1 ≤ B →
      ∀ χ, q.Taper B χ → ∀ u ∈ q.range, ∀ z : ℂ, z.re ≤ 0 → χ z ≠ 1 →
      ‖K P q u z‖ ≤ (C / Real.sqrt q.D) * loss q B * coat q.w z := by
  obtain ⟨A,hA,a⟩ := K_bound P
  obtain ⟨C,hC,c⟩ := K_tail P
  have := rate_pos
  refine ⟨max (16*A) (C*rate⁻¹), by positivity, fun q hq B hB χ ht u hu z hz hc => ?_⟩
  have := coat_nn q.w z
  have := hq.w_pos
  have := loss_pos q B
  rcases le_total ‖z‖ (q.w/2) with hd|hd
  · have e : Real.exp (-rate*B) ≤ loss q B := le_add_of_nonneg_left (by positivity)
    grw [a hq u hu z hz, near hq hd hz hu hB ht hc, e, ← le_max_left]
    exact le_of_eq (by ring)
  · have e : Real.exp (-rate*q.D) ≤ loss q B := le_add_of_nonneg_right (by positivity)
    grw [c hq u z hz hd, hq.exp_shift hu hz, mul_one]
    rw [mul_assoc]
    grw [far hq hd, e, ← le_max_right]
    exact le_of_eq (by ring)


theorem re_move (z : ℂ) (y : ℝ) : (z - Complex.I*y).re = z.re := by simp

private theorem term_coat {ρ : ℂ → ℂ} (hρ : Cloud ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ B : ℝ, 1 ≤ B →
      ∀ χ, q.Taper B χ → ∀ u ∈ q.range, ∀ y : ℝ, ∀ z : ℂ,
      (1-χ (z - Complex.I*y)) * ‖term P q ρ u y z‖ ≤
        ((C / Real.sqrt q.D) * loss q B) * (‖ρ z‖ * coat q.w (z - Complex.I*y)) := by
  obtain ⟨C,hC,c⟩ := K_coat P
  refine ⟨C,hC,fun q hq B hB χ ht u hu y z => ?_⟩
  rw [term,norm_mul]
  rcases eq_or_ne (ρ z) 0 with he|he
  · simp [he]
  rcases eq_or_ne (χ (z-Complex.I*y)) 1 with hx|hx
  · have := coat_nn q.w (z-Complex.I*y)
    have := loss_pos q B
    rw [hx, sub_self, zero_mul]
    positivity
  · have hl : (z-Complex.I*y).re ≤ 0 := by rw [re_move]; exact hρ.left z he
    grw [sub_le_self 1 (ht _ hl).1.1, one_mul, c hq B hB χ ht u hu _ hl hx]
    rw [mul_left_comm]


private theorem width {q : Pitch} (hq : q.Valid) :
    q.w = (Real.sqrt q.D)^2 / q.L := by
  rw [Real.sq_sqrt hq.D_pos.le, Pitch.D, mul_div_cancel_right₀ _ hq.L_pos.ne']

theorem localizes {ρ : ℂ → ℂ} (hρ : Cloud ρ) : Localizes P ρ := by
  obtain ⟨C,hC,c⟩ := term_coat P hρ
  obtain ⟨D,hD,d⟩ := hρ.bounds
  refine ⟨C*(4*D)*total, ?_⟩
  filter_upwards [d, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T h hM
  intro H hH q hq B hB
  obtain ⟨A,m,i,avg,b⟩ := envelope hρ (h H hH) hq.w_pos (hq.w_le.trans hM) hD
  let E := loss q B
  have he : 0 < E := loss_pos q B
  refine ⟨fun y => (C/Real.sqrt q.D)*E*A y, measurable_const.mul m, i.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    grw [avg]
    change _ ≤ _ * E
    rw [width hq]
    have := hq.D_pos
    have := hq.L_pos
    apply le_of_eq
    field_simp
  · intro y hy
    dsimp only
    constructor
    · grw [(b y hy).1]
      change _ ≤ _ * E
      exact le_of_eq (by ring)
    · intro χ ht S u hu
      grw [← (b y hy).2 S]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun z _ => c hq B hB χ ht _ (hu z) y z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
