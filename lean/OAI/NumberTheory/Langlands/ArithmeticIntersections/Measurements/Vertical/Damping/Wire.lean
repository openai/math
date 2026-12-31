module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI

/-!
# Exponentially damped wires

Finite-wire geometric progression calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Filter
open Literal Topology

namespace Damping

variable {s : Scale} (f : Frame s) {a : ℝ}

/-- Riemann sum at frame scales. -/
theorem geom (ha : 0 < a) (n : ℕ) :
    Tendsto
      (fun i ↦ (∑ j : Fin (n * f.k i + 1), Real.exp (-a * f.pos i j)) / (s.K i : ℝ))
      s.U (𝓝 ((1 - Real.exp (-a * n)) / (f.m * a))) := by
  have hk (i) : 0 < (f.k i : ℝ) := by exact_mod_cast f.k_pos i
  let d i := -a / (f.k i : ℝ)
  have hd (i) : d i < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ha) (hk i)
  have hd0 : Tendsto d s.U (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp f.k_grows)
  have hs : Tendsto (fun i ↦ slope Real.exp 0 (d i)) s.U (𝓝 1) := by
    rw [← Real.exp_zero]
    apply (Real.hasDerivAt_exp 0).tendsto_slope.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hd0, .of_forall fun i ↦ (hd i).ne⟩
  have hn : Tendsto (fun i ↦ 1 - Real.exp (-a * n + d i)) s.U
      (𝓝 (1 - Real.exp (-a * n))) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      ((tendsto_const_nhds (x := -a * n)).add hd0).rexp
  have hma : 0 < f.m * a := mul_pos (by exact_mod_cast f.m_pos) ha
  have hlim := hn.div (hs.const_mul (f.m * a)) (by simpa using hma.ne')
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [f.mul_k] with i hi
  have he : f.m * a * slope Real.exp 0 (d i) = s.K i * (1 - Real.exp (d i)) := by
    rw [slope_def_field, Real.exp_zero, sub_zero, ← hi, Nat.cast_mul]
    unfold d
    field_simp
    ring
  have hstep (j : ℕ) : Real.exp (-a * f.pos i j) = Real.exp (d i)^j := by
    rw [Frame.pos, ← Real.exp_nat_mul, show -a * _ = (j : ℝ) * d i by unfold d; ring]
  have hend : Real.exp (-a * n + d i) = Real.exp (d i)^(n * f.k i + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_mul]
    unfold d
    have := hk i
    field_simp
  rw [Pi.div_apply, he, hend, mul_comm (s.K i : ℝ), ← div_div]
  congr 1
  rw [div_eq_iff (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (hd i)).ne')]
  simp only [hstep]
  rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ Real.exp (d i)^j),
    ← neg_sub (Real.exp (d i)) 1, mul_neg, geom_sum_mul, neg_sub]

def mass (a : ℝ) (n : ℕ) := (1 - Real.exp (-a * n)) / (f.m * a)

def price (δ a : ℝ) (n : ℕ) : EReal :=
  if mass f a n = 0 then ⊥ else ↑(δ * Real.log (mass f a n))

variable {δ : ℝ}

theorem price_le (hδ : 0 < δ) (ha : 0 < a) (n : ℕ) :
    price f δ a n ≤ (↑(δ * Real.log (1 / (f.m * a))) : EReal) := by
  have hm : 0 < f.m * a := mul_pos (by exact_mod_cast f.m_pos) ha
  have he : 0 ≤ mass f a n := div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))) hm.le
  unfold price
  split
  · exact bot_le
  · rename_i hn
    rw [EReal.coe_le_coe_iff]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact Real.log_le_log (he.lt_of_ne (Ne.symm hn)) (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.exp_pos _).le) hm.le)

theorem price_tendsto (δ : ℝ) (ha : 0 < a) :
    Tendsto (price f δ a) atTop (𝓝 ↑(δ * Real.log (1 / (f.m * a)))) := by
  have he : Tendsto (fun n : ℕ ↦ Real.exp (-a * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  have hm : Tendsto (mass f a) atTop (𝓝 (1 / (f.m * a))) := by
    unfold mass
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div_const (f.m * a)
  have hn : 0 < 1 / (f.m * a) :=
    one_div_pos.mpr (mul_pos (by exact_mod_cast f.m_pos) ha)
  apply (EReal.tendsto_coe.mpr ((hm.log hn.ne').const_mul δ)).congr'
  filter_upwards [hm.eventually (lt_mem_nhds hn)] with n hn'
  exact (ite_eq_right (show 0 < mass f a n from hn').ne').symm

theorem sup_price (hδ : 0 < δ) (ha : 0 < a) :
    (⨆ n, price f δ a n) = (↑(δ * Real.log (1 / (f.m * a))) : EReal) :=
  le_antisymm (iSup_le (price_le f hδ ha))
    (le_of_tendsto' (price_tendsto f δ ha) (le_iSup (price f δ a)))

variable {p : ℕ} [Fact p.Prime] {N : Type}

theorem wire (c : LocalScene p N) {t u : ℝ} (htu : t < u) (ha : 0 < a)
    {n : ℕ} (x y : Scores (c.frame.space n))
    (he : ∀ i (j : Fin (n * c.frame.k i + 1)),
      (x.val i j + y.val i j) / (u - t) = -a * c.frame.pos i j) :
    c.reader.wire (c.frame.space n) t u x y = price c.frame (u - t) a n := by
  have hm : (c.s.lim fun i =>
      (∑ᶠ j, Real.exp ((x.val i j + y.val i j) / (u - t))) /
        (c.s.K i : ℝ) ^ (c.frame.space n).grade) = mass c.frame a n := by
    apply Tendsto.limUnder_eq
    refine (geom c.frame ha n).congr (fun i ↦ ?_)
    change _ = (∑ᶠ j : Fin _, Real.exp ((x.val i j + y.val i j) / _)) / _ ^ 1
    simp only [finsum_eq_sum_of_fintype, he, pow_one]
  rw [c.readerLaw.wire _ t u htu x y]
  dsimp only
  rw [hm]
  rfl

end Damping
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
