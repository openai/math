module
public import OAI.NumberTheory.BSD.C02.Tape.Integrity

/-!
# Table price algebra
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Real Filter Classical

lemma eventually_const_exp (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ+ in divF, c ≤ exp (ε * n) :=
  (tendsto_exp_atTop.comp (tendsto_real.const_mul_atTop hε)).eventually
    (eventually_ge_atTop c)

variable {s : Scale}

lemma Coord.eventually_card (X : Coord s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in divF, (Fintype.card (X n) : ℝ) ≤ exp (ε * n) := by
  have he := half_pos hε
  filter_upwards [eventually_const_exp (X.mult + 1) he,
    X.tendsto_mult.eventually (ge_mem_nhds (lt_add_one _)),
    s.slow.eventually (ge_mem_nhds he)] with n hc hm hs
  calc
    _ ≤ (X.mult + 1) * (s.M n) := (div_le_iff₀ (by positivity)).mp hm
    _ ≤ exp (ε / 2 * n) * exp (ε / 2 * n) :=
      mul_le_mul hc ((log_le_iff_le_exp (by positivity)).mp
        ((div_le_iff₀ (by positivity)).mp hs)) (by positivity) (by positivity)
    _ = _ := by rw [← exp_add, ← add_mul, add_halves]

namespace Modulus

lemma eventually_upper (N : Modulus) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in divF, (N.val n : ℝ) ≤ exp ((N.w + ε) * n) :=
  (N.tendsto.eventually (ge_mem_nhds ((lt_add_iff_pos_right _).mpr hε))).mono fun _ h =>
    (log_le_iff_le_exp (Nat.cast_pos.mpr (N.pos _))).mp ((div_le_iff₀ (by positivity)).mp h)

lemma eventually_lower (N : Modulus) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ+ in divF, exp ((N.w - ε) * n) ≤ (N.val n : ℝ) :=
  (N.tendsto.eventually (le_mem_nhds (sub_lt_self _ hε))).mono fun _ h =>
    (le_log_iff_exp_le (Nat.cast_pos.mpr (N.pos _))).mp ((le_div_iff₀ (by positivity)).mp h)

end Modulus

namespace Tbl

variable {X Y Z W : Coord s} {K F : NF} {t u : ℝ}

lemma Price.mono {a : Tbl X Y ℂ} (ha : a.Price K t) (h : t ≤ u) : a.Price K u :=
  ⟨ha.intg, ha.nonneg.trans h,
    fun ε hε => (ha.bound ε hε).mono fun _ hh i j σ => (hh i j σ).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)))⟩

lemma Price.extend {a : Tbl X Y ℂ} (ha : a.Price F t) (h : F ≤ K) : a.Price K t :=
  ⟨ha.intg.mono h, ha.nonneg, ha.bound⟩

lemma Price.neg {a : Tbl X Y ℂ} (ha : Price K a t) : Price K (-a) t :=
  ⟨ha.intg.neg, ha.nonneg, fun ε hε => (ha.bound ε hε).mono fun _ h i j σ => by
    simpa using h i j σ⟩

lemma Price.add {a b : Tbl X Y ℂ} (ha : Price K a t) (hb : Price K b t) : Price K (a + b) t := by
  refine ⟨ha.intg.add hb.intg, ha.nonneg, fun ε hε => ?_⟩
  have he := half_pos hε
  filter_upwards [ha.bound _ he, hb.bound _ he, eventually_const_exp 2 he] with n ha hb hc i j σ
  rw [Pi.add_apply, Matrix.add_apply, map_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (ha i j σ) (hb i j σ)).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

lemma Price.sub {a b : Tbl X Y ℂ} (ha : Price K a t) (hb : Price K b t) : Price K (a - b) t := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma Price.mul {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ} (ha : Price K a t) (hb : Price K b u) :
    Price K (a.mul b) (t + u) := by
  refine ⟨ha.intg.mul hb.intg, add_nonneg ha.nonneg hb.nonneg, fun ε hε => ?_⟩
  have he : 0 < ε / 3 := by positivity
  filter_upwards [ha.bound _ he, hb.bound _ he, Y.eventually_card he] with n ha hb hc i j σ
  rw [mul_apply, Matrix.mul_apply, map_sum]
  calc
    _ ≤ ∑ _k : Y n, exp ((t + ε/3) * n) * exp ((u + ε/3) * n) :=
      norm_sum_le_of_le _ fun k _ => by
        rw [map_mul, norm_mul]
        exact mul_le_mul (ha i k σ) (hb k j σ) (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← exp_add]
      apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
      rw [← exp_add]
      apply exp_le_exp.mpr
      exact le_of_eq (by ring)

lemma Price.fromRows {a : Tbl X Z ℂ} {b : Tbl Y Z ℂ} (ha : Price K a t) (hb : Price K b t) :
    Price K (a.fromRows b) t := by
  refine ⟨ha.intg.fromRows hb.intg, ha.nonneg, fun ε hε => ?_⟩
  filter_upwards [ha.bound ε hε, hb.bound ε hε] with n ha hb i j σ
  cases i
  · exact ha _ _ σ
  · exact hb _ _ σ

lemma Price.fromCols {a : Tbl X Y ℂ} {b : Tbl X Z ℂ} (ha : Price K a t) (hb : Price K b t) :
    Price K (a.fromCols b) t := by
  refine ⟨ha.intg.fromCols hb.intg, ha.nonneg, fun ε hε => ?_⟩
  filter_upwards [ha.bound ε hε, hb.bound ε hε] with n ha hb i j σ
  cases j
  · exact ha _ _ σ
  · exact hb _ _ σ

lemma Price.transp {a : Tbl X Y ℂ} (ha : Price K a t) : Price K a.transp t :=
  ⟨ha.intg.transp, ha.nonneg, fun ε hε => (ha.bound ε hε).mono fun _ h i j => h j i⟩

lemma Price.submatrix {a : Tbl X Y ℂ} (ha : Price K a t)
    (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) : Price K (a.submatrix r c) t :=
  ⟨ha.intg.submatrix _ _, ha.nonneg,
    fun ε hε => (ha.bound ε hε).mono fun _ h i j => h (r _ i) (c _ j)⟩

lemma Price.congr {a : Tbl X Y ℂ} (ha : Price K a t)
    {b : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = b n) : Price K b t :=
  ⟨ha.intg.congr h, ha.nonneg,
    fun ε hε => ((ha.bound ε hε).and h).mono fun _ hh => hh.2 ▸ hh.1⟩

lemma price_zero (K : NF) (X Y : Coord s) : Price K (0 : Tbl X Y ℂ) 0 :=
  ⟨intg_zero _ _ _, le_rfl, fun _ _ =>
    Eventually.of_forall fun _ _ _ _ => by simp [(exp_pos _).le]⟩

lemma price_ident (K : NF) (X : Coord s) : Price K (ident X ℂ) 0 :=
  ⟨intg_ident _ _, le_rfl, fun ε hε =>
    Eventually.of_forall fun n i j σ => by
      rw [ident_apply, Matrix.one_apply]
      split
      · rw [map_one, norm_one, one_le_exp_iff]
        positivity
      · rw [map_zero, norm_zero]
        positivity⟩

lemma price_radix (K : NF) (X : Coord s) (p : Nat.Primes) (ht : 0 ≤ t) :
    Price K (radix X ℂ p t) t := by
  refine ⟨intg_radix _ _ _ _, ht, fun ε hε => ?_⟩
  filter_upwards [(Modulus.radix p t).eventually_upper hε] with n hn i j σ
  rw [radix_apply, Matrix.diagonal_apply]
  split
  · simpa [max_eq_left ht] using hn
  · rw [map_zero, norm_zero]
    positivity

lemma price_inl (K : NF) (X Y : Coord s) : Price K (inl X Y ℂ) 0 :=
  (price_ident _ _).fromCols (price_zero _ _ _)

lemma price_inr (K : NF) (X Y : Coord s) : Price K (inr X Y ℂ) 0 :=
  (price_zero _ _ _).fromCols (price_ident _ _)

lemma price_fst (K : NF) (X Y : Coord s) : Price K (fst X Y ℂ) 0 :=
  (price_ident _ _).fromRows (price_zero _ _ _)

lemma price_snd (K : NF) (X Y : Coord s) : Price K (snd X Y ℂ) 0 :=
  (price_zero _ _ _).fromRows (price_ident _ _)

lemma price_of_zero_one (K : NF) {a : Tbl X Y ℂ}
    (h : ∀ᶠ n in divF, ∀ i j, a n i j = 0 ∨ a n i j = 1) :
    a.Price K 0 := by
  refine ⟨⟨?_,?_⟩,le_rfl,fun ε hε => ?_⟩
  · filter_upwards [h] with n hn i j
    rcases hn i j with e|e <;> simp [e]
  · filter_upwards [h] with n hn i j
    rcases hn i j with e|e <;> simp [e, isIntegral_zero, isIntegral_one]
  · filter_upwards [h] with n hn i j σ
    rcases hn i j with e|e
    · rw [e,map_zero,norm_zero]
      positivity
    · rw [e,map_one,norm_one,one_le_exp_iff]
      positivity

end Tbl
end OAI.NumberTheory.BSD.C02
