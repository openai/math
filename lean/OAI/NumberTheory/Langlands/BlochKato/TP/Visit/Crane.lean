module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Season
import Mathlib.Analysis.PSeries

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## Wind: Numerics for the long flight -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

namespace Wind
open Real

def fee (m : ℝ) (k : ℕ) := m / (k:ℝ)^2
def sum (m : ℝ) := ∑' k, fee m (k+1)

def level (k : ℕ) := 3 * log k
def tax (k : ℕ) := 2 * (k:ℝ)^3

theorem sum_nn {m} (p : 0 ≤ m) : 0 ≤ sum m :=
  tsum_nonneg fun _ => div_nonneg p (sq_nonneg _)

theorem level_nn {k} (p : 0 < k) : 0 ≤ level k :=
  mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast p))

theorem tax_ge {k} (p : 0 < k) : 2 ≤ tax k :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by exact_mod_cast p))

theorem summable (m) : Summable (fun k => fee m (k+1)) := by
  apply (summable_nat_add_iff 1).mpr
  exact ((summable_one_div_nat_pow (p:=2)).mpr (by decide) |>.mul_left m).congr
    (fun _ => by rw [fee, ← mul_div_assoc, mul_one])

theorem level_fee (m : ℝ) {k} (p : 0 < k) :
    m * k * exp (-level k) = fee m k := by
  have hk : 0 < (k:ℝ) := by positivity
  have l : level k = log ((k:ℝ)^3) := by rw [level, log_pow]; norm_num
  rw [l, exp_neg, exp_log (by positivity), fee]
  field_simp

theorem tax_fee {m : ℝ} (q : 0 ≤ m) {k} (p : 0 < k) :
    m * k / tax k ≤ fee m k := by
  unfold tax fee
  field_simp
  linarith

theorem still {C : ℝ} (c : 0 ≤ C) (K : ℕ) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ k, 0 < k → ∀ h, 0 < h → h ≤ 2*k →
      tax k ^ K * exp (C * (1 + level h)^2) ≤ b * gust k := by
  let D : ℝ := K * 13000 + C * 13000^2
  refine ⟨exp (D^2), one_le_exp_iff.mpr (sq_nonneg _), fun k p h q r => ?_⟩
  have t : 0 < tax k := by linarith [tax_ge p]
  rw [← log_le_log_iff (by positivity) (mul_pos (exp_pos _) (gust_pos _)), gust,
    log_mul (by positivity) (by positivity), log_pow, log_exp,
    log_mul (by positivity) (by positivity), log_exp, log_exp]
  let x := (k:ℝ)^((1:ℝ)/4000)
  have px : 1 ≤ x := one_le_rpow (by exact_mod_cast p) (by norm_num)
  have l : log k ≤ x / (1/4000) := log_le_rpow_div (by positivity) (by norm_num)
  have two := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have A : log (tax k) ≤ 13000 * x^2 := by
    rw [tax, log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith only [px, l, two, sq_nonneg (x-1)]
  have B : 1 + level h ≤ 13000 * x := by
    have hl : log h ≤ log (2*(k:ℝ)) :=
      log_le_log (by positivity) (by exact_mod_cast r)
    rw [log_mul (by norm_num) (by positivity)] at hl
    unfold level
    linarith only [px, l, two, hl]
  calc
    _ ≤ K * (13000 * x^2) + C * (13000*x)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left A (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (level_nn q)) B _) c)
    _ = D * x^2 := by unfold D; ring
    _ ≤ D^2 + x^4 := by
      linarith only [sq_nonneg D, sq_nonneg (x^2), sq_nonneg (D-x^2)]
    _ = _ := by unfold x; rw [← rpow_mul_natCast (by positivity)]; norm_num

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Wind

/-! ## Wake: Suffix extraction -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Tower Reel Filter Set

variable {E : Point} {F : Flight E} {W : ℕ}

namespace Exhibit.Season
variable {G : Exhibit F} (a : G.Season)
include a

omit a in
private theorem pin (q : Purse) (j : Fin W) {l h : ℕ} (p : 0 < l) (e : h = l + j.val) :
    Clip (q.pay (wide W) h) (q.pay (rest j) l)
      (span (q.pay (rest j) l) • q.q) := by
  refine q.clip_suffix (by simpa) (Nat.cast_nonneg j.val) ?_
  rw [gap j, e, Nat.cast_add, Purse.suffix_pay]

/-- Large prefix: a paid cut from exactly the desired larger depth. -/
theorem wake (j : Fin W) {k h : ℕ} (p : 0 < k) (e : h = k + j.val)
    {r : ℝ} (l : 0 < r) :
    Fare E (F.S.i (rest j) (wide W) ⁻¹' F.High _ h r)
      (F.High _ k ((Wind.tax k)^G.K * r)) (Wind.fee G.M k) := by
  have c := pin F.q j p e
  have f := (a.xlive.cut a.x_price a.x_mass c l (Wind.tax_ge p)).pull (F.x _ h)
  rw [Purse.span_pay] at f c
  refine (((f.up (Wind.tax_fee a.x_mass p)).pull (F.S.i _ _)).give ?_)
  intro x hx
  simp only [mem_preimage,
    a.flies.suffix _ _ _ _ _ (span_rest_ge j) (gap j) p e, a.x_split.left c] at hx
  exact hx

/-- Small prefixes: all from a single prepared long prefix. -/
theorem wakes (W h : ℕ) (p : 0 < h) {r} (l : 0 < r) :
    ∃ S, Fare E (F.High (wide W) h r) S (G.M * h) ∧
      ∀ (j : Fin W) (k : ℕ), 0 < k → k + j.val ≤ h →
        Fare E (F.S.i (rest j) (wide W) ⁻¹' S)
          (F.High _ k ((Wind.tax k)^G.K * r)) (Wind.fee G.M k) := by
  have q : 0 < span (F.q.pay (wide W) h) := by simpa
  obtain ⟨_, c, b, g⟩ := a.bottle _ q r l
  rw [Purse.span_pay] at b
  refine ⟨_, (Fare.mk (mul_nonneg a.x_mass (Nat.cast_nonneg _))
    ((a.xlive _ q).solid.tight c) b).pull (F.x _ h), fun j k pos le => ?_⟩
  let d := h - j.val
  have kd : k ≤ d := by omega
  have e : h = d + j.val := by omega
  have pd := pos.trans_le kd
  have clip := F.q.clip_prefix (rest j)
    (show 0 < (k:ℝ) by positivity) (show (k:ℝ) ≤ d by exact_mod_cast kd)
  have t := g _ _ _ (pin F.q j pd e).le clip _ (Wind.tax_ge pos)
  have htax : 0 < Wind.tax k := lt_of_lt_of_le (by norm_num) (Wind.tax_ge pos)
  rw [Purse.span_pay] at t
  have f := Fare.mk
    (div_nonneg (mul_nonneg a.x_mass (Nat.cast_nonneg _)) htax.le)
    (((a.xlive _ clip.pos).tight (by positivity)).pre (E.equivar_linearMap _)) t
  have f' := (f.up (Wind.tax_fee a.x_mass pos)).pull (F.x (rest j) d)
  refine (f'.onSet ?_).give ?_
  · intro x hx
    simpa only [mem_preimage,
      a.flies.suffix _ _ _ _ _ (span_rest_ge j) (gap j) pd e] using hx
  · intro x hx
    rw [Flight.High, mem_preimage, a.flies.pref _ _ _ (span_rest_ge j) pos kd]
    exact hx

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit.Season

/-! ## Crane: The long flight -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

namespace Wind
open Real

/-- Compile one long radius into a slot of Xeno. -/
theorem adapt {K : ℕ} {C b : ℝ}
    (still : ∀ k, 0 < k → ∀ h, 0 < h → h ≤ 2*k →
      tax k ^ K * exp (C * (1 + level h)^2) ≤ b * gust k)
    {n k l h} (p : 0 < k) (q : 0 < l) (lk : l ≤ 2*k) (wh : size n ≤ h) :
    tax k ^ K * (exp (C * (1 + level l)^2) / sqrt h)
      ≤ b * slipstream n * gust k := by
  rw [div_eq_mul_inv, ← mul_assoc, mul_right_comm b, slip_eq]
  apply mul_le_mul (still k p l q lk)
  · exact inv_anti₀ (Real.sqrt_pos.mpr
      (zero_lt_one.trans_le (wpos _))) (Real.sqrt_le_sqrt (by exact_mod_cast wh))
  · positivity
  · exact le_trans (mul_nonneg (pow_nonneg
      (le_trans (by norm_num) (tax_ge p)) _) (exp_pos _).le) (still k p l q lk)

end Wind

open Tower Reel Filter Set

variable {E : Point} {F : Flight E} {W : ℕ}

namespace Exhibit.Season
variable {G : Exhibit F} (a : G.Season)
include a

open Wind

/-- An O(width) investment, reusable at O(1) cost on each suffix. -/
theorem crane (r : ℝ) (p : 1 ≤ r) :
    ∃ b C : ℝ, 1 ≤ b ∧ ∀ n, ∃ S,
      Fare E (F.Yoke r 0 (wide (size n))) S (C * size n) ∧
      ∀ j : Fin (size n), Fare E (F.S.i (rest j) (wide (size n)) ⁻¹' S)
        (F.Xeno (b * slipstream n) (rest j)) (Wind.sum G.M) := by
  obtain ⟨C, cp, h⟩ := a.flies.long r p
  have c := zero_le_one.trans cp
  obtain ⟨b, bp, still⟩ := Wind.still c G.K
  refine ⟨b, 2*(C + G.M) + Wind.sum C, bp, fun n => ?_⟩
  let rad (d l : ℕ) := Real.exp (C * (1 + level l)^2) / Real.sqrt d
  have pos (d l : ℕ) (q : 0 < d) : 0 < rad d l := by unfold rad; positivity
  let wave (d l) := F.High (wide (size n)) d (rad d l)
  have f (d l : ℕ) (pd : 0 < d) (pl : 0 < l) :
      Fare E (F.Yoke r 0 (wide (size n))) (wave d l) (C*d*Real.exp (-level l)) :=
    .mk (by positivity)
      (((a.xlive _ (by simpa)).tight (pos d l pd)).pre
        (E.equivar_linearMap (F.x (wide (size n)) d)))
      (h d pd _ (level_nn pl) _ (wide_ge _))
  -- All depths at low cost
  have fa := Fare.count (Wind.summable C) (fun i =>
    (f (i+1) (i+1) (Nat.succ_pos _) (Nat.succ_pos _)).up
      (level_fee C (Nat.succ_pos _)).le)
  -- Plus 2W carefully prepared
  let D := 2 * size n
  have pd : 0 < D := Nat.mul_pos (by decide) (size_pos n)
  have fb := f D 1 pd Nat.one_pos
  rw [show level 1 = 0 by simp [level], neg_zero, Real.exp_zero, mul_one] at fb
  obtain ⟨T, ft, wakes⟩ := a.wakes (size n) D pd (pos D 1 pd)
  refine ⟨_, (((fb.trans ft).both fa).up ?_), fun j => ?_⟩
  · rw [add_mul (2 * _)]
    refine add_le_add ?_ (le_mul_of_one_le_right (Wind.sum_nn c) (wpos _))
    unfold D
    push_cast
    exact le_of_eq (by ring)
  · let src := F.S.i (rest j) (wide (size n)) ⁻¹'
      (T ∩ ⋂ i, wave (i+1) (i+1))
    have slot (k) (pk : 0 < k) :
        Fare E src (F.High (rest j) k (b * slipstream n * gust k)) (fee G.M k) := by
      have up (d l) (q : 0 < l) (lk : l ≤ 2*k) (w : size n ≤ d) :
          F.High (rest j) k (tax k^G.K * rad d l) ⊆
          F.High (rest j) k (b * slipstream n * gust k) :=
        preimage_mono ((a.xlive _ (by simpa)).mono (mul_pos
          (pow_pos (lt_of_lt_of_le (by norm_num) (tax_ge pk)) _)
          (pos d l (lt_of_lt_of_le (size_pos n) w))) (adapt still pk q lk w))
      by_cases sm : k ≤ size n
      · exact ((wakes j k pk (by omega)).give
          (up D 1 Nat.one_pos (by omega) (by omega))).onSet (fun _ x => x.1)
      · let h := k + j.val
        have ph : 0 < h := by omega
        refine ((a.wake j pk rfl (pos h h ph)).give (up h h ph (by omega) (by omega))).onSet ?_
        intro _ x
        have u := mem_iInter.mp x.2 (h-1)
        rw [Nat.sub_add_cancel ph] at u
        exact u
    refine (Fare.count (Wind.summable G.M) (fun i => slot (i+1) (Nat.succ_pos _))).give ?_
    intro _ x k p
    cases k with
    | zero => omega
    | succ k => exact mem_iInter.mp x k

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit.Season
