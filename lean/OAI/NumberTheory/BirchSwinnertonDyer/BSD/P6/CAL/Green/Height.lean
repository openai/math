module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Torus

/-!
Normalization: reading a height by an Archimedean evaluation on the torus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open scoped ComplexConjugate Real
local notation "ii" => Complex.I

/-- A height defined by control and duplication on good (numerator, denominator) pairs. -/
structure Riser where
  Holds : ℝ → ℝ → ℝ → Prop
  pos {a b h} : Holds a b h → 0 < b ∧ b < a
  bound : ∃ C : ℝ, ∀ a b h, Holds a b h → |h - Real.log a| ≤ C
  raise {a b h} : Holds a b h → Holds ((a^2+b^2)^2) (4*a*b*(a^2-b^2)) (4*h)

def AtHeight (h : ℝ) : Prop := ∃ r : Riser, r.Holds 16 9 h

namespace Torus

variable (T : Torus) {a b : ℝ} {u : ℂ}

private lemma norm_sq_y (hb : 0 < b) (ha : b < a) (hu : T.Reg u)
    (hx : T.X u = -((a:ℂ)^2-b^2)/(a*b)) :
    T.Y u ≠ 0 ∧ (2 * ‖T.Y u‖)^2 =
      ((a^2+b^2)^2) * (4*a*b*(a^2-b^2)) / (a*b)^4 := by
  have hp : 0 < a := hb.trans ha
  have hq : 0 < a^2-b^2 := sub_pos.mpr (by gcongr)
  have hr : T.Y u^2 = -(((a^2-b^2)*(a^2+b^2)^2/(a*b)^3 : ℝ) : ℂ) := by
    rw [T.curve hu, hx]
    push_cast
    field_simp
    ring
  have hs := congrArg norm hr
  rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hs
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, norm_zero, sq, mul_zero] at hs
    exact (ne_of_lt (by positivity)) hs
  · rw [mul_pow, hs]
    field_simp
    norm_num

private lemma raise_X (hb : 0 < b) (ha : b < a) (hu : T.Reg u)
    (hx : T.X u = -((a:ℂ)^2-b^2)/(a*b)) :
    T.X (2*u) = let c : ℂ := ((a:ℂ)^2+b^2)^2; let d : ℂ := 4*a*b*(a^2-b^2); -(c^2-d^2)/(c*d) := by
  have hp : 0 < a := hb.trans ha
  have hq : 0 < a^2-b^2 := sub_pos.mpr (by gcongr)
  have h₀ := (T.norm_sq_y hb ha hu hx).1
  rw [T.double_X hu h₀]
  dsimp only
  have h₁ : (a:ℂ)^2-b^2 ≠ 0 := by exact_mod_cast hq.ne'
  have h₂ : (a:ℂ)^2+b^2 ≠ 0 := by exact_mod_cast (by positivity : a^2+b^2 ≠ 0)
  rw [div_eq_div_iff (by simp [h₀]) (by simp [h₁,h₂,hp.ne',hb.ne']),
    T.curve hu, hx]
  have an : (a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have bn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

private lemma norm_gap (hb : 0 < b) (ha : b < a)
    (hx : T.X u = -((a:ℂ)^2-b^2)/(a*b)) :
    |Real.log (1 + ‖T.X u‖) + Real.log (a*b) - 2 * Real.log a| ≤ Real.log 2 := by
  have hp : 0 < a := hb.trans ha
  have hq : 0 < a^2-b^2 := sub_pos.mpr (by gcongr)
  have h : ‖T.X u‖ = (a^2-b^2)/(a*b) := by
    have hr : T.X u = -(((a^2-b^2)/(a*b) : ℝ) : ℂ) := by push_cast; rw [hx, neg_div]
    rw [hr, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlog : Real.log (a^2) = 2 * Real.log a := by rw [Real.log_pow]; norm_num
  rw [← Real.log_mul (by positivity) (by positivity), ← hlog,
    abs_le, h, add_mul, div_mul_cancel₀ _ (by positivity), one_mul]
  constructor
  · exact (neg_nonpos.mpr (Real.log_nonneg (by norm_num))).trans
      (sub_nonneg.mpr (Real.log_le_log (by positivity) (by nlinarith)))
  · rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)

/-- Amplify bounded defects. -/
lemma exact_height (r : Riser) {h} (hr : r.Holds a b h) (hu : T.Reg u)
    (hx : T.X u = -((a:ℂ)^2-b^2)/(a*b)) :
    2 * T.lamp u + Real.log (a*b) = 2*h := by
  obtain ⟨B,hB⟩ := T.lamp_bound
  obtain ⟨C,hC⟩ := r.bound
  have A (n : ℕ) :
      4^n * |2 * T.lamp u + Real.log (a*b) - 2*h| ≤ B + Real.log 2 + 2*C := by
    induction n generalizing a b h u with
    | zero =>
      obtain ⟨hb,ha⟩ := r.pos hr
      rw [pow_zero, one_mul, abs_le]
      have h₁ := abs_le.mp (T.norm_gap hb ha hx)
      have h₂ := abs_le.mp (hC _ _ _ hr)
      have h₃ := abs_le.mp (hB u)
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨hb,ha⟩ := r.pos hr
      obtain ⟨hy,hrat⟩ := T.norm_sq_y hb ha hu hx
      have hd := (T.double hu).mpr hy
      have ih' := ih (r.raise hr) hd (by push_cast; exact T.raise_X hb ha hu hx)
      rw [T.lamp_double hd] at ih'
      rw [pow_succ, mul_assoc]
      have hp : 0 < a := hb.trans ha
      have hq : 0 < a^2-b^2 := sub_pos.mpr (by gcongr)
      have hl := congrArg Real.log hrat
      rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow] at hl
      refine le_of_eq_of_le ?_ ih'
      congr 1
      nth_rw 1 [← abs_of_pos (by norm_num : (0:ℝ)<4)]
      rw [← abs_mul]
      congr 1
      push_cast at hl
      linarith
  by_contra hn
  have hne := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((B + Real.log 2 + 2*C) / |2 * T.lamp u + Real.log (a*b) - 2*h|) (by norm_num : (1:ℝ)<4)
  exact (div_lt_iff₀ hne).mp hn |>.not_ge (A n)

private lemma conj_key {α : ℂ} (h : α^2 + α + 2 = 0) : conj α = -1-α := by
  have H := congrArg Complex.re h
  have K := congrArg Complex.im h
  simp [sq] at H K
  have n : α.im ≠ 0 := by intro hn; rw [hn] at H; nlinarith [sq_nonneg (2*α.re+1)]
  apply Complex.ext
  · simp
    apply mul_left_cancel₀ n
    linarith
  · simp

private lemma norm_Y_helper {n : ℝ} (hn : 0 ≤ n) (hu : T.Reg u)
    (h : conj (T.X u^3 + 4*T.X u) * (T.X u^3 + 4*T.X u) = (n:ℂ)^4) :
    ‖T.Y u‖ = n := by
  have hs : ‖T.Y u‖^4 = n^4 := by
    apply_fun ((↑) : ℝ → ℂ)
    · rw [show 4 = 2*2 by decide, pow_mul, ← norm_pow, Complex.sq_norm,
        Complex.normSq_eq_conj_mul_self, T.curve hu, h]
      push_cast
      rfl
    · exact Complex.ofReal_injective
  exact pow_left_inj₀ (norm_nonneg _) hn (by decide : 4 ≠ 0) |>.mp hs

private lemma norm_cm (hu : T.Reg u) (h : T.X u^2 + T.X u + 2 = 0) :
    ‖T.Y u‖ = 2 := by
  apply T.norm_Y_helper (by norm_num) hu
  rw [map_add, map_pow, map_mul, map_ofNat, conj_key h]
  push_cast
  grind

lemma veil_cm (hu : T.Reg u) (h : T.X u^2 + T.X u + 2 = 0) :
    ‖T.veil u‖^2 = 128 := by
  rw [veil, norm_mul, T.norm_cm hu h, mul_pow, Complex.sq_norm]
  apply_fun ((↑) : ℝ → ℂ)
  · push_cast
    rw [Complex.normSq_eq_conj_mul_self, map_sub, map_pow, map_ofNat, conj_key h]
    grind
  · exact Complex.ofReal_injective

lemma lamp_cm (hu : T.Reg u) (h : T.X u^2 + T.X u + 2 = 0) {H} (hr : AtHeight H) :
    16 * T.lamp u - 7 * Real.log 2 = H := by
  obtain ⟨r,hr⟩ := hr
  have n₁ := T.norm_cm hu h
  have y₁ : T.Y u ≠ 0 := by intro hn; rw [hn] at n₁; norm_num at n₁
  have hu₂ := (T.double hu).mpr y₁
  have x₂ : T.X (2*u) = (2 - 5 * T.X u) / 4 := by
    rw [T.double_X hu y₁, div_eq_iff (by simp [y₁]), T.curve hu]
    grind
  have n₂ : ‖T.Y (2*u)‖ = 3 := by
    apply T.norm_Y_helper (by norm_num) hu₂
    rw [x₂, map_add, map_pow, map_mul, map_div₀, map_sub, map_mul, conj_key h]
    simp only [map_ofNat, Complex.ofReal_ofNat]
    grind
  have y₂ : T.Y (2*u) ≠ 0 := by intro hn; rw [hn] at n₂; norm_num at n₂
  have hu₄ := (T.double hu₂).mpr y₂
  have x₄ : T.X (2*(2*u)) = -(16^2 - 9^2)/(16*9) := by
    rw [T.double_X hu₂ y₂, div_eq_iff (by simp [y₂]), T.curve hu₂, x₂]
    grind
  have e := T.exact_height r hr hu₄ (by push_cast; exact x₄)
  rw [T.lamp_double hu₄, T.lamp_double hu₂, n₁, n₂, show (16:ℝ)*9 = 2^4 * 3^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at e
  push_cast at e
  linarith

end Torus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
