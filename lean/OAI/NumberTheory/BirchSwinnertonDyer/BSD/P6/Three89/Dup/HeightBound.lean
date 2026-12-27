module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup.Primitive
public import Mathlib.NumberTheory.Height.NumberField


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup

open WeierstrassCurve WeierstrassCurve.Affine Height Real Filter Topology

private lemma lower (A D : ℝ) : (A^2 + 4/3*D^2)^2 ≤ m A D := by
  unfold m
  linarith [sq_nonneg ((A-3/4*D)*D),sq_nonneg (D^2)]

private lemma upper (A D : ℝ) :
    max |m A D| |D*g A D| ≤ 17 * max |A| |D| ^ 4 := by
  let k := max |A| |D|
  have hA : |A| ≤ k := le_max_left _ _
  have hD : |D| ≤ k := le_max_right _ _
  unfold m g
  have hk : 0 ≤ k := by positivity
  have tri (a b c d : ℝ) :
      |a+b-c+d| ≤ |a|+|b|+|c|+|d| := by
    rw [sub_eq_add_neg]
    grw [abs_add_le, abs_add_le, abs_add_le, abs_neg]
  apply max_le
  · calc
      _ ≤ k^4 + 4*k^2*k^2 + 2*k*k^3 + 3*k^4 := by
        grw [tri]
        simp only [abs_mul,abs_pow, Nat.abs_ofNat]
        gcongr
      _ ≤ 17*k^4 := by linarith [sq_nonneg (k^2)]
  · calc
      _ ≤ k*(4*k^3 + 4*k^2*k + 8*k*k^2 + k^3) := by
        rw [abs_mul]
        grw [tri]
        simp only [abs_mul,abs_pow, Nat.abs_ofNat]
        gcongr
      _ = 17*k^4 := by ring

def box (A D : ℤ) := log (max |(A:ℝ)| |(D:ℝ)|)
def low (A D : ℤ) := log ((A:ℝ)^2 + 4/3*(D:ℝ)^2) / 2

variable {W : Affine ℚ} {T : W.Point} {d A D : ℤ}

lemma box_eq (pr : IsCoprime A D) :
    box A D = logHeight₁ ((A:ℚ)/D) := by
  rw [logHeight₁_div_eq_logHeight]
  have h : Finset.univ.gcd ![A,D] = 1 := by
    simp [Fin.univ_succ]
    change ((A.gcd (normalize D) : ℕ) : ℤ) = 1
    have := Int.isCoprime_iff_gcd_eq_one.mp pr
    rw [← Int.abs_eq_normalize]
    simpa [Int.gcd_def, Int.natAbs_abs] using this
  have eq := Rat.logHeight_eq_max_abs_of_gcd_eq_one h
  rw [show ![(A:ℚ),D] = Int.cast ∘ ![A,D] by funext i; fin_cases i <;> rfl, eq]
  have e : ⨆ i, |![A,D] i| = max |A| |D| := by
    have h := le_ciSup (f := fun i => |![A,D] i|) (Set.finite_range _).bddAbove
    exact le_antisymm (ciSup_le (by intro i; fin_cases i <;> simp))
      (max_le (h 0) (h 1))
  simp [box,e]

lemma box_le (nz : D ≠ 0) : box A D ≤ low A D := by
  unfold box low
  rw [le_div_iff₀' (by norm_num), ← Nat.cast_ofNat (R := ℝ), ← log_pow]
  have : (0:ℝ) < max |(A:ℝ)| |(D:ℝ)| := by positivity
  apply log_le_log (by positivity)
  cases max_choice |(A:ℝ)| |(D:ℝ)| <;> rename_i e <;> rw [e,sq_abs] <;>
    linarith [sq_nonneg (A:ℝ),sq_nonneg (D:ℝ)]

lemma low_dbl (nz : D ≠ 0) : 4 * low A D ≤ box (m A D) (D * g A D) := by
  have hl := log_le_log (by positivity)
    ((lower (A:ℝ) (D:ℝ)).trans ((le_abs_self _).trans
      (le_max_left _ |(D:ℝ) * g (A:ℝ) D|)))
  rw [log_pow] at hl
  unfold low box
  unfold g m at *
  push_cast at *
  linarith

lemma box_dbl (nz : D ≠ 0) : box (m A D) (D * g A D) ≤ log 17 + 4 * box A D := by
  have : 0 < m (A:ℝ) (D:ℝ) := lt_of_lt_of_le (by positivity) (lower _ _)
  have hl := log_le_log (by positivity) (upper (A:ℝ) (D:ℝ))
  rw [log_mul (by positivity) (by positivity), log_pow] at hl
  unfold box
  unfold g m at *
  push_cast at *
  exact hl

lemma Rep.naive (rep : Rep d T A D) (s : Shape W ↑d) :
    |logHeight T.xRep - box A D| ≤ logHeight₁ (d:ℚ) := by
  obtain ⟨x,y,h,rfl,e⟩ := rep.eqn
  rw [box_eq rep.cop,Point.xRep_some,← logHeight₁_eq_logHeight]
  have hx : (d:ℚ) * ((A:ℚ)/D) = x := by
    rw [← mul_div_assoc,←e,mul_div_cancel_right₀]
    exact_mod_cast rep.nz
  have hi := logHeight₁_mul_le (d:ℚ) ((A:ℚ)/D)
  have lo := logHeight₁_mul_le (d:ℚ)⁻¹ x
  rw [hx] at hi
  rw [logHeight₁_inv, show (d:ℚ)⁻¹ * x = A/D by rw [←hx, inv_mul_cancel_left₀ s.ne]] at lo
  rw [abs_le]
  constructor <;> linarith

variable (s : Shape W ↑d) (hd : IsCoprime 389 d)
include s hd

private lemma iter (rep : Rep d T A D) (n : ℕ) :
    let H := logHeight ((2^n : ℕ) • T).xRep / 4^n
    let err := logHeight₁ (d:ℚ) / 4^n
    box A D ≤ H + err ∧
      H - err ≤ box A D + log 17 / 3 ∧
      (0 < n → low A D ≤ H + err) := by
  induction n generalizing T A D with
  | zero =>
    obtain ⟨h1,h2⟩ := abs_le.mp (rep.naive s)
    simp
    constructor <;> linarith [log_nonneg (show (1:ℝ) ≤ 17 by norm_num)]
  | succ n ih =>
    obtain ⟨h1,h2,-⟩ := ih (rep.dbl s hd)
    dsimp
    rw [pow_succ,mul_smul,two_smul]
    rw [pow_succ,← div_div,← div_div]
    have hg := (low_dbl (A := A) rep.nz).trans h1
    refine ⟨(box_le rep.nz).trans ?_,?_,fun _ => ?_⟩
    · linarith
    · linarith [box_dbl (A := A) rep.nz]
    · linarith

/-- The height estimate. -/
theorem bounds (rep : Rep d T A D) {h : ℝ}
    (lim : Tendsto (fun n : ℕ => logHeight ((2^n : ℕ) • T).xRep / 4^n)
      atTop (𝓝 h)) :
    low A D ≤ h ∧ h ≤ box A D + log 17 / 3 := by
  have err : Tendsto (fun n : ℕ => logHeight₁ (d:ℚ) / 4^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  constructor
  · rw [← add_zero h]
    apply ge_of_tendsto (lim.add err)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (iter s hd rep n).2.2 hn
  · rw [← sub_zero h]
    apply le_of_tendsto (lim.sub err)
    exact Eventually.of_forall fun n => (iter s hd rep n).2.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Dup
