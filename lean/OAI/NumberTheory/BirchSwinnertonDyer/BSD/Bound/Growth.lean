module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β : Type*} {u v f g : α → ℝ}


namespace Growth

variable (P Q : Growth) (x c : ℝ)

@[ext] theorem ext {P Q : Growth} (h : ∀ x, P x = Q x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

def const (c : ℝ) : Growth where
  toFun _ := |c|
  nonneg' _ := by positivity
  mono' _ _ _ := le_rfl
  power' := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |c| (show (1:ℝ) < 2 by norm_num)
    exact ⟨n, fun x hx => hn.le.trans (by gcongr; linarith)⟩

def id : Growth where
  toFun x := max 0 x
  nonneg' _ := le_max_left _ _
  mono' _ _ h := by dsimp; gcongr
  power' := ⟨1, fun x hx => by rw [pow_one, max_eq_right hx]; linarith⟩

instance : Add Growth := ⟨fun P Q => {
  toFun := fun x => P x + Q x
  nonneg' := fun x => by positivity
  mono' := fun x y h => by dsimp; gcongr
  power' := by
    obtain ⟨n, hn⟩ := P.power
    obtain ⟨m, hm⟩ := Q.power
    refine ⟨1 + max n m, fun x hx => ?_⟩
    rw [pow_add, pow_one]
    calc
      _ ≤ (2+x)^n + (2+x)^m := add_le_add (hn x hx) (hm x hx)
      _ ≤ (2+x)^(max n m) + (2+x)^(max n m) := by gcongr <;> grind
      _ ≤ _ := by rw [← two_mul]; gcongr; linarith
}⟩

instance : Mul Growth := ⟨fun P Q => {
  toFun := fun x => P x * Q x
  nonneg' := fun x => by positivity
  mono' := fun x y h => by dsimp; gcongr
  power' := by
    obtain ⟨n, hn⟩ := P.power
    obtain ⟨m, hm⟩ := Q.power
    exact ⟨n+m, fun x hx => by rw [pow_add]; gcongr; exact hn x hx; exact hm x hx⟩
}⟩

instance : Pow Growth ℕ := ⟨fun P k => {
  toFun := fun x => P x ^ k
  nonneg' := fun x => by positivity
  mono' := fun x y h => by dsimp; gcongr
  power' := by
    obtain ⟨n, hn⟩ := P.power
    exact ⟨n*k, fun x hx => by rw [pow_mul]; gcongr; exact hn x hx⟩
}⟩

@[simp] theorem add_apply : (P + Q) x = P x + Q x := rfl
@[simp] theorem mul_apply : (P * Q) x = P x * Q x := rfl
@[simp] theorem pow_apply (n : ℕ) : (P ^ n) x = P x ^ n := rfl
@[simp] theorem const_apply : const c x = |c| := rfl
@[simp] theorem id_apply : id x = max 0 x := rfl

instance {n : ℕ} : OfNat Growth n := ⟨const n⟩

@[simp] theorem zero_apply : (0 : Growth) x = 0 := by
  change |((0:ℕ):ℝ)| = _
  simp
@[simp] theorem one_apply : (1 : Growth) x = 1 := by
  change |((1:ℕ):ℝ)| = _
  simp
@[simp] theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Growth) x = OfNat.ofNat n := abs_of_nonneg (by positivity)
@[simp] theorem two_apply : (2 : Growth) x = 2 := ofNat_apply x 2
def comp (P Q : Growth) : Growth where
  toFun x := P (Q x)
  nonneg' _ := P.nonneg _
  mono' := P.mono.comp Q.mono
  power' := by
    obtain ⟨n, hn⟩ := P.power
    obtain ⟨m, hm⟩ := ((2 + Q) ^ n).power
    refine ⟨m, fun x hx => (hn _ (Q.nonneg x)).trans ?_⟩
    simpa using hm x hx

@[simp] theorem comp_apply : (P.comp Q) x = P (Q x) := rfl

end Growth

@[simp] theorem ell_zero : ell 0 = 0 := by simp [ell]
@[simp] theorem ell_abs (x : ℝ) : ell |x| = ell x := by simp [ell]
@[simp] theorem ell_neg (x : ℝ) : ell (-x) = ell x := by simp [ell]

@[simp] theorem ell_le_iff {x y : ℝ} : ell x ≤ ell y ↔ |x| ≤ |y| := by
  rw [← Real.exp_le_exp, exp_ell, exp_ell, add_le_add_iff_left]

theorem ell_le (x : ℝ) : ell x ≤ |x| := by
  rw [← Real.exp_le_exp, exp_ell]
  linarith [Real.add_one_le_exp |x|]

theorem ell_add (x y : ℝ) : ell (x+y) ≤ ell x + ell y := by
  rw [← Real.exp_le_exp, Real.exp_add, exp_ell, exp_ell, exp_ell]
  nlinarith [abs_add_le x y, abs_nonneg x, abs_nonneg y]

theorem ell_mul (x y : ℝ) : ell (x*y) ≤ ell x + ell y := by
  rw [← Real.exp_le_exp, Real.exp_add, exp_ell, exp_ell, exp_ell, abs_mul]
  linarith [abs_nonneg x, abs_nonneg y]

theorem ell_exp (x : ℝ) : ell (Real.exp x) ≤ 1 + |x| := by
  rw [← Real.exp_le_exp, exp_ell, abs_of_pos (Real.exp_pos _), Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (le_abs_self x), Real.add_one_le_exp 1,
    Real.one_le_exp (abs_nonneg x)]

theorem Growth.ell_le (P : Growth) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ell (P x) ≤ C * (1 + ell x) := by
  obtain ⟨n, hn⟩ := (1+P).power
  refine ⟨n, by positivity, fun x => ?_⟩
  rw [← Real.exp_le_exp, exp_ell, abs_of_nonneg (P.nonneg x), Real.exp_nat_mul,
    Real.exp_add, exp_ell]
  calc
    _ ≤ 1 + P |x| := by gcongr; exact le_abs_self _
    _ ≤ _ := by
      specialize hn |x| (abs_nonneg x)
      rw [Growth.add_apply, Growth.one_apply] at hn
      apply hn.trans
      gcongr
      nlinarith [Real.add_one_le_exp 1, abs_nonneg x]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
