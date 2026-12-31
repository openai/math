module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Polynomial estimates by testing at the worst scale

A shortcut for ordinary uniform estimates.

Goal: `∃ c > 0, ∀ x, ... ‖f x‖ ≤ c * |g x|`.
`open PolyCost; refine trial ?_; evintro x hx ...`
introduces hyper test variables in an `Ev` goal; now allowed constant C
is unlimited. Prove `ordinary.Dom (f x) (g x)`, conclude by `finish_const`.

Goal: `∃ n c, 0 < c ∧ ∀ x, ... ‖f x‖ ≤ c * (cost x)^n * |g x|`.
`refine trial_poly ?_; evintro x hx ...`.
Prove `(scale (cost x)).g.Dom (f x) (g x)`, using that cost itself is
subpower (`subpower (cost x)`). Conclude by `finish_poly`. Cost ≥1 required.
If cost includes constants indexed by n (e.g. estimate requires the first
n seminorms of something), this still works, as the scale can depend on
the unlimited trial exponent N.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- For an `Ev` goal, enter quantifiers (fixed type, or nonempty when dependent)
or implications along test sequences. β-reduces target periodically. -/
scoped macro "evintro" xs:(ppSpace colGt ident)+ : tactic => do
  let mut t ← `(tactic| evt_beta)
  for x in xs.reverse do
    t ← `(tactic| (
      (first
      | refine Ev.imp_iff.mpr ?_
      | refine Ev.forall_iff.mpr ?_
      | refine Ev.forall_dep.mpr ?_)
      evt_beta
      intro $x:ident
      $t:tactic))
  return t

namespace PolyCost

/-- Trial exponent, an unlimited natural number. -/
def N : ℋ ℕ := Cur.n + 1

/-- Trial constant. -/
def C : ℋ ℝ := (2:ℝ) ^ N

theorem C_large (c : ℝ) : Ev (c ≤ C) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (show (1:ℝ) < 2 from one_lt_two)
  evt [Ev.le_n n] with h
  exact hn.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ_of_le h))

theorem C_gt_one [Cur] : 1 < C :=
  one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _)

theorem C_pos [Cur] : 0 < C :=
  zero_lt_one.trans C_gt_one

theorem trial {p : ℝ → Prop} (h : Ev (p C)) :
    ∃ c > 0, p c :=
  Ev.const_iff.mp (Ev.of_ex ⟨C, Ev.and (.all C_pos) h⟩)

theorem trial_poly {p : ℕ → ℝ → Prop} (h : Ev (p N C)) :
    ∃ n c, 0 < c ∧ p n c :=
  Ev.const_iff.mp (Ev.of_ex ⟨N, Ev.of_ex ⟨C, Ev.and (.all C_pos) h⟩⟩)

variable (f : ℋ ℝ)

/-- A test scale dominated by the trial polynomial if f ≥ 1,
with respect to which f itself is subpower. -/
def scale : Scale where
  val := C * max 1 |f| ^ N
  one_lt := C_gt_one.trans_le <| le_mul_of_one_le_right C_pos.le <|
    one_le_pow₀ (le_max_left ..)
  large c := (C_large c).mono fun h =>
    h.trans <| le_mul_of_one_le_right C_pos.le <| one_le_pow₀ (le_max_left ..)

theorem scale_eq [Cur] (hf : 1 ≤ f) : (scale f).val = C * f ^ N := by
  simp only [scale, abs_of_pos (zero_lt_one.trans_le hf), max_eq_right hf]

theorem subpower : (scale f).g.Dom f 1 := by
  intro e he
  obtain ⟨n, hn⟩ := exists_nat_gt (1/e)
  evt [Ev.le_n n] with h
  have hnN : n ≤ N := Nat.le_succ_of_le h
  have hne : 1 ≤ (N : ℝ) * e := (div_le_iff₀ he).mp (hn.le.trans (by exact_mod_cast hnN))
  rw [Real.norm_eq_abs, abs_one, mul_one]
  let b := max 1 |f|
  have hb : 1 ≤ b := le_max_left ..
  have hb' : 0 ≤ b := zero_le_one.trans hb
  calc
    |f| ≤ b := le_max_right ..
    _ ≤ b ^ ((N : ℝ) * e) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hb hne
    _ = (b ^ N) ^ e := by rw [Real.rpow_natCast_mul hb']
    _ ≤ (scale f).val ^ e := Real.rpow_le_rpow (pow_nonneg hb' _)
      (le_mul_of_one_le_left (pow_nonneg hb' _) C_gt_one.le) he.le

variable {E : ℋ (Type*)} [∀ [Cur], Norm E] {x : ℋ E} {g : ℋ ℝ}

theorem finish_poly (hf : Ev (1 ≤ f)) (hx : (scale f).g.Dom x g) :
    Ev (‖x‖ ≤ C * f ^ N * |g|) := by
  evt [hf, hx 1 zero_lt_one] with hf h
  rwa [Real.rpow_one, scale_eq f hf] at h

theorem finish_const (hx : ordinary.Dom x g) : Ev (‖x‖ ≤ C * |g|) := by
  obtain ⟨c, h⟩ := hx
  evt [h, C_large c] with h h'
  exact h.trans (mul_le_mul_of_nonneg_right h' (abs_nonneg _))

example : ∃ n : ℕ, ∃ c > (0:ℝ), ∀ x : ℝ, 1 ≤ x → ‖x‖ ≤ c * x^n * |(1:ℝ)| := by
  refine trial_poly ?_
  evintro x hx
  exact finish_poly x hx (subpower x)

end PolyCost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
