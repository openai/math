module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Approximation

/-!
# Inputs for the growth test on prime traces
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter Topology Real

variable {p : ℕ} [Fact p.Prime]

/-- Archimedean growth bound, constant written exponentially. -/
def Bound (f : FinPlace ℚ → ℂ) (a : ℝ) : Prop :=
  ∃ c : ℝ, ∀ᶠ v in cofinite, ‖f v‖ ≤ exp (c + a * ell v)

/-- Algebraic values presented in fixed coordinates with small integer coefficients. -/
structure Coordinates (f : FinPlace ℚ → QpBar p) (a : ℝ) where
  I : Type
  [fin : Fintype I]
  b : I → QpBar p
  integral : ∀ i, IsIntegral ℤ (b i)
  m : FinPlace ℚ → I → ℤ
  c : ℝ
  estimates : ∀ᶠ v in cofinite,
    f v = ∑ i, m v i * b i ∧ ∀ i, ‖m v i‖ ≤ exp (c + a * ell v)

attribute [instance] Coordinates.fin

def Arithmetic (f : FinPlace ℚ → QpBar p) (a : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Nonempty (Coordinates (twist n f) (n + a))

/-- Log-sized windows. -/
structure Windows where
  win : ℕ → Finset (FinPlace ℚ)
  mem : ∀ (s : ℕ), ∀ v ∈ win s, ell v ∈ Set.Ico (s : ℝ) (s + 1 : ℝ)
  mass_limit : Tendsto (fun s => ∑ v ∈ win s, mass v) atTop (𝓝 1)

/-- First moment limit in those windows. -/
def Windows.Mean (W : Windows) (f : FinPlace ℚ → ℂ) (z : ℂ) : Prop :=
  Tendsto (fun s => ∑ v ∈ W.win s, (mass v : ℂ) * f v) atTop (𝓝 z)

/-- A finite family of traces of controlled growth with dual traces
satisfying a prime number theorem. -/
structure TraceData (ι : QpBar p ≃+* ℂ) (I : Type) where
  windows : Windows
  weight : I → ℝ -- growth exponent (half the arithmetic weight)
  f : I → FinPlace ℚ → QpBar p
  dual : I → FinPlace ℚ → QpBar p
  arithmetic : ∀ i, Arithmetic (f i) (weight i)
  bound : ∀ i, Bound (fun v => ι (f i v)) (weight i)
  dual_bound : ∀ i, Bound (fun v => ι (dual i v)) (-weight i)
  gram : ∀ i r, weight i = weight r →
    windows.Mean (fun v => ι (f i v) * ι (dual r v)) (by classical exact if i = r then 1 else 0)

theorem Bound.mul {f g : FinPlace ℚ → ℂ} {a b : ℝ}
    (hf : Bound f a) (hg : Bound g b) : Bound (fun v => f v * g v) (a + b) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with v hc hd
  rw [norm_mul, add_mul, add_add_add_comm c, exp_add]
  exact mul_le_mul hc hd (norm_nonneg _) (exp_pos _).le

theorem Bound.twist {ι : QpBar p ≃+* ℂ} {f : FinPlace ℚ → QpBar p} {a : ℝ}
    (hf : Bound (fun v => ι (f v)) a) (w : ℤ) :
    Bound (fun v => ι (Growth.twist w f v)) (w + a) := by
  simp_rw [Growth.twist, map_mul]
  refine Bound.mul ⟨0, Eventually.of_forall fun v => ?_⟩ hf
  dsimp only
  rw [map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast, zero_add, ← exp_ell]
  apply le_of_eq
  apply Complex.ofReal_injective
  push_cast
  exact (Complex.exp_int_mul ..).symm

theorem twist_product (ι : QpBar p ≃+* ℂ) (f g : FinPlace ℚ → QpBar p) (w : ℤ)
    (v : FinPlace ℚ) :
    ι (twist w f v) * ι (twist (-w) g v) = ι (f v) * ι (g v) := by
  have : (v.q : QpBar p) ≠ 0 := Nat.cast_ne_zero.mpr v.q_pos.ne'
  rw [← map_mul, twist, twist, mul_mul_mul_comm, zpow_neg,
    mul_inv_cancel₀ (zpow_ne_zero _ this), one_mul, map_mul]

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
