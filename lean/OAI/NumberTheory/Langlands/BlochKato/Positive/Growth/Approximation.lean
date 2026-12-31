module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Langlands.PlacesDefs
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Approximation on prime intervals (P9)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open Filter Topology Real

def ell (v : FinPlace ℚ) : ℝ := log v.q
def mass (v : FinPlace ℚ) : ℝ := ell v / v.q

variable {p : ℕ} [Fact p.Prime]

/-- P9 pos:def:approx.

`p` is ℓ here. Parameters:
* `S` fixed finite set of primes which can be ignored entirely;
* `δ > 0` sets the valuation scale (take `exp (-δ) = ‖π‖`);
* `γ > 0` exceptional rate;
* `ρ` exponent.

Index the periods by a nonempty finite type; coefficients are presented
as integer / positive denominator. Assignments outside their range of use
can have arbitrary values.
-/
structure Approximation (S : Finset (FinPlace ℚ)) (δ γ ρ : ℝ)
    (g : FinPlace ℚ → QpBar p) where
  P : Type
  [fin : Fintype P]
  nz : Nonempty P
  C : ℝ
  C_nn : 0 ≤ C
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  precision : ℕ → ℝ
  precision_pos : ∀ j, 0 < precision j
  H : ℕ → ℝ
  H_nn : ∀ j, 0 ≤ H j
  eta : ℕ → ℝ
  eta_lim : Tendsto eta atTop (𝓝 0)
  large : Tendsto (fun j => min (hi j) (precision j)) atTop atTop
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    max 1 (max (lo j) (H j)) ≤ ε * min (hi j) (precision j)
  θ : ℕ → P → Cp p
  M : ℝ
  exclude : ℕ → ℕ → Finset (FinPlace ℚ)
  negligible : ∀ j s, ∑ v ∈ exclude j s, mass v ≤ M * exp (-(γ * s))
  den : ℕ → ℕ → ℕ
  den_pos : ∀ j s, 0 < den j s
  den_bound : ∀ j s, log (den j s) ≤ H j + C * (s + 1 : ℝ)
  num : ℕ → ℕ → FinPlace ℚ → P → ℤ
  estimates : ∀ (j s : ℕ) v, v ∉ S → ell v ∈ Set.Ico (s : ℝ) (s + 1 : ℝ) →
    ell v ∈ Set.Icc (lo j) (hi j) → v ∉ exclude j s →
    ‖algebraMap (QpBar p) (Cp p) (g v) -
      ∑ i, (num j s v i : Cp p) / den j s * θ j i‖ ≤ exp (-(δ * precision j)) ∧
    ∀ i, |(num j s v i : ℝ) / den j s| ≤ exp (H j + (ρ + eta j) * ell v)

attribute [instance] Approximation.fin

/-- Multiply prime values by a power of the prime. -/
def twist (w : ℤ) (g : FinPlace ℚ → QpBar p) (v : FinPlace ℚ) : QpBar p :=
  (v.q : QpBar p) ^ w * g v

/-- P9 pos:admissible. To be used on values at arithmetic Frobenius. -/
def Admissible (S : Finset (FinPlace ℚ)) (δ γ : ℝ)
    (g : FinPlace ℚ → QpBar p) (a : ℝ) : Prop :=
  ∃ w : ℤ, Nonempty (Approximation S δ γ (w + a) (twist w g))

theorem admissible_of_approximation {S : Finset (FinPlace ℚ)} {δ γ a : ℝ}
    {g : FinPlace ℚ → QpBar p} (h : Nonempty (Approximation S δ γ a g)) :
    Admissible S δ γ g a :=
  ⟨0, by simpa [show twist 0 g = g by ext; simp [twist]]⟩

theorem ell_pos (v : FinPlace ℚ) : 0 < ell v :=
  log_pos (by exact_mod_cast v.one_lt_q)

theorem exp_ell (v : FinPlace ℚ) : exp (ell v) = v.q :=
  exp_log (by exact_mod_cast v.q_pos)

theorem mass_nn (v : FinPlace ℚ) : 0 ≤ mass v :=
  div_nonneg (ell_pos v).le (Nat.cast_nonneg _)

theorem exists_ell_threshold {P : FinPlace ℚ → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ c : ℝ, ∀ v, c ≤ ell v → P v := by
  obtain ⟨c, hc⟩ := ((show Set.Finite {v | ¬ P v} from h).image ell).bddAbove
  exact ⟨c + 1, fun v hv => by
    by_contra n
    exact (not_le_of_gt (lt_add_one c)) (hv.trans (hc ⟨v, n, rfl⟩))⟩

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
