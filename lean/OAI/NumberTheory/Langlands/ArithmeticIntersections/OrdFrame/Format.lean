module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.Combinatorics.Langlands.RatApprox

/-!
# Width and axes of an ordinary tape

See Paper 1, `fixed:first`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Combinatorics.Langlands

open Filter Topology

/-- Modulus and asymptotic width. -/
structure Width (o : OrdFrame) where
  L : ℕ → ℕ+
  w : ℝ
  tends : Tendsto (fun n => Real.log (L n) / n.factorial) o.U.f (𝓝 w)

/-- Positions and their asymptotic multiplicity (`ρ`). -/
structure Axes (o : OrdFrame) where
  ι : ℕ → Type
  [finite : ∀ n, Fintype (ι n)]
  ρ : ℝ
  tends : Tendsto (fun n => (Nat.card (ι n) : ℝ) / o.M n) o.U.f (𝓝 ρ)

attribute [instance] Axes.finite

variable {o : OrdFrame}

lemma Width.nonneg (W : Width o) : 0 ≤ W.w :=
  ge_of_tendsto W.tends (Eventually.of_forall fun n =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (W.L n).pos)) (by positivity))

lemma Axes.nonneg (m : Axes o) : 0 ≤ m.ρ :=
  ge_of_tendsto m.tends (Eventually.of_forall fun n =>
    div_nonneg (by positivity) (by positivity))

/-- Integer exponent for the `s`-radix at `p`. -/
def ticks (p : Nat.Primes) (s : ℝ) (n : ℕ) : ℕ :=
  scaledNat n (max s 0 / logPrime p)

private lemma Ppos (p : Nat.Primes) : 0 < logPrime p :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

theorem tends_ticks (p : Nat.Primes) (s : ℝ) :
    Tendsto (fun n => (ticks p s n : ℝ) / n.factorial) atTop
      (𝓝 (max s 0 / logPrime p)) :=
  tendsto_scaledNat (div_nonneg (le_max_right _ _) (Ppos p).le)

@[simp] theorem ticks_zero (p : Nat.Primes) (n) : ticks p 0 n = 0 := by simp [ticks]

theorem ticks_add (p : Nat.Primes) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, ticks p (s+t) n = ticks p s n + ticks p t n := by
  simp only [ticks, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), add_div]
  exact eventually_scaledNat_add (div_nonneg hs (Ppos p).le) (div_nonneg ht (Ppos p).le)

/-- Width with a canonical prime-power modulus. Also serves as a radix multiplier. -/
def ppow (o : OrdFrame) (p : Nat.Primes) (s : ℝ) : Width o where
  L n := ⟨(p : ℕ) ^ ticks p s n, pow_pos p.prop.pos _⟩
  w := max s 0
  tends := by
    apply Tendsto.mono_left _ o.free
    change Tendsto (fun n => Real.log (((p : ℕ) ^ ticks p s n : ℕ) : ℝ) / n.factorial) _ _
    have h := (tends_ticks p s).mul_const (logPrime p)
    rw [div_mul_cancel₀ _ (Ppos p).ne'] at h
    simpa only [Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div, logPrime] using h

theorem ppow_w (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    (o.ppow p s).w = s := max_eq_left hs

/-- Standard multiplicity (density one). -/
def stdAxes (o : OrdFrame) : Axes o where
  ι n := Fin (o.M n)
  ρ := 1
  tends := by
    simp only [Nat.card_fin]
    apply tendsto_const_nhds.congr
    intro n
    exact (div_self (by positivity)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
