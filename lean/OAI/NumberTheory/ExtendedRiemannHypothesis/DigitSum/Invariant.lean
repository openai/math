module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Frame
public import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Estimates
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic

/-!
# Digit sum invariant

We build up a tensor with low signals, outputs `y`, and a running
signal `w`, initially `y`. After accumulation, `w` will be shared.

In `Progress`, the tag, width and budget conditions do not depend
on any sharing of `w`. But the price estimate includes the hypothetical cost
of reading `w` to the current precision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable (Q : DigitPrime K)

/-- Coefficient of price losses. -/
def penalty (D : ℕ) : ℝ :=
  2 * (D : ℝ) + log Q.q

/-- Required progress per lane, on reaching depth `j`. -/
def quota (s : Scale Q.q sa) (D j : ℕ) : ℝ :=
  ((j : ℝ) + extra s.m / (100 : ℝ)) * apertureMass * log Q.q -
    credit s.N j * penalty Q D

/-- Reduce a family of signals, treating it as a single vector signal. -/
def residue {E : Type} {n : ℕ} (j : ℕ) (w : Fin n → E → 𝓞 K) (e : E) (i : Fin n) :
    ZMod (Q.q ^ j) :=
  Q.red j (w i e)

variable {Q}

/-- Digit sum invariant (maintained for `m ≤ j ≤ N`).
`D` is the uniform digit size/error constant. Nothing here depends on any
particular construction of the tensors. The price inequality tracks how
much we'd have if stopping now to read `w` mod `α^j` (before subtracting
the normalized cost of that read under `H`, and without yet sending
any carry). -/
structure Progress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (outputWidth Q s.m)
  width (i e) : WidthLE (w i e) (accWidth Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price :
    n * quota Q s D j ≤
      J.center (V.withFinal lows y) - H.center V - charge lows +
      J.readCost (V.withFinal lows y) (residue Q j w) r.F

variable (Q)

/-- Progress to depth `j`, at fixed lane count. -/
def Attainable (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Progress s H J D r j V lows y w

lemma log_q_pos : 0 < log Q.q :=
  log_pos (by exact_mod_cast Q.q_one_lt)

lemma penalty_nonneg (D : ℕ) : 0 ≤ penalty Q D :=
  add_nonneg (by positivity) (log_q_pos Q).le

lemma log_card_fin_fun (n : ℕ) (A : Type) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]

lemma log_card_vec (q j n : ℕ) :
    log (Nat.card (Fin n → ZMod (q ^ j))) = n * (j * log q) := by
  rw [log_card_fin_fun, Nat.card_zmod, Nat.cast_pow, log_pow]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
