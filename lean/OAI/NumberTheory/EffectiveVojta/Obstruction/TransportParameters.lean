module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportNetwork
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.ABC.Transport.BoxMain
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

abbrev Mask := G P.s ℤ
abbrev Label := Fin P.σ.N

def span (a : ℝ) : ℝ := exp (-a * P.X) * P.H

/-- Packet systems and degree parameters satisfying `q ≥ exp (H^2)`. -/
structure Setup where
  q : ℕ
  huge : exp (P.H ^ 2) ≤ q
  T : ℕ
  Tlo : P.σ.gamma * P.σ.n * q ≤ T
  Thi : (T : ℝ) ≤ 2 * P.σ.gamma * P.σ.n * q
  W : PacketSys (Mask P)
  strong : W.Strong P.σ.a q

lemma digit_lower_bound : exp (P.σ.S ^ 280) ≤ P.K := by
  scl only [P.σ.hS, P.K_lo]

lemma n_le : (P.σ.n : ℝ) ≤ P.X := by
  scl unfold [ProbeParameters.X, Scale.B] only [P.σ.hS]

lemma K_le : P.K ≤ P.X := by scl only [P.n_lo, n_le P]

private lemma height_lower_bound : exp (10000 * P.X) ≤ P.H := by
  scl unfold [ProbeParameters.X, Scale.B] only [P.σ.hS, digit_lower_bound P, P.n_lo, P.H_lo]

/-- Bounds relating the fixed scales. -/
lemma scale_bounds : 10 ^ 6 ≤ P.s ∧ (P.s : ℝ) ≤ P.σ.S ∧
    P.σ.S ^ 300 ≤ P.X ∧ exp (10000 * P.X) ≤ P.H :=
  ⟨P.s_lo, P.s_hi, by scl only [P.σ.hS, digit_lower_bound P, K_le P], height_lower_bound P⟩

lemma H_pos : 0 < P.H := (exp_pos _).trans_le (height_lower_bound P)

lemma span_pos (a : ℝ) : 0 < span P a := mul_pos (exp_pos _) (H_pos P)

lemma prime_bounds {i : Label P} (hi : i ≠ P.star) :
    0 < P.prime i ∧
    span P 400 ≤ log (P.prime i) ∧ log (P.prime i) ≤ span P 399 :=
  ⟨(P.prime_prime i hi).pos, P.prime_lo i hi, P.prime_hi i hi⟩

namespace Setup

variable {P} (C : Setup P)

/-- Factor converting a normalized cost to a height bound at the given label. -/
def rate (i : Label P) : ℝ := P.σ.zeta * height P C.T i / (8 * P.σ.n)

/-- Simulation modulus. -/
def modulus (i : Label P) : ℕ := P.prime i ^ P.prec C.T

lemma q_pos : 0 < C.q :=
  Nat.cast_pos.mp ((exp_pos _).trans_le C.huge)

lemma precision_lo : 0 < P.prec C.T := by
  scl unfold [ProbeParameters.prec, Scale.gamma] only [scale_bounds P, C.Tlo, C.huge, P.σ.hn]

lemma precision_hi : (P.prec C.T : ℝ) ≤ exp (-9 * P.X) * C.q := by
  scl unfold [ProbeParameters.prec, Scale.gamma] only [scale_bounds P, n_le P, C.Thi]

lemma star_rate : exp (-P.σ.S) * P.H * C.q ≤ C.rate P.star := by
  rw [rate, height, ite_eq_left rfl]
  scl unfold [Scale.zeta, Scale.gamma] only [P.σ.hS, C.Tlo, P.σ.hn, H_pos P]

lemma rate_lo (i : Label P) : span P 220 * C.q ≤ C.rate i := by
  by_cases e : i = P.star
  · rw [e]
    scl unfold [span] only [C.star_rate, scale_bounds P]
  · rw [rate, height, ite_eq_right e]
    scl unfold [span, Scale.zeta, Scale.gamma] only [scale_bounds P, C.Tlo, P.σ.hn]

lemma rate_pos (i : Label P) : 0 < C.rate i :=
  (mul_pos (span_pos P _) (Nat.cast_pos.mpr C.q_pos)).trans_le (C.rate_lo i)

end Setup

variable {P} {ι : Type} [Fintype ι]

/-- Simultaneous bounds on leakage and normalized height. -/
abbrev BoundedTransport (C : Setup P) (i : Label P) (x y : ι → Mask P) (R : Matrix ι ι ℤ) (d : ℝ) :=
  Good C.W x y R (d * C.rate i) d

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

theorem transport_mono (t : BoundedTransport C i x y R d) (h : d ≤ e) :
    BoundedTransport C i x y R e :=
  t.mono (mul_le_mul_of_nonneg_right h (C.rate_pos i).le) h

theorem transport_trans (t : BoundedTransport C i x y R d) (u : BoundedTransport C i y z S e) :
    BoundedTransport C i x z (S * R) (d + e) := by
  rw [BoundedTransport, add_mul]
  exact t.trans u

theorem transport_one [DecidableEq ι]
    (h : (Nat.card {j // x j ≠ y j} : ℝ) ≤ d * Fintype.card ι) :
    BoundedTransport C i x y 1 d := by
  have base := Good.one C.W h
  refine ⟨base.det_ne, fun j => ?_, base.leaks⟩
  have : Nonempty ι := ⟨j⟩
  have hd := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h)
    (Nat.cast_pos.mpr Fintype.card_pos)
  exact base.row.mono (mul_nonneg hd (C.rate_pos i).le) j

lemma s_min (P : ProbeParameters) : 1000 ≤ P.s :=
  (by norm_num : 1000 ≤ 10 ^ 6).trans P.s_lo

lemma length_bound (P : ProbeParameters) :
    (wordLength P.s : ℝ) ≤ exp ((P.s : ℝ)^2) :=
  boxTheorems.wordLength_le (s_min P)

lemma card_box (C : Setup P) {L : ℝ} (h : (P.s : ℝ)^4 ≤ L) (h' : L ≤ P.H) :
    Fintype.card (Box P.s L) ≤ C.q := by
  scl only [scale_bounds P, C.huge, boxTheorems.log_card (s_min P) h, h']

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
