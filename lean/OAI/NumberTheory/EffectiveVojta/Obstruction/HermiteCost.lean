module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportParameters
import OAI.NumberTheory.EffectiveVojta.Obstruction.HighPrecisionTransport
import OAI.NumberTheory.ABC.Transport.HermiteMain
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

@[expose] public section

/-- Admissible range for the interpolation parameter. -/
def InterpolationScale (P : ProbeParameters) (f : ℝ) : Prop :=
  exp (-P.X / 5) ≤ f ∧ f ≤ exp (-(P.σ.S ^ 230))

variable {P : ProbeParameters}

/-- Sampling pattern and move guarantees. The helper can simulate
a target shift for which it is using a smaller representative, or
(when moving by a shift divisible by its prime) the identity. -/
structure SamplingPattern (C : Setup P) (f : ℝ) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  [nonempty : Nonempty J]
  card : Fintype.card J ≤ C.q ^ 2
  node : J → ℤ
  small (j : J) : |(node j : ℝ)| ≤ exp (3 * P.X)
  mat : ℤ → Matrix J J ℤ
  star (k : Fin P.s) (g : Mask P) (t : ℤ) :
    |(t : ℝ)| ≤ exp (f ^ 100 * P.H) →
      BoundedTransport C P.star
        (fun j => g * simple k (node j))
        (fun j => g * simple k (t + node j)) (mat t) (f ^ 4)
  helper (i : Label P) (hi : i ≠ P.star)
      (k : Fin P.s) (g : Mask P) (t₀ t : ℤ) {R₀ : Matrix J J ℤ} :
    |(t : ℝ)| ≤ exp (span P 360) →
    (P.prime i : ℤ) ∣ t₀ - t →
    (R₀ = mat t₀ ∨ t₀ = 0 ∧ R₀ = 1) →
      ∃ R, BoundedTransport C i
        (fun j => g * simple k (node j))
        (fun j => g * simple k (t + node j)) R (f ^ 4) ∧
      red (C.modulus i) R = red (C.modulus i) R₀

attribute [instance] SamplingPattern.fin SamplingPattern.dec SamplingPattern.nonempty

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

/-- Coarse slot count ranges. -/
private def Count (C : Setup P) (f : ℝ) (m ν : ℕ) : Prop :=
  10 / f ^ 10 ≤ m ∧ (m : ℝ) ≤ 20 / f ^ 10 ∧
  f ^ 5 * C.q / 2 ≤ ν ∧ (ν : ℝ) ≤ f ^ 5 * C.q

private lemma counts (C : Setup P) (hf : InterpolationScale P f) : ∃ m ν, Count C f m ν := by
  refine ⟨⌈10 / f ^ 10⌉₊, ⌊f ^ 5 * C.q⌋₊, Nat.le_ceil _, ?_, ?_, ?_⟩
  · scl unfold [InterpolationScale] only [scale_bounds P, hf]
  · scl unfold [InterpolationScale] only [scale_bounds P, C.huge, hf]
  · exact Nat.floor_le (by have := (exp_pos _).trans_le hf.1; positivity)

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

private lemma fits : Fits P.s P.σ.a (f ^ 5) C.q m ν := by
  refine ⟨pow_pos ((exp_pos _).trans_le hf.1) _, ?_, ?_, hc.2.2.2, ?_⟩
  · scl unfold [Scale.a] only [scale_bounds P, hf.2, (exp_pos _).trans_le hf.1]
  · scl only [scale_bounds P, C.huge, hf.1]
  · scl unfold [Count, Scale.a] only [scale_bounds P, (exp_pos _).trans_le hf.1, hc, C.q_pos]

private def price (m ν : ℕ) (t : ℤ) :=
  10 * (m : ℝ) * ν * log (2 + m + |(t : ℝ)|)

private def leak (P : ProbeParameters) (f : ℝ) :=
  10 * (P.s : ℝ)^3 * f ^ 5 / P.σ.a

private lemma ordinary (k : Fin P.s) (g : Mask P) (t : ℤ) :
    Good C.W
      (fun j : Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val)) (matrix t)
      (price m ν t) (leak P f) :=
  (fits hf hc).good C.W C.strong k g t

private lemma size : 0 < m ∧ 0 < ν ∧ (m : ℝ) ≤ exp (3 * P.X) := by
  scl unfold [Count] only [scale_bounds P, hf.1, hc, C.q_pos]

private lemma card : Fintype.card (Slot m ν) ≤ C.q ^ 2 := by
  simp only [Slot, Fintype.card_prod, Fintype.card_fin]
  scl unfold [Count] only [scale_bounds P, hf.1, hc, C.huge]

private lemma price_bound (t : ℤ) {D : ℝ} (h : 100 * P.X ≤ D) (ht : |(t : ℝ)| ≤ exp D) :
    price m ν t ≤ 1000 / f ^ 5 * C.q * D := by
  have hD : 0 < D := by scl only [scale_bounds P, h]
  have : log (2 + m + |(t : ℝ)|) ≤ 2 * D := by
    scl only [scale_bounds P, h, ht, (size hf hc).2.2]
  scl unfold [price, Count] only [(exp_pos _).trans_le hf.1, hc, this, C.q_pos, hD]

private lemma star_price (t : ℤ) (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    price m ν t ≤ f ^ 4 * C.rate P.star := by
  refine (price_bound hf hc t ?size ht).trans ?_
  case size => scl only [scale_bounds P, hf.1]
  scl unfold [InterpolationScale] only [scale_bounds P, hf, C.q_pos, C.star_rate]

omit hc in
private lemma leak_le : leak P f ≤ f ^ 4 / 2 := by
  scl unfold [leak, Scale.a] only [scale_bounds P, (exp_pos _).trans_le hf.1, hf.2]

private lemma large {i : Label P} (hi : i ≠ P.star) :
    m ≤ P.prime i := by
  scl unfold [span] only [scale_bounds P, prime_bounds P hi, (size hf hc).2.2]

private lemma helper_price {i : Label P} (hi : i ≠ P.star)
    (t : ℤ) (ht : |(t : ℝ)| ≤ exp (span P 360)) :
    price m ν t + (log m + log ν + P.prec C.T * log (P.prime i)) ≤ f ^ 4 * C.rate i := by
  have : price m ν t ≤ span P 350 * C.q := by
    refine (price_bound hf hc t ?size ht).trans ?_
    case size => scl unfold [span] only [scale_bounds P]
    scl unfold [span] only [scale_bounds P, hf.1, C.q_pos]
  have logs : log m + log ν ≤ span P 350 * C.q := by
    have card' := card hf hc
    simp only [Slot, Fintype.card_prod, Fintype.card_fin] at card'
    scl unfold [span] only [scale_bounds P, card', size hf hc, C.q_pos]
  have p : P.prec C.T * log (P.prime i) ≤ span P 350 * C.q := by
    scl unfold [span] only [scale_bounds P, C.precision_hi, (prime_bounds P hi).2.2, C.q_pos]
  refine (add_le_add this (add_le_add logs p)).trans ?_
  scl unfold [span] only [scale_bounds P, C.rate_lo i, hf.1, C.q_pos]

private def ratio (P : ProbeParameters) := (8 * (P.s : ℝ)^2 / P.σ.a)^(P.s^3 : ℕ)

private lemma helper_leak :
    leak P f + ratio P * P.prec C.T / ν ≤ f ^ 4 := by
  have dim : 0 < ratio P ∧ ratio P ≤ exp P.X := by
    scl unfold [ratio, Scale.a] only [scale_bounds P]
  have excess : ratio P * P.prec C.T / ν ≤ f ^ 4 / 2 := by
    scl only [scale_bounds P, dim, hf.1, hc.2.2.1, C.precision_hi, C.q_pos]
  exact (add_le_add (leak_le hf) excess).trans (add_halves _).le

omit hf hc

/-- A sampling pattern exists for every admissible interpolation parameter. -/
public theorem exists_samplingPattern (C : Setup P) (hf : InterpolationScale P f) :
    Nonempty (SamplingPattern C f) := by
  obtain ⟨m, ν, hc⟩ := counts C hf
  obtain ⟨hm, hν, small⟩ := size hf hc
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero ν := ⟨hν.ne'⟩
  refine ⟨{
    J := Slot m ν
    card := card hf hc
    node := fun j => j.1.val
    small := fun j => by
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans small
    mat := matrix
    star := fun k g t ht => (ordinary hf hc k g t).mono (star_price hf hc t ht)
      ((leak_le hf).trans (half_le_self (pow_nonneg ((exp_pos _).trans_le hf.1).le 4)))
    helper := ?_
  }⟩
  intro i hi k g t₀ t R₀ ht hd target
  obtain ⟨R, good, cong⟩ := Precision.correct hm hν C.precision_lo
    (P.prime_prime i hi) (large hf hc hi) (D := ratio P) (fun p _ => (C.strong p).dim)
    (fun j => g * simple k (t + j.val)) (ordinary hf hc k g t) hd target
  exact ⟨R, good.mono (helper_price hf hc hi t ht) (helper_leak hf hc), cong⟩

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
