module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

@[expose] public section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime scale. -/
def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100

/-- The fundamental band `L` and its trimmed core. -/
structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength

/-- The band of dilations `H`. The constant `c` is a fixed positive real. -/
structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1

/-- Prime excess persists throughout `H` for the given weight. -/
def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w

/-- Parameters held fixed in asymptotics, apart from field data and `q`. -/
structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c

/-- Regular data at one scale, without field data. -/
structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H

namespace Scale

/-- Asymptotic filter: `b` hence `m` and `X` tending to infinity.
Nontriviality need not be assumed; the prime excess lemma produces frequent excess at its
chosen parameters. -/
def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- Prime scale. -/
def X : ℝ := Xval s.b s.m

lemma X_eq : s.X = (s.m : ℝ)^2 * (s.b : ℝ)^100 := rfl

lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge

lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)

lemma X_pos : 0 < s.X := by
  rw [s.X_eq]
  have := s.b_pos
  have := s.m_pos
  positivity

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b

lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m

lemma tendsto_X : Tendsto X (large q P) atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_m_real).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_b_real)

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
