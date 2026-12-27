module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Stream
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Equations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe


@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open Filter FP

def Data.Shows (M : Data) (T : Target) : Prop :=
  M.Displays T.A ∧ M.g = T.g

/-- Number of projective solutions (finite field intended). -/
def Data.count (M : Data) (R : Type) [CommRing R] : ℚ :=
  (Nat.card {x : M.Tuple R // M.Lies x ∧ x ≠ 0} : ℚ) / (Nat.card R - 1 : ℚ)

/-- At almost all primes, raw coordinate really is a point count
(using direct mod p reduction of equations). -/
def PointCounts : Prop :=
  ∀ (T : Target) (M : Data), M.Displays T.A →
    ∀ᶠ p : ℕ in atTop, p.Prime → T.raw p = M.count (ZMod p)

/-- What to do with a token r (unary). Read equations;
provide the p-th Euler factor from (r,p,b) at budget b ≥ p^(order r). -/
structure Decoder where
  equations : ℕ → Data
  order : ℕ → ℕ
  factor : ℕ × ℕ × ℕ → List ℤ
  fast_equations : F equations
  fast_order : F order
  fast_factor : F factor
  positive (r : ℕ) : 0 < order r

namespace Decoder
variable (d : Decoder)

/-- Token outcomes certify success in the mathematical sense; the procedure
needn't certify when these hold. -/
structure Good (T : Target) (r : ℕ) : Prop where
  model : ∃ U : Target, T.A.Isogenous U.A ∧ (d.equations r).Shows U
  euler (p b : ℕ) : p ^ d.order r ≤ b → d.factor (r,p,b) = row (T.P p)

def Settles (token : List ℚ → ℕ) (stream : ℕ → ℚ) (r : ℕ) : Prop :=
  ∀ᶠ n in atTop, token (prefixList stream n) = r

/-- Supplement: tail trace data, as after recovering growing exact lists of traces. -/
def ReadsTrace (T : Target) (stream : ℕ → ℚ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → stream p = T.t p 1

/-- Uniform tokenization from count data, also from trace data.
Stabilizes at a token independent of stream (the cutoff may depend on it). -/
def Stabilization : Prop :=
  ∃ counts traces : List ℚ → ℕ, F counts ∧ F traces ∧
    ∀ T, ∃ r, d.Good T r ∧
      (∀ s, Reads T s → Settles counts s r) ∧
      (∀ s, ReadsTrace T s → Settles traces s r)

/-- Forecasts at a good token attain Probe rates; get arbitrary precision
2⁻ʲ by running to budget max(b,2ʲ) for b sufficiently large. -/
def Preview : Prop :=
  ∀ D : Disk, ∃ peek : ℕ × ℕ → Forecast, F peek ∧
    ∀ T r, d.Good T r →
      Accurate T D (fun b => peek (r,b)) ∧
      ∀ᶠ b in atTop, ∀ j : ℕ, 2^j ≤ b → Within T D ((2:ℝ)^j)⁻¹ (peek (r,b))

end Decoder

/-- One count per prime. A decoder that admits stabilization.
Also any decoder supports uniform preview (automatically accommodating how
resource-intensive factor queries may be). -/
structure FromCounts : Prop where
  models (T : Target) : ∃ M : Data, M.Shows T
  point_counts : PointCounts
  separation : Separation
  sharpness : Sharpness
  stabilization : ∃ d : Decoder, d.Stabilization
  preview (d : Decoder) : d.Preview

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
