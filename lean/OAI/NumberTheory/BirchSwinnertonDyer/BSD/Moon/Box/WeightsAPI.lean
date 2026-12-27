module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Proof

/-! Frobenius weights for compact pushforward. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {k : Type} [Field k] [Finite k]
variable {X : Land} {f : X ⟶ spec k}
variable {p : Nat.Primes} [Algebra ℚ_[p] ℂ]

/-- Upper bound of weight w+i from a pointwise trace bound of weight w. -/
theorem roots_norm_le (v : (spec k).Inv p) (hf : Compact f)
    {A : Box X} (hA : Adic p A) (hs : A.Single 0)
    (hd : ∀ x, Divisible (A.stalk x).H)
    {w : ℤ} {C : ℝ}
    (h : ∀ {L : Type} [Field L] [Finite L] (z : spec L ⟶ X),
      ‖algebraMap ℚ_[p] ℂ (chi p (𝟙 (pull z A)))‖ ^ 2 ≤
        C * (Nat.card L : ℝ)^w)
    (x : (spec k).Pt) (i : ℤ) (z : ℂ)
    (hz : z ∈ roots p x (K! f A) i) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w+i) := by
  exact Weights.upper_roots v hf hA hs hd h x i z hz

/-- Purity for smooth proper. -/
theorem roots_norm_smooth (v : (spec k).Inv p) (hf : SM f) (hp : Proper f)
    (x : (spec k).Pt) (i : ℤ) (z : ℂ)
    (hz : z ∈ roots p x (K! f (U p X)) i) :
    ‖z‖ ^ 2 = (Nat.card k : ℝ) ^ i := by
  exact Weights.pure_roots v hf hp x i z hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
