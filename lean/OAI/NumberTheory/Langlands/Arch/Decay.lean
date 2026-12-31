module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.Parabolic
public import OAI.NumberTheory.Langlands.MGL.Ratios

/-!
# A Whittaker decay predicate

We measure decay in upper-triangular Iwasawa coordinates. Our predicate `Decay b`
encodes growth no worse than weight exponent b on top of the square-root modulus
(up to arbitrarily small powers), with arbitrary decay when any simple ratio is large.
This is useful for proving absolute convergence of zeta integrals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Whittaker-type decay at exponent b. Typically b nonnegative. -/
def Decay (b : ℝ) {E : Type*} [Norm E] (F : MGL n K → E) : Prop :=
  ∀ b' > b, ∀ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K),
    ‖F (u.1 * diag a * k.1)‖ * ratios a ^ J ≤ C * Real.sqrt (borelDelta a) * diagWeight a ^ b'

end OAI.NumberTheory.Langlands.Arch
