module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Trace estimates over ℚ

The fixed-support smooth estimate (`Mild`), the band estimate with spread
(`Concentrates`, including pairing with a BV transform), and `Rate` (band
partition estimate and basic conditions for using the varying-test and
sharp cutoff machinery).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open MeasureTheory
open scoped ContDiff Abelian

namespace Sums

/-- Mean under the law proportional to `‖g‖²` on `I`; use zero for zero mass. -/
def center (g : ℝ → ℂ) (I : Set ℝ) : ℝ :=
  (∫ ξ in I, ξ * ‖g ξ‖ ^ 2) / l2 g (volume.restrict I) ^ 2

/-- Standard deviation under that law. -/
def spread (g : ℝ → ℂ) (I : Set ℝ) : ℝ :=
  √(∫ ξ in I, (ξ - center g I) ^ 2 * ‖g ξ‖ ^ 2) / l2 g (volume.restrict I)

def Concentrates (d : ℕ → ℂ) (α Z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y →
  ∀ I : Set ℝ, Zone Y I →
    let G := F d 0 0 X f
    let β := maxBeta Z
    √(1 + spread G I / H Y β) * l2 G (volume.restrict I)
      ≤ C * X ^ (α - 1/2 + ε) * Y ^ B Z ∧
    (0 ∉ I → ∀ g : ℝ → ℂ, Integrable g → eVariationOn g Set.univ ≤ 1 →
      (∫ ξ in I, ‖G ξ * hat g ξ‖)
        ≤ C * X ^ (α - 1/2 + ε) * Y ^ ((Z - β) / 2))

end Sums

open Sums

/-- Prime coefficients (zero elsewhere). -/
def Run.d {ℓ : Nat.Primes} {Γ E : Type}
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
    {T : Template ℓ Γ E} {F : Frame ℚ} (r : Run F T) : ℕ → ℂ :=
  aggregate F.q r.atPlace

def MatrixGoal (F : Framing) : Prop :=
  ∀ (ℓ : Nat.Primes) (Γ E : Type)
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [Field E] [NumberField E],
    ∀ (T : Template ℓ Γ E) (r : Run (F ℚ) T),
      Mild r.d T.weight ∧
      Concentrates r.d T.weight T.Z ∧
      Rate r.d T.weight 0 0 T.Z

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
