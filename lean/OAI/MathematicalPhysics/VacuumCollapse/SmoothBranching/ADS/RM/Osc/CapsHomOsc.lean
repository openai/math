module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Local symbols from ray integrals

Scalar version for the homotopy construction (ADS;
"a retarded gauge with a selfadjoint penalty"). For positive phase on input,
integration along a past half-line leads to a negative phase in the lag.
The leading symbol comes from freezing at lag zero. It can be evaluated as a
boundary value of a damped integral (Abel regularization); averaging over
velocities makes the symbol smooth even for covectors annihilating some of the
velocities.

Conventions: the ray with velocity `u` and lag `t` sees displacement
`-(t, t*u)`. In `chartSymbol` we use lag `t` but chart-coordinate displacement
`-(t/8, t*u)`, so the leading `abel` term uses `adjust` on covectors. No
real-part projection even on real amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory
open Micro Ultra
open scoped FastInstances FastInstances.Normed
open scoped ComplexConjugate ContDiff Topology

/-- Average of the damped resolvent. -/
def resolvent (B : V 3 → ℂ) (ζ : V 4) (δ : ℝ) : ℂ :=
  ∫ u, B u / ((δ : ℂ) + Complex.I * (ζ ⬝ᵥ vecT 1 u : ℝ))

/-- Frozen leading symbol (for ζ ≠ 0). -/
def abel (B : V 3 → ℂ) (ζ : V 4) : ℂ :=
  limUnder (𝓝[>] 0) (resolvent B ζ)

/-- Exact demodulated symbol in chart coordinates. -/
def chartSymbol (A : V 4 × ℝ × V 3 → ℂ) (z : PS 4) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, ∫ u, Complex.exp (-Complex.I *
    (t * (z.2 ⬝ᵥ vecT 8⁻¹ u) : ℝ)) * A (z.1, t, u)

def adjust (ξ : V 4) : V 4 :=
  vecT (8⁻¹ * ξ 0) (space ξ)

/-- Frozen symbol in the same chart coordinates. -/
def frozen (A : V 4 × ℝ × V 3 → ℂ) (z : PS 4) : ℂ :=
  abel (fun u => A (z.1, 0, u)) (adjust z.2)

class API : Prop where
  -- Abel boundary value
  tendsto_abel {B : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0) :
    Tendsto (resolvent B ζ) (𝓝[>] 0) (𝓝 (abel B ζ))
  abel_eq_resolvent {B : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0)
      (hne : ∀ u ∈ tsupport B, ζ ⬝ᵥ vecT 1 u ≠ 0) :
    abel B ζ = resolvent B ζ 0
  abel_phase {B : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0) :
    abel (fun u => Complex.I * (ζ ⬝ᵥ vecT 1 u : ℝ) * B u) ζ = ∫ u, B u
  abel_smul {B : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0)
      {r : ℝ} (hr : 0 < r) :
    abel B (r • ζ) = r⁻¹ • abel B ζ
  abel_zero (ζ : V 4) : abel (fun _ => 0) ζ = 0
  abel_add {B C : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B)
      (hC : ContDiff ℝ ∞ C) (hcC : HasCompactSupport C) (hζ : ζ ≠ 0) :
    abel (fun u => B u + C u) ζ = abel B ζ + abel C ζ
  abel_mul {B : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B)
      (c : ℂ) (hζ : ζ ≠ 0) :
    abel (fun u => c * B u) ζ = c * abel B ζ
  abel_sum {I : Type} {s : Finset I} {b : I → V 3 → ℂ}
      (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hcb : ∀ i ∈ s, HasCompactSupport (b i))
      {ζ : V 4} (hζ : ζ ≠ 0) :
    abel (fun u => ∑ i ∈ s, b i u) ζ = ∑ i ∈ s, abel (b i) ζ
  abel_conj {B : V 3 → ℂ} {ζ : V 4}
      (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0) :
    abel (fun u => conj (B u)) (-ζ) = conj (abel B ζ)

  contDiffAt_abel {B : V 4 × V 3 → ℂ} {s : Set (V 4)}
      (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B (s ×ˢ Set.univ))
      {k : Set (V 3)} (hk : IsCompact k)
      (hsupp : ∀ x ∈ s, Function.support (fun u => B (x, u)) ⊆ k)
      {x ζ : V 4} (hx : x ∈ s) (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V 4 × V 4 => abel (fun u => B (z.1, u)) z.2) (x, ζ)

  -- Exact chart symbol estimates
  contDiff_chartSymbol {A : V 4 × ℝ × V 3 → ℂ}
      (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A) :
    ContDiff ℝ ∞ (chartSymbol A)

  symbolAt_chartSymbol {A : V 4 × ℝ × V 3 → ℂ}
      (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
      (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) :
    SymbolAt Budget.base 1 (-1) (chartSymbol A) x p

  symbolAt_sub_frozen {A : V 4 × ℝ × V 3 → ℂ}
      (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
      (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) (hp : 1 ≲ ‖p‖) :
    SymbolAt Budget.base 1 (-2) (chartSymbol A - frozen A) x p

export API (tendsto_abel abel_eq_resolvent abel_phase abel_smul
  abel_zero abel_add abel_mul abel_sum abel_conj contDiffAt_abel
  contDiff_chartSymbol symbolAt_chartSymbol symbolAt_sub_frozen)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc
