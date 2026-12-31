module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchSTFT

/-!
# Pair moment symbol and oscillator expectation

This is the symbol of ADS qquartic (optical action), before quantizing either leg.
We pair the second leg with graviton oscillator states to give a classical
observable on the first twistor.
The singularities in this pairing are integrable; we also provide quantitative
cutoff control, to allow passing to variable states in the Price field.

* `symbol Z W`: kernel F of the cross-moments; uses their moduli as radii
  (the manuscript arguments are the squared radii).
* `symbolCut`: same, with radial plane cutoff. Both real.
* `expect`: partial pairing with Wigner.
* `SymbolAPI`: integrability, symmetries, cutoff errors.
  The weight power 12 suffices for integrability in phase space
  (dimension eight).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate Real

def symbolCut (T : ℝ) (Z W : Tw) : ℝ :=
  Pack.Bessel.fCut T ‖crossX Z W‖ ‖crossY Z W‖

/-- Wigner expectation; conjugate-linear second. -/
def expect (Z : Tw) (x y : GravOsc) : ℂ :=
  ∫ W, wigner x y W * (symbol Z W : ℂ)

def expectCut (T : ℝ) (Z : Tw) (x y : GravOsc) : ℂ :=
  ∫ W, wigner x y W * (symbolCut T Z W : ℂ)

class SymbolAPI : Prop where
  continuous_crossX : Continuous (Function.uncurry crossX)
  continuous_crossY : Continuous (Function.uncurry crossY)
  measurable_symbol : Measurable (Function.uncurry symbol)
  continuousAt_symbol {Z W : Tw} (h : crossX Z W ≠ 0) (h' : crossY Z W ≠ 0) :
    ContinuousAt (Function.uncurry symbol) (Z, W)

  symbol_comm (Z W : Tw) : symbol Z W = symbol W Z
  symbol_smul (c : ℝ) (Z W : Tw) : symbol (c • Z) W = c^2 * symbol Z W
  symbol_phase (s : ℝ) (Z W : Tw) : symbol (rtPhase s Z) W = symbol Z W
  symbol_flip (Z W : Tw) : symbol (rtFlip Z) W = symbol Z W

  integrable_symbol (Z : Tw) : Integrable (fun W => symbol Z W / (1 + ‖W‖)^12)
  integrable_symbolCut {T : ℝ} (hT : 0 < T) (Z : Tw) :
    Integrable (fun W => symbolCut T Z W / (1 + ‖W‖)^12)
  integral_symbol_bound :
    ∃ C : ℝ, ∀ Z, (∫ W, |symbol Z W| / (1 + ‖W‖)^12) ≤ C * ‖Z‖^2
  integral_symbol_error :
    ∃ C : ℝ, ∀ T, 0 < T → ∀ Z,
      (∫ W, |symbol Z W - symbolCut T Z W| / (1 + ‖W‖)^12) ≤
        C * (1 + ‖Z‖^2) / √T

  integrable_expect (Z : Tw) {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) :
    Integrable (fun W => wigner x y W * (symbol Z W : ℂ))
  integrable_expectCut {T : ℝ} (hT : 0 < T) (Z : Tw)
      {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) :
    Integrable (fun W => wigner x y W * (symbolCut T Z W : ℂ))

  expect_bound :
    ∃ C : ℝ, ∀ Z x y, Rapid x → Rapid y →
      ‖expect Z x y‖ ≤ C * ‖Z‖^2 * spn 12 (wigner x y)
  expect_error :
    ∃ C : ℝ, ∀ T, 0 < T → ∀ Z x y, Rapid x → Rapid y →
      ‖expect Z x y - expectCut T Z x y‖ ≤
        C * (1 + ‖Z‖^2) * spn 12 (wigner x y) / √T

  expect_add (Z : Tw) {x x' y : GravOsc} (hx : Rapid x) (hx' : Rapid x') (hy : Rapid y) :
    expect Z (x + x') y = expect Z x y + expect Z x' y
  expect_smul (Z : Tw) {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) (c : ℂ) :
    expect Z (c • x) y = c * expect Z x y
  expect_conj (Z : Tw) {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) :
    conj (expect Z x y) = expect Z y x

  /-- Horizon symbol and momentum marginal. -/
  integrable_horizon (ξ : V 4) :
    Integrable (fun z => symbol (0, ξ) (z, 0) / (1 + ‖z‖)^12)
  integrable_horizon_mul (ξ : V 4) {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) :
    Integrable (fun z => conj (y z) * x z * (symbol (0, ξ) (z, 0) : ℂ))
  horizon (ξ : V 4) {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) :
    expect (0, ξ) x y = ∫ z, conj (y z) * x z * (symbol (0, ξ) (z, 0) : ℂ)

export SymbolAPI
  (continuous_crossX continuous_crossY measurable_symbol continuousAt_symbol
   symbol_comm symbol_smul symbol_phase symbol_flip
   integrable_symbol integrable_symbolCut integral_symbol_bound integral_symbol_error
   integrable_expect integrable_expectCut expect_bound expect_error
   expect_add expect_smul expect_conj
   integrable_horizon integrable_horizon_mul horizon)

variable [SymbolAPI]

theorem symbol_zero (W : Tw) : symbol 0 W = 0 := by
  simpa using symbol_smul 0 0 W

theorem expect_phase (s : ℝ) (Z : Tw) (x y : GravOsc) :
    expect (rtPhase s Z) x y = expect Z x y := by
  simp only [expect, symbol_phase]

theorem expect_flip (Z : Tw) (x y : GravOsc) : expect (rtFlip Z) x y = expect Z x y := by
  simp only [expect, symbol_flip]

theorem expect_hom (c : ℝ) (Z : Tw) (x y : GravOsc) :
    expect (c • Z) x y = (c : ℂ)^2 * expect Z x y := by
  rw [expect, expect, ← integral_const_mul]
  simp only [symbol_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm ..)

theorem expect_add_right (Z : Tw) {x y y' : GravOsc} (hx : Rapid x)
    (hy : Rapid y) (hy' : Rapid y') :
    expect Z x (y + y') = expect Z x y + expect Z x y' := by
  rw [← expect_conj Z (hy.add hy') hx, expect_add Z hy hy' hx, map_add,
    expect_conj Z hy hx, expect_conj Z hy' hx]

theorem expect_smul_right (Z : Tw) {x y : GravOsc} (hx : Rapid x) (hy : Rapid y) (c : ℂ) :
    expect Z x (c • y) = conj c * expect Z x y := by
  rw [← expect_conj Z (hy.smul c) hx, expect_smul Z hy hx, map_mul, expect_conj Z hy hx]

theorem expect_re (Z : Tw) {x : GravOsc} (hx : Rapid x) :
    ((expect Z x x).re : ℂ) = expect Z x x :=
  Complex.conj_eq_iff_re.mp (expect_conj Z hx hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay
