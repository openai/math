module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAndSupportConstructions
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Dial
public import OAI.Analysis.Harmonic.SolidHarmonic.Moments
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open HarmonicTransfer Slot Ports

section
variable [p₀ : Params]

/-- Cavity-centered coordinate in units of nominal cavity radius. -/
def position (t : 𝓡) (x : AsymptoticVector3) := rStar⁻¹ • (x - center t)

/-- Standard cylinder sample, in position coordinates. -/
def sample (θ h : ℝ) : AsymptoticVector3 :=
  ![fixed (Real.cos θ), fixed (Real.sin θ), fixed h]

omit p₀ in
theorem norm_sample (θ z : ℝ) : ‖sample θ z‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_) ?_
  · intro i
    fin_cases i <;> exact norm_fixed_le _
  rcases ne_or_eq (Real.sin θ) 0 with h | h
  · exact (norm_fixed h).symm.trans_le (norm_le_pi_norm (sample θ z) 1)
  have hc : Real.cos θ ≠ 0 := fun hz => by simpa [h, hz] using Real.sin_sq_add_cos_sq θ
  exact (norm_fixed hc).symm.trans_le (norm_le_pi_norm (sample θ z) 0)

/-- Desired singular test moment to yield cavity emission b after Leray
(via `Harmonic.SolidHarmonic.HarmMomentTheory.cin_form`). -/
def target (b j : Jet) := Nscl ^ 2 * rStar ^ 3 * VJet.cform j b

structure Conditions (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) : Prop extends Prices B I w where
  lower : Real.exp (p₀.B 250) ≤ B
  duration : ∀ t ∈ I, ‖t‖ ≤ 1

/-- Geometry in cavity and collar. -/
structure Stage (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (dotdot : Prop) (Γ : Profile) : Prop
    extends Conditions B I w where
  atlas : Atlas B I w dotdot Γ
  clear : ∀ t ∈ I, ∀ a ∈ box, 1 ≤ ‖position t (Γ (t, a))‖
  hits : ∃ ε < 1, ∀ t ∈ I, ∀ θ h, ∃ a ∈ box,
    ‖position t (Γ (t, a)) - sample θ h‖ ≤ ε

/-- Momentum template lifting an inward port; invisible to regular tests. -/
structure IsCloak (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (dotdot : Prop) (Γ : Profile)
    (C : Jet →ₗ[𝓡] Profile) : Prop where
  priced (b) : Priced B I w dotdot (C b) (bill B * ‖b‖)
  support (b) : ∀ t ∈ I, Function.support (fun x => C b (t, x)) ⊆ tube B⁻¹ Γ t
  mean (b) : ∀ t ∈ I, spaceIntegral (fun x => C b (t, x)) = 0
  regular (b) : ∀ t ∈ I, ∀ h : Jet, spaceIntegral (fun x => regField h x ⬝ᵥ C b (t, x)) = 0
  singular (b) : ∀ t ∈ I, ∀ j,
    spaceIntegral (fun x => singFieldR t j x ⬝ᵥ C b (t, x)) = target b j

/-- Momentum template to detect the regular port at cavity coordinates. -/
structure IsSensor (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (Γ : Profile)
    (L : Jet →L[𝓡] 𝓡) (f : Profile) : Prop where
  priced : Priced B I w False f (bill B)
  support : ∀ t ∈ I, Function.support (fun x => f (t, x)) ⊆ tube B⁻¹ Γ t
  regular : ∀ t ∈ I, ∀ h, spaceIntegral (fun x => regField h x ⬝ᵥ f (t, x)) = L (down t h)
  singular : ∀ t ∈ I, ∀ j : Jet, spaceIntegral (fun x => singFieldR t j x ⬝ᵥ f (t, x)) = 0

/-- Schedule on I with cavity conditions on V. Trigger g active from level 1,
transition from halfway; no monotonicity needed. -/
structure Ramp (B : ℝ) (I V : Set 𝓡) (w : 𝓡 → ℝ) (dotdot : Prop) (Γ : Profile)
    (p : 𝓡 → AsymptoticVector3) (g : 𝓡 → 𝓡) : Prop where
  prices : Prices B I w
  subset : V ⊆ I
  stage : Stage B V w dotdot Γ
  reg_p : RegularOn p I
  reg_g : RegularOn g I
  paid_p : ∀ t ∈ I, Paid dotdot (steps (w t)) 1 p t B
  paid_g : ∀ t ∈ I, Paid dotdot (steps (w t)) 1 g t B
  guard : ∀ t ∈ I, 0 < g t → t ∈ V
  clear : ∀ t ∈ V, 1 ≤ ‖position t (p t)‖

structure IsBump (B : ℝ) (β : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular β
  support : Function.support β ⊆ steps B⁻¹
  jet (x) : JetBound (steps (bill B)⁻¹) β x (bill B)
  relative (x) : JetBound (steps ‖x‖) β x (bill B)
  mass : spaceIntegral β = 1

structure SamplesRegular (q c : AsymptoticVector3)
    (m : AsymptoticVector3 → AsymptoticVector3) : Prop where
  mean : spaceIntegral m = c
  test (h : Jet) : spaceIntegral (fun x => regField h x ⬝ᵥ m x) = regField h q ⬝ᵥ c
  deriv (h : Jet) (v : AsymptoticVector3) :
    spaceIntegral (fun x => dirDerivWithin univ v (regField h) x ⬝ᵥ m x) =
      dirDerivWithin univ v (regField h) q ⬝ᵥ c

structure Silent (t : 𝓡) (m : AsymptoticVector3 → AsymptoticVector3) : Prop where
  test (j : Jet) : spaceIntegral (fun x => singFieldR t j x ⬝ᵥ m x) = 0
  deriv (j : Jet) (v : AsymptoticVector3) : spaceIntegral
    (fun x => dirDerivWithin univ v (singFieldR t j) x ⬝ᵥ m x) = 0

/-- Lift an impulse to a momentum profile travelling with `p`; support, samples,
inward silence after trigger, and explicit bump before halfway. -/
structure IsLift (B : ℝ) (I V : Set 𝓡) (w : 𝓡 → ℝ) (dotdot : Prop) (Γ : Profile)
    (p : 𝓡 → AsymptoticVector3) (g : 𝓡 → 𝓡) (β : AsymptoticVector3 → 𝓡)
      (P : AsymptoticVector3 →ₗ[𝓡] Profile) : Prop where
  bump : IsBump B β
  priced (c) : Priced B I w dotdot (P c) (bill B * ‖c‖)
  support (c) : ∀ t ∈ I, ∀ x, P c (t, x) ≠ 0 →
    ‖x - p t‖ ≤ B⁻¹ ∨ t ∈ V ∧ x ∈ tube B⁻¹ Γ t
  early (c) : ∀ t ∈ I, g t ≤ 1 / 2 → ∀ x, P c (t, x) = β (x - p t) • c
  regular (c) : ∀ t ∈ I, SamplesRegular (p t) c (fun x => P c (t, x))
  singular (c) : ∀ t ∈ I, 1 ≤ g t → Silent t (fun x => P c (t, x))

class MomentAPI : Prop where
  cloak [Scale] [Params] [FarApart] {B I w d Γ} (h : Stage B I w d Γ) :
    ∃ C, IsCloak B I w d Γ C
  sensor [Scale] [Params] [FarApart] {B I w Γ} (h : Stage B I w False Γ)
      (L : Jet →L[𝓡] 𝓡) (hL : ‖L‖ ≤ 1) :
    ∃ f, IsSensor B I w Γ L f
  impulse [Scale] [Params] [FarApart] {B I V w d Γ p g} (h : Ramp B I V w d Γ p g) :
    ∃ β P, IsLift B I V w d Γ p g β P

end

/-!
## Beacon masks

Paper III, RI.h.2.
Here in whichever material coordinates called on. Calibration means
that **negative physical divergence** issues the given port after Leray,
expressed before integration by parts and change of variables.

No plane? use d=0.
-/

/-- Price including actual spatial derivatives. No spatial derivatives in
the directions outside `s` charged at high orders. -/
structure Slow {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {X₀ : ℕ → Type} [Model X X₀]
    (I : Set 𝓡) (w : 𝓡 → ℝ) (s : Set AsymptoticVector3) (Ω : Set AsymptoticVector3) (A : ℝ)
    (f : TX → X) : Prop where
  reg : RegularOn f (I ×ˢ Ω)
  paid : ∀ t ∈ I, ∀ x ∈ Ω, Paid False (steps (w t) ×ˢ s) (1, 0) f (t, x) A
  space : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i,
    Paid False (steps (w t) ×ˢ s) (1, 0) (dirDerivWithin univ (0, asymptoticUnitVec i) f) (t, x) A

def density (Y : Profile) (q : TX) :=
  (jacobianWithin univ (fun z => Y (q.1, z)) q.2).det

variable [Params]

/-- Material assumptions for stress calibration: time regularity of placement `Y`
and density; good proxy placement `Y₀` with joint prices; plane normal `d`;
placement clear; at cylinder hits also plane alignment. -/
structure Patch (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (s : Set AsymptoticVector3)
    (χ : AsymptoticVector3 → 𝓡) (Y Y₀ d : Profile) : Prop extends Conditions B I w where
  tiny : s ⊆ steps (bill B)⁻¹
  zero : 0 ∈ s
  compact : Function.support χ ⊆ steps B
  regular_cut : Regular χ
  jet_cut (x) : JetBound (steps B⁻¹) χ x B
  reg : RegularOn Y (I ×ˢ Function.support χ)
  time : ∀ t ∈ I, ∀ x, χ x ≠ 0 →
    Paid False (steps (w t) ×ˢ {0}) (1, 0) Y (t, x) B
  jac : ∀ t ∈ I, ∀ x, χ x ≠ 0 →
    Paid False (steps (w t) ×ˢ {0}) (1, 0) (density Y) (t, x) B
  lower_density : ∀ t ∈ I, ∀ x, χ x ≠ 0 →
    0 < density Y (t, x) ∧ B⁻¹ ≤ ‖density Y (t, x)‖
  proxy : Slow I w s (Function.support χ) B Y₀
  axis : Slow I w s (Function.support χ) B d
  unit : ∀ t ∈ I, ∀ x, χ x ≠ 0 → d (t, x) = 0 ∨ d (t, x) ⬝ᵥ d (t, x) = 1
  clear : ∀ t ∈ I, ∀ x, χ x ≠ 0 → 1 ≤ ‖position t (Y (t, x))‖
  close : ∃ ε < 1, ∀ t ∈ I, ∀ x, χ x ≠ 0 → ‖Y₀ (t, x) - Y (t, x)‖ ≤ ε * ‖rStar‖
  hits : ∃ ε < 1, ∀ t ∈ I, ∀ θ h, ∃ x, χ x = 1 ∧
    ‖position t (Y₀ (t, x)) - sample θ h‖ ≤ ε ∧
    ‖d (t, x) ⬝ᵥ sample θ 0‖ ≤ ε ∧ ‖d (t, x) 2‖ ≤ ε

/-- Double contraction (Frobenius pairing). -/
def colon : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticMatrix3 →ₗ[𝓡] 𝓡 := by
  refine LinearMap.mk₂ _ (fun A S => (A * Sᵀ).trace) ?_ ?_ ?_ ?_ <;>
    intros <;> simp [mul_add, add_mul]

omit [Params] in
theorem colon_apply (A S : AsymptoticMatrix3) : colon A S = ∑ i, ∑ j, A i j * S i j := rfl

/-- Calibration, including density. -/
structure Calibrated (Y : Profile) (t : 𝓡) (b : Jet)
    (U : AsymptoticVector3 → AsymptoticMatrix3) : Prop where
  space (j : Jet) : Spaceable (fun x =>
    density Y (t, x) * colon (jacobianWithin univ (singFieldR t j) (Y (t, x))) (U x))
  test : ∀ j, spaceIntegral (fun x =>
    density Y (t, x) * colon (jacobianWithin univ (singFieldR t j) (Y (t, x))) (U x)) = target b j

/-- Material stress profile for beacon action (to be used through pushforward). -/
structure Mask (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (s : Set AsymptoticVector3)
    (χ : AsymptoticVector3 → 𝓡) (Y d : Profile) (b : Jet) (U : TX → AsymptoticMatrix3) : Prop where
  slow : Slow I w s univ (bill B) U
  support : ∀ t ∈ I, ∀ x, U (t, x) ≠ 0 → 3 / 4 ≤ χ x
  symm : ∀ t ∈ I, ∀ x, (U (t, x)).IsSymm
  trace : ∀ t ∈ I, ∀ x, (U (t, x)).trace = 0
  plane : ∀ t ∈ I, ∀ x, U (t, x) *ᵥ d (t, x) = 0
  calibrated : ∀ t ∈ I, Calibrated Y t b (fun x => U (t, x))

class BeaconAPI : Prop where
  mask [Scale] [Params] [FarApart] {B I w s χ Y Y₀ d} (hp : Patch B I w s χ Y Y₀ d)
      (b : Jet) (hb : ‖b‖ ≤ 1) :
    ∃ U, Mask B I w s χ Y d b U

theorem Calibrated.smul {Y t b U} (h : Calibrated Y t b U) (a : 𝓡) :
    Calibrated Y t (a • b) (fun x => a • U x) where
  space j := by
    simp only [map_smul, mul_smul_comm]
    exact (h.space j).smul_left (.const _)
  test j := by
    simp only [target, map_smul, mul_smul_comm]
    rw [spaceIntegral_smul (h.space j), h.test]
    rfl

theorem Calibrated.sum {Y t} {ι : Type*} {s : Finset ι}
    {b : ι → Jet} {U : ι → AsymptoticVector3 → AsymptoticMatrix3}
    (h : ∀ i ∈ s, Calibrated Y t (b i) (U i)) :
    Calibrated Y t (∑ i ∈ s, b i) (fun x => ∑ i ∈ s, U i x) where
  space j := by
    simp only [map_sum, Finset.mul_sum]
    exact Spaceable.sum fun i hi => (h i hi).space j
  test j := by
    simp only [target, map_sum, Finset.mul_sum]
    rw [spaceIntegral_sum (fun i hi => (h i hi).space j)]
    exact Finset.sum_congr rfl fun i hi => (h i hi).test j

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
