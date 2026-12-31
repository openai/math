module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.VectorCalculus.Linear

/-! # Periodic chamber API: strictly parabolic

Use `[IncompressibleFlow.Vorticity.Chamber.ViscousTheory]`. This applies to complex as well as real chambers;
neither drift nor vorticity is required to be solenoidal for wellposedness.

* `regular_of_bound`: continuation for the chamber PDE given an a priori sup bound.
* `solve_vorts`, `solve_impulse`, `solve_passive`: linear equations.
* `gradient_estimate`, `vorts_gradient`: polynomial smoothing estimates not requiring
  high initial norms.

See Paper I (construction of exact chamber fields and packet evolutions),
Paper III (experimental estimates).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber
open RCLike (re)

/-! ## Wellposedness -/

/-- Chamber theory with speed. -/
class SpeedTheory : Prop where
  regular_of_bound_speed {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν σ : ℝ → 𝕜} {H F : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}
      {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hs : BRCOn σ (Icc a b))
      (hH : CxRPer k L H (Icc a b)) (hF : CxRPer k L F (Icc a b)) (hf : SpatiallyPeriodic k L f)
      (B : ℝ)
      (ha : ∀ t ∈ Ico a b, SpeedRegular k L ν σ H F a f t →
        ∀ x, ‖chamberSpeed L ν σ H F a f t x‖ ≤ B) :
    SpeedRegular k L ν σ H F a f b

  eq_chamber_speed {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν σ : ℝ → 𝕜} {H F w : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hs : BRCOn σ (Icc a b))
      (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
      (hw : CxPer 2 L w (Icc a b))
      (he : VorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamberSpeed L ν σ H F a f) (Icc a b)

  mild_regular_of_bound_speed {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν σ : ℝ → 𝕜} {H F : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}
      {k : ℕ} (hk : 2 ≤ k)
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hs : HistOn σ (Icc a b))
      (hH : MeasPer k L H (Icc a b)) (hF : MeasPer k L F (Icc a b)) (hf : SpatiallyPeriodic k L f)
      (B : ℝ)
      (ha : ∀ t ∈ Ico a b, MildSpeedRegular k L ν σ H F a f t →
        ∀ x, ‖chamberSpeed L ν σ H F a f t x‖ ≤ B) :
    MildSpeedRegular k L ν σ H F a f b

  eq_chamber_mild_speed {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν σ : ℝ → 𝕜} {H F w : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hs : HistOn σ (Icc a b))
      (hH : MeasPer 2 L H (Icc a b)) (hF : MeasPer 2 L F (Icc a b))
      (hw : CxPer 2 L w (Icc a b))
      (he : MildVorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamberSpeed L ν σ H F a f) (Icc a b)

export SpeedTheory (regular_of_bound_speed eq_chamber_speed
  mild_regular_of_bound_speed eq_chamber_mild_speed)

section
variable [SpeedTheory] {𝕜 : Type} [RCLike 𝕜] {a b L : ℝ} {ν : ℝ → 𝕜}
  {H F w : ℝ → R3 → V 3 𝕜} {f : R3 → V 3 𝕜}

/-- Classical solution: whole interval from a priori sup bound. -/
theorem regular_of_bound {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
    (hH : CxRPer k L H (Icc a b)) (hF : CxRPer k L F (Icc a b)) (hf : SpatiallyPeriodic k L f)
    (B : ℝ)
    (ha : ∀ t ∈ Ico a b, Regular k L ν H F a f t →
      ∀ x, ‖chamber L ν H F a f t x‖ ≤ B) :
    Regular k L ν H F a f b := by
  simp only [← speedRegular_one, ← chamberSpeed_one] at ha ⊢
  exact regular_of_bound_speed hk hk' hL hab hn (.const 1) hH hF hf B ha

theorem eq_chamber (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
    (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b))
    (he : VorticityEquation ν (induced L H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamber L ν H F a f) (Icc a b) := by
  rw [← inducedSpeed_one] at he
  rw [← chamberSpeed_one]
  exact eq_chamber_speed hL hab hn (.const 1) hH hF hw he hi

/-- Mild solution: whole interval from a priori sup bound. -/
theorem mild_regular_of_bound {k : ℕ} (hk : 2 ≤ k)
    (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
    (hH : MeasPer k L H (Icc a b)) (hF : MeasPer k L F (Icc a b)) (hf : SpatiallyPeriodic k L f)
    (B : ℝ)
    (ha : ∀ t ∈ Ico a b, MildRegular k L ν H F a f t →
      ∀ x, ‖chamber L ν H F a f t x‖ ≤ B) :
    MildRegular k L ν H F a f b := by
  simp only [← mildSpeedRegular_one, ← chamberSpeed_one] at ha ⊢
  exact mild_regular_of_bound_speed hk hL hab hn (.const 1) hH hF hf B ha

theorem eq_chamber_mild (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
    (hH : MeasPer 2 L H (Icc a b)) (hF : MeasPer 2 L F (Icc a b))
    (hw : CxPer 2 L w (Icc a b))
    (he : MildVorticityEquation ν (induced L H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamber L ν H F a f) (Icc a b) := by
  rw [← inducedSpeed_one] at he
  rw [← chamberSpeed_one]
  exact eq_chamber_mild_speed hL hab hn (.const 1) hH hF hw he hi

end

section Linear
-- Same formulation for the three linear equations.
-- Name binders just for reference.

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (P : (ℝ → 𝕜) → (ℝ → R3 → V 3 𝕜) → (ℝ → R3 → E) → (ℝ → R3 → E) → Set ℝ → Prop)
  (sol : ℝ → (ℝ → 𝕜) → (ℝ → R3 → V 3 𝕜) → (ℝ → R3 → E) → ℝ → (R3 → E) → ℝ → R3 → E)

/-- Linear wellposedness, no derivative loss. -/
abbrev SolvesVisc : Prop :=
  ∀ ⦃a b L : ℝ⦄ ⦃ν : ℝ → 𝕜⦄
    ⦃v : ℝ → R3 → V 3 𝕜⦄ ⦃F : ℝ → R3 → E⦄ ⦃f : R3 → E⦄
    ⦃k : ℕ∞ω⦄, 2 ≤ k → k ≤ ∞ →
    0 < L → a ≤ b → Visc ν (Icc a b) →
    CxRPer k L v (Icc a b) → CxRPer k L F (Icc a b) → SpatiallyPeriodic k L f →
  CxPer k L (sol L ν v F a f) (Icc a b) ∧
  P ν v F (sol L ν v F a f) (Icc a b)

/-- Uniqueness. -/
abbrev UniqueVisc : Prop :=
  ∀ ⦃a b L : ℝ⦄ ⦃ν : ℝ → 𝕜⦄
    ⦃v : ℝ → R3 → V 3 𝕜⦄ ⦃F w : ℝ → R3 → E⦄ ⦃f : R3 → E⦄,
    0 < L → a ≤ b → Visc ν (Icc a b) →
    CxRPer 2 L v (Icc a b) → CxRPer 2 L F (Icc a b) →
    CxPer 2 L w (Icc a b) →
    P ν v F w (Icc a b) → w a = f →
  EqOn w (sol L ν v F a f) (Icc a b)

end Linear

/-- Complexification, slice by slice. -/
def complexify (f : R3 → R3) : R3 → C3 := (ofRealVec ℂ) ∘ f

/-- Also linear equations and agreement of complex and real chambers. -/
class ExistCore : Prop extends SpeedTheory where
  vorts_iff_mild {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν : ℝ → 𝕜} {v F w : ℝ → R3 → V 3 𝕜}
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hv : CxRPer 1 L v (Icc a b)) (hF : CxRPer 0 L F (Icc a b))
      (hw : CxPer 2 L w (Icc a b)) :
    VorticityEquation ν v F w (Icc a b) ↔ MildVorticityEquation ν v F w (Icc a b)

  solve_vorts {𝕜 : Type} [RCLike 𝕜] : SolvesVisc (𝕜 := 𝕜) VorticityEquation vorts
  eq_vorts {𝕜 : Type} [RCLike 𝕜] : UniqueVisc (𝕜 := 𝕜) VorticityEquation vorts
  solve_impulse {𝕜 : Type} [RCLike 𝕜] : SolvesVisc (𝕜 := 𝕜) Impulses impulse
  eq_impulse {𝕜 : Type} [RCLike 𝕜] : UniqueVisc (𝕜 := 𝕜) Impulses impulse
  solve_passive {𝕜 : Type} [RCLike 𝕜]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    SolvesVisc (𝕜 := 𝕜) (E := E) Passive passive
  eq_passive {𝕜 : Type} [RCLike 𝕜]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    UniqueVisc (𝕜 := 𝕜) (E := E) Passive passive

  /-- Real chambers may be analyzed over ℂ. -/
  chamber_complex {a b L : ℝ} {ν : ℝ → ℝ} {H F : ℝ → R3 → R3} {f : R3 → R3}
      {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b)) :
    (Regular k L ν H F a f b ↔
      Regular k L (Complex.ofReal ∘ ν) (complexify ∘ H) (complexify ∘ F)
        a (complexify f) b) ∧
    (Regular k L ν H F a f b →
      EqOn (complexify ∘ chamber L ν H F a f)
        (chamber L (Complex.ofReal ∘ ν) (complexify ∘ H) (complexify ∘ F) a (complexify f))
        (Icc a b))

export ExistCore (vorts_iff_mild solve_vorts eq_vorts solve_impulse eq_impulse
  solve_passive eq_passive chamber_complex)

/-! ## Smoothing from rough bounds -/

open scoped Real

class SmoothCore : Prop where
  /-- Crude high norms with polynomial cost. -/
  chamber_high {𝕜 : Type} [RCLike 𝕜] {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℕ, ∀ {a b L : ℝ} {ν : ℝ → 𝕜} {H F w : ℝ → R3 → V 3 𝕜}
    {K : ℝ}, 2 ≤ K →
    0 < L → L ≤ K →
    a ≤ b →
    Visc ν (Icc a b) → (∀ t ∈ Icc a b, K⁻¹ ≤ re (ν t)) →
    MeasPer k L H (Icc a b) → MeasPer k L F (Icc a b) →
    CxPer k L w (Icc a b) →
    MildVorticityEquation ν (induced L H w) F w (Icc a b) →
    bcNorm k (w a) ≤ K →
    (∀ t ∈ Icc a b, bcNorm k (H t) ≤ K) →
    (∀ t ∈ Icc a b, bcNorm k (F t) ≤ K) →
    (∀ t ∈ Icc a b, ∀ x, ‖w t x‖ ≤ K) →
    ∀ t ∈ Icc a b, bcNorm k (w t) ≤ K ^ c

  /-- A first-derivative gain with bounded lower order terms. -/
  gradient_estimate {𝕜 : Type} [RCLike 𝕜]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b L : ℝ} {ν : ℝ → 𝕜}
    {u F : ℝ → R3 → E} {K D A η ε : ℝ},
    1 ≤ K → 1 ≤ D → 0 ≤ A →
    0 < L → a ≤ b →
    Near ν (Icc a b) η ε → η⁻¹ ≤ K →
    CxPer 2 L u (Icc a b) →
    CxRPer 0 L F (Icc a b) →
    HasDtR u (fun t x => ν t • coordLaplacian (u t) x + F t x) (Icc a b) →
    (∀ t ∈ Icc a b, ∀ x, ‖u t x‖ ≤ A) →
    ((∀ t ∈ Ioo a b, ∀ x,
        ‖F t x‖ ≤ D * bcNorm 1 (u t) + K * D^2 * A / √(min 1 (t-a))) →
      (∀ t ∈ Ioc a b, bcNorm 1 (u t) ≤ C * K * D * A / √(min 1 (t-a))) ∧
      (∀ t ∈ Icc a b, ∀ x,
        ‖u t x‖ ≤ (1 + C * ε) * bcNorm 0 (u a) + C * K * D^2 * A * √(t-a))) ∧
    ((∀ t ∈ Ioo a b, ∀ x, ‖F t x‖ ≤ D * bcNorm 1 (u t) + K * D^2 * A) →
      bcNorm 1 (u a) ≤ A →
      ∀ t ∈ Icc a b, bcNorm 1 (u t) ≤ C * K * D * A)

  /-- Applied to an active vorticity w and a passive one p. Also use with p=w. -/
  vorts_gradient {𝕜 : Type} [RCLike 𝕜] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b L : ℝ} {ν : ℝ → 𝕜}
    {H w p : ℝ → R3 → V 3 𝕜} {K A η ε : ℝ},
    1 ≤ K → 0 ≤ A →
    0 < L → L ≤ K → a ≤ b →
    Near ν (Icc a b) η ε → η⁻¹ ≤ K →
    CxRPer 1 L H (Icc a b) →
    CxPer 2 L w (Icc a b) → CxPer 2 L p (Icc a b) →
    VorticityEquation ν (induced L H w) 0 w (Icc a b) →
    VorticityEquation ν (induced L H w) 0 p (Icc a b) →
    (∀ t ∈ Ioo a b, bcNorm 1 (H t) ≤ K) →
    (∀ t ∈ Icc a b, ∀ x, ‖w t x‖ ≤ K) →
    (∀ t ∈ Icc a b, ∀ x, ‖p t x‖ ≤ A) →
    (∀ t ∈ Ioc a b, bcNorm 1 (p t) ≤ C * K^3 * A / √(min 1 (t-a))) ∧
    (bcNorm 1 (w a) ≤ K → bcNorm 1 (p a) ≤ A →
      ∀ t ∈ Icc a b, bcNorm 1 (p t) ≤ C * K^3 * A)

export SmoothCore (chamber_high gradient_estimate vorts_gradient)

/-! ## Preservation -/

class PreserveCore : Prop where
  preserve {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν : ℝ → 𝕜} {v F w : ℝ → R3 → V 3 𝕜}
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hv : CxRPer 2 L v (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
      (hw : CxPer 2 L w (Icc a b)) (he : VorticityEquation ν v F w (Icc a b))
      (hi : coordDivergence (w a) = 0) (hd : ∀ t ∈ Icc a b, coordDivergence (F t) = 0) :
    (∀ t ∈ Icc a b, coordDivergence (w t) = 0) ∧
    ((∀ t ∈ Icc a b, perAvg L (F t) = 0) →
      ∀ t ∈ Icc a b, perAvg L (w t) = perAvg L (w a))

  preserve_mild {𝕜 : Type} [RCLike 𝕜]
      {a b L : ℝ} {ν : ℝ → 𝕜} {v F w : ℝ → R3 → V 3 𝕜}
      (hL : 0 < L) (hab : a ≤ b) (hn : Visc ν (Icc a b))
      (hv : MeasPer 2 L v (Icc a b)) (hF : MeasPer 2 L F (Icc a b))
      (hw : CxPer 2 L w (Icc a b)) (he : MildVorticityEquation ν v F w (Icc a b))
      (hi : coordDivergence (w a) = 0) (hd : ∀ t ∈ Icc a b, coordDivergence (F t) = 0) :
    (∀ t ∈ Icc a b, coordDivergence (w t) = 0) ∧
    ((∀ t ∈ Icc a b, perAvg L (F t) = 0) →
      ∀ t ∈ Icc a b, perAvg L (w t) = perAvg L (w a))

export PreserveCore (preserve preserve_mild)

/-- Strictly parabolic wellposedness, smoothing, structural preservation,
and compatibility of real and complex chambers. -/
class ViscousTheory : Prop extends ExistCore, SmoothCore, PreserveCore

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
