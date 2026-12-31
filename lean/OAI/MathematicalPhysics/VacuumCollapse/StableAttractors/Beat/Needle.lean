module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Weak

/-!
# The weak scanner lemma, statements

`Play` collects the estimates for the resonance step [V] J4.2.
`B` will be a corrected mixed variation. Test by a phase with vertical
(momentum) slope. After demodulation, the transport source is negligible
against these tests at full frequency (`Fades`) and at the mark has a
leading coefficient even when tested at lower frequencies (`Leads`).
See Beat.Scanner for how to deduce `Blank` at resonance.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER Set
open Source (Config)

def Tilted (φ : Z → ℝ) (z : Z) : Prop :=
  ∃ i : Fin 3, pd (Sum.inr i) φ z ≠ 0

/-- A smooth test phase, depending smoothly on an extra parameter,
with nonzero vertical frequency here. -/
structure Spun (φ : ℝ × Z → ℝ) (t : ℝ) (z : Z) : Prop where
  reg : ∀ᶠ a in 𝓝 (t, z), CAt ⊤ φ a
  tilt : Tilted (fun p => φ (t, p)) z

/-- Horizontal WF estimate for fixed field. -/
structure Bright (f : 𝒲 (Z → ℂ)) (z : Z) : Prop where
  valid : WAt f z
  rapid {φ t} : Spun φ t z → ∃ U ∈ 𝓝 z, ∃ V ∈ 𝓝 t,
    ∀ n : ℕ, ∃ (m : ℕ) (C : ℝ), ∀ (a : Z → ℂ), Test U a → ∀ B, CBd m a B →
    ∀ t' ∈ V, ∀ k : ℝ,
      (1 + |k|)^n * ‖cPair f (fun p => a p * chirp k (φ (t', p)))‖ ≤ C * B

/-- A local `δ(Φ)` identity in test pairings, for a fixed field. -/
def Blank (f : 𝒲 (Z → ℂ)) (Φ : Z → ℝ) (z : Z) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ a : Z → ℂ, Test U a →
    (∫ k : ℝ, cPair f (fun p => a p * chirp k (Φ p))) = 0

/-- Vanishing signal against oscillations at carrier frequency. -/
def Fades (K : Scale) (f g : ℋ (𝒲 (Z → ℂ))) (z : Z) : Prop :=
  ∀ φ t, Spun φ t z → ∃ U ∈ 𝓝 z, ∃ V ∈ 𝓝 t,
    ∀ t' : ℋ ℝ, Ev (t' ∈ V) →
    ∀ a : ℋ (Z → ℂ), Ev (Test U a) → Bound K Set.univ 0 0 a →
    K.Negl (
      cPair f (fun p => a p * chirp K.val (φ (t', p))) -
      cPair g (fun p => a p * chirp K.val (φ (t', p))))

/-- Small error in signal against oscillations from zero up to the carrier. -/
def Leads (K : Scale) (f g : ℋ (𝒲 (Z → ℂ))) (z : Z) : Prop :=
  ∀ φ t, Spun φ t z → ∃ U ∈ 𝓝 z, ∃ V ∈ 𝓝 t,
    ∀ t' k : ℋ ℝ, Ev (t' ∈ V) → K.Bd 1 k →
    ∀ a : ℋ (Z → ℂ), Ev (Test U a) → Bound K Set.univ 0 0 a →
    K.Bd (-1/8) (((1 + |k|)^2 : ℝ) •
      (cPair f (fun p => a p * chirp k (φ (t', p))) -
       cPair g (fun p => a p * chirp k (φ (t', p)))))

variable {c : Config} (s : Station c)

/-- Fixed ray derivative. -/
abbrev Dr (φ : Z → ℝ) (z : Z) : ℝ :=
  fderiv ℝ φ z (z.ray s.glass)

/-- Demodulate (ray derivative of B) / iK. -/
def Freq (Φ : Z → ℝ) (k : ℝ) (B : Z → ℂ) (z : Z) : ℂ :=
  (Complex.I * k)⁻¹ * chirp k (-Φ z) * fderiv ℝ B z (z.ray s.glass)

/-- Inputs along an arc: the field B,
and a fixed leading order f for the source in its transport equation.
In forward use, the arc ends at a chosen early time T', from where the
tail assumption takes over. In adjoint use this second end is F. -/
structure Play (r : Trip) (m : Mode) (T' : ℝ) (Φ : Z → ℝ)
    (K : Scale) (δ : ℋ ℝ) (v : ℋ (Cube Dark))
    (B : ℋ (𝒲 (Z → ℂ))) (f : 𝒲 (Z → ℂ)) : Prop where
  valid (t : ℝ) (ht : t ∈ uIcc r.T T') :
    ∀ᶠ U in patches (r.listen s t), Ev (Valid U B)
  far (t : ℝ) (ht : t ∈ uIcc r.T T') :
    Fades K (Freq s Φ K.val B) (fun _ => 0) (r.listen s t)
  bright : Bright f r.z
  near : Leads K (Freq s Φ K.val B) f r.z
  end₁ : Fades K B (fun _ => 0) (r.listen s r.T)
  end₂ : m = .adjoint → Fades K B (fun _ => 0) (r.listen s T')
  end₃ : m = .forward → Fades K B (mixedPhase δ v) (r.listen s T')

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
