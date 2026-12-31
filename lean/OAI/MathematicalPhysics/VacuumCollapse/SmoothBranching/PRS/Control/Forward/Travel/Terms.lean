module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Algebra

/-!
# Packet terms

Common hypotheses and conclusions for the traveling correction (PRS III.G.4).
These express pointwise costs with an amplitude (L² envelope),
or costs required everywhere in geometric optics regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "M4" => Mat 4 4

def Fine (W : Scale) (s : Hy ℝ) : Prop :=
  Ev (0 < s) ∧ s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s^100

variable {W : Scale} {s : Hy ℝ}

lemma Fine.info (a : Fine W s) :
    Ev (0 < s ∧ 0 < W.a ∧ 0 < W.K ∧ 0 < h W ∧ (h W)^2 = W.a^7 ∧ W.a^4 = W.K⁻¹) ∧
    s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s^100 := by
  refine ⟨?_, a.2⟩
  filter_upwards [a.1, W.a_pos, W.K_pos, W.a_pow] with _ b c d e
  unfold h
  exact ⟨b,c,d,by positivity, by rw [mul_pow, Real.sq_sqrt c.le]; ring, e⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise estimates for the field w at the source. -/
structure Level (W : Scale) (s ρ : Hy ℝ) (g : Hy M4) (x : Hy X)
    (u : Hy (X → E)) (M : Hy ℝ) : Prop where
  val : ‖u x‖ ≲[W.sub] M
  lo : ρ * ‖u x‖ ≲[W.sub] M * s^8
  d : ρ * ‖grad u x‖ ≲[W.sub] M
  rough : h W * ρ * ‖hess u x‖ ≲[W.sub] M
  wave : ρ^2 * ‖boxJet g (hess u x)‖ ≲[W.sub] M

open scoped Real

variable {I : Type} [Fintype I]

section
variable [UIdx]

def wavJet (W : Scale) (ρ : ℝ) (v : X → I → ℝ) (x : X) :=
  (ρ / W.a) • scaleJ W.K⁻¹ (j2 v x)

def interaction (W : Scale) (ρ : ℝ) (H : X → LC I ℝ) (v : X → I → ℝ) (x : X) :=
  ρ • (H x).resid (wavJet W ρ v x)

def pulse (W : Scale) (φ : X → ℝ) (A : X → (I → ℝ) × (I → ℝ)) (x : X) :=
  wavelet (A x) (W.K * φ x)

def beat (W : Scale) (φ : X → ℝ) (A : X → (I → ℝ) × (I → ℝ)) (x : X) :=
  wavelet (A x) (W.K * φ x + π/2)

def icon (W : Scale) (φ : X → ℝ) (A : X → (I → ℝ) × (I → ℝ)) (x : X) :=
  carrier (grad φ x) (A x) (W.K * φ x + π/2)

end

/-- Packet cancellation hypotheses where geometrical optics applies, with size
estimated at radius ρ. -/
structure Boat (W : Scale) (ρ : Hy ℝ) (Q H : Hy (X → LC I ℝ)) (φ : Hy (X → ℝ))
    (A : Hy (X → (I → ℝ) × (I → ℝ))) (x : Hy X) : Prop where
  wave : ‖wc Q (beat W φ A) x‖ ≲[W.sub] W.K / ρ^2 * (W.a^2 + 1 / (W.K*ρ))
  collinear : ‖(H x).resid (icon W φ A x)‖ ≲[W.sub] (W.a^2 + 1 / (W.K*ρ)) / ρ^2

structure Wind (W : Scale) (ρ : Hy ℝ) (φ : Hy (X → ℝ))
    (A : Hy (X → (I → ℝ) × (I → ℝ))) (x : Hy X) : Prop where
  cd : Ev (ContDiffAt ℝ 2 (beat W φ A) x)
  val : ‖icon W φ A x‖ ≲[W.sub] 1 / ρ
  pulse : ‖pulse W φ A x‖ ≲[W.sub] 1 / ρ
  slow : ‖scaleJ W.K⁻¹ (j2 (beat W φ A) x) - icon W φ A x‖ ≲[W.sub] 1 / (W.K * ρ^2)

/-- Wave and jet targets. -/
structure Gain (W : Scale) (s ρ : Hy ℝ) (Q : Hy (X → LC I ℝ))
    (F : Hy (I → ℝ)) (v : Hy (X → I → ℝ)) (x : Hy X) (M : Hy ℝ) : Prop where
  wave : ρ^2 * ‖wc Q v x + F‖ ≲[W.sub] M * s / W.a
  jet : ‖wavJet W ρ v x‖ ≲[W.sub] M * s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel
