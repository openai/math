module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# Cap kernel estimates

Two general estimates for Fourier kernels on a chart torus.

* `stir`: controlling derivatives of the kernel under deformations.
  We have spatial localization on scale `1 / (k * a)` for an
  aperture `a`, rather than the usual `1 / k`. A useful class of
  deformations are those for which the phase can be preserved
  by a linear change of variables, up to an error quadratic in
  spatial displacement, with symbol bounds after the change.
  See ADS Xflat.5 (also Y setup on bandwidth).
* `axial`: cap kernel bounds, as in ADS Xray on the one-ray
  estimate. Here we put no angular dyads in the result or its
  assumptions; decay with exponent 3 reflects the three transverse
  dimensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro Matrix
open scoped Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {E F : Type}

abbrev CapJet [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Budget) (B : Hy ℝ) (f : Hy (E → F)) :=
  SmoothJetAt b B f 0

def vibrate [NormedAddCommGroup F] [NormedSpace ℂ F]
    (d : V 4) (A : V 4 → F) : F :=
  ∑' l, osc l d • A (freq l)

/-- Distance to an axis (using sup norm after Euclidean projection). -/
def axisGap (ξ π : V 4) : ℝ :=
  ‖ξ - ((ξ ⬝ᵥ π) / (π ⬝ᵥ π)) • π‖

structure CapScales (k a : Hy ℝ) : Prop where
  k_pos : Ev (0 < k)
  a_pos : Ev (0 < a)
  a_le : Ev (a ≤ 1)
  wide : 1 ≲ k * a ^ 2

/-- A deformation of displacement priced after a corresponding
linear deformation of frequency. -/
structure Tight [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (k : Hy ℝ) (L : Hy (E → Mat 4 4)) (d : Hy (E → V 4)) : Prop where
  small : Ev (‖d 0‖ ≤ 0.9)
  starts : Ev (L 0 = 1)
  linear : CapJet b 1 L
  residual : CapJet b (k⁻¹ + ‖d 0‖ ^ 2) (fun v => (L v)ᵀ *ᵥ d v - d 0)

def PackedFreq [TopologicalSpace E] [Zero E] [Zero F]
    (k : Hy ℝ) (A : Hy (E → V 4 → F)) : Prop :=
  ∃ C : ℝ, Ev (∀ᶠ v in 𝓝 0, ∀ ξ : V 4, C * k < ‖ξ‖ → A v ξ = 0)

class StirAPI : Prop where
  stir {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    {b : Budget} {k a B : Hy ℝ} {A : Hy (E → V 4 → F)}
    {L : Hy (E → Mat 4 4)} {d : Hy (E → V 4)}
    (h : CapScales k a) (hd : Tight b k L d) (hs : PackedFreq k A)
    (ha : ∀ ξ : Hy (V 4), ‖ξ‖ ≲ k →
      CapJet b B (fun w : E × V 4 => A w.1 (L w.1 *ᵥ (ξ + (k * a) • w.2))))
    (N : ℕ) :
    CapJet b (B * k ^ 4 / (1 + k * a * ‖d 0‖) ^ N) (fun v => vibrate (d v) (A v))

  axial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
    {b : Budget} {k a B : Hy ℝ} {A : Hy (V 4 → F)} {π d : Hy (V 4)} {t : ℕ}
    (h : CapScales k a) (hd : Ev (‖d‖ ≤ 0.9)) (hp : ‖π‖ ≐ 1) (ht : t ≤ 3)
    (hs : ∃ C : ℝ, Ev (∀ ξ : V 4, C * k < ‖ξ‖ → A ξ = 0))
    (ha : ∀ ξ : Hy (V 4), ‖ξ‖ ≲ k →
      let g : Hy ℝ := a + axisGap (k⁻¹ • ξ) π
      CapJet b (B / g ^ t) (fun w : ℝ × V 4 => A (ξ + (k * w.1) • π + (k * g) • w.2)))
    (N : ℕ) :
    ‖vibrate d A‖ ≲[b]
      B * k ^ 4 * Real.log (2 + k) ^ 3 /
        ((1 + k * ‖d‖) ^ (3 - t) * (1 + k * a * ‖d‖ + k * |π ⬝ᵥ d|) ^ N)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
