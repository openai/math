module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.API

/-!
# Direct radiation probes for steering

Interface combining SB Ab1.3 style packets on E and a first-horizon
probe on I. Both have polynomial angular dependence and realize
`Layer.Profile` stimuli by actual launched radiation. The I probe
uses a new energy band; the E probe can use an existing band.

* E output: direct launch `Fd` (signed root perturbation), quiet
  through first horizon, layer at second horizon.
* I output: a pair of brightness perturbations, one isotropic in
  the lab and one signed with the prescribed first layer. They have
  a joint smooth square-root lift; this lets the new probe be used
  in nonlinear positive-brightness families. Support separated by
  energy and inside the `Linear.ProbeArea`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Cyl Render Damping Linear Steer.Layer

/-- Energy label read at launch. -/
def energy (S : Stage) (x v : V 3) : ℝ :=
  S.labelExtend (fun _ _ e => e) x (dir v)

def Lift (k : ℕ) (S : ℝ → Stage) (p₀ t : ℝ) (D0 D1 : ℝ → Launch) : Prop :=
  ∃ ψ : ℝ × ℝ → Launch,
    ∀ᶠ p in 𝓝 p₀, ∀ r : ℝ, |r| < 1 →
      PhaseAt 1 k ψ (p, r) ∧
      ψ (p, r)^2 = D0 p + r • D1 p ∧
      ∀ x v, ψ (p, r) x v ≠ 0 → ProbeArea (S p) x v ∧
        energy (S p) x v ∈ Icc (t^10) (2*t^10)

structure Packed (k : ℕ) (S : ℝ → Stage) : Prop where
  quiet : ∀ p x v, ProbeArea (S p) x v → (S p).launch x v = 0
  e (p₀ : ℝ) (m : ℕ) (A b) : Target m A b →
    ∃ C ≥ (1 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ Fd, Input k S p₀ m Fd 0 ∧
        (∀ᶠ p in 𝓝 p₀, EarlyI (S p) (direct (S p) (Fd p) 0) (S p).c 0) ∧
        EarlyE (S p₀) (direct (S p₀) (Fd p₀) 0) (t^19) (t^100) ∧
        Profile 1 0 t C A b (fieldE (S p₀) (direct (S p₀) (Fd p₀) 0))
  i (p₀ : ℝ) (m : ℕ) (A b) : Target m A b →
    ∃ C ≥ (1 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ D0 D1, Input k S p₀ 0 0 D0 ∧ Input k S p₀ m 0 D1 ∧
        Lift k S p₀ t D0 D1 ∧
        EarlyI (S p₀) (direct (S p₀) 0 (D1 p₀)) ((S p₀).c-t^19) (t^100) ∧
        Profile (-1) (S p₀).c t C A b (fieldI (S p₀) (direct (S p₀) 0 (D1 p₀)))

class Theory : Prop where
  make (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ ε₀ > (0 : ℝ),
    ∀ ε ∈ Ioc 0 ε₀, ∀ δ (W : Stage.Show δ ε n),
      (∀ p, (W.stage p 0).Matched ∧ Gentle n (W.stage p 0).g) →
      Packed k (fun p => W.stage p 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe
