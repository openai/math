module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs

/-!
# Supported symmetric divergence inversion

Interfaces for the PRS exact correction arguments. In place of launch
constraint matching (see PRS III.F and III.I) we pass stress exchanges
between chambers across their conic overlap. We must right-invert the
divergence **without leaving the overlap**, gaining a derivative at
several Sobolev levels, with polynomial estimates. Also a variant
supported in a spacetime annulus, for localized gluing.

All unknowns are normalized as in `Render.Gravity`: stress density
times radius squared, its divergence times radius cubed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Cyl Render Micro
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Latitude strip between the two chamber walls. -/
def seam : Set (V 4) := ofI '' {z | rad (sp z) ∈ Icc (0.125 ^ 2 / 0.13) 0.13}
def seamU : Set (V 4) := ofI '' {z | rad (sp z) ∈ Ioo (0.125 ^ 2 / 0.13) 0.13}

def band (a b : ℝ) : Set (V 4) := {x | rad x ∈ Icc a b}
def bandU (a b : ℝ) : Set (V 4) := {x | rad x ∈ Ioo a b}

def Witness (g : Tensor) (U : Set (V 4)) : Prop :=
  ∃ x r, 0 < r ∧ Metric.ball x r ⊆ U ∧ Coord.NoKilling (met g) (Metric.ball x r)

/-- A Killing witness at every dyadic scale. -/
def SeamWitness (g : Tensor) : Prop :=
  ∀ j : ℤ, Witness (scroll j g) (seamU ∩ bandU (1 / 128) (3 / 16))

/-- The connection matrix (scaled Christoffels). -/
def gamma (g : Tensor) : V 4 → Mat 4 10 :=
  puncture fun x => EAlg.chr (rj1 g x)

structure Inverse (S : Set (V 4)) (g : Tensor) (s : ℕ)
    (B : VField →ₗ[ℝ] Tensor) (C : ℝ) : Prop where
  solves {t : ℕ} : 5 ≤ t → t ≤ s → ∀ {f : VField} {r},
    Function.support f ⊆ S → LocBall (sob t) f r →
    Function.support (B f) ⊆ S ∧ LocBall (sob (t + 1)) (B f) (C * r) ∧
      divert g (B f) = f

/-- A low-order radius of validity and operator cost for a set of reference
metrics. A perturbation's high derivatives may be large; they enter only
polynomially. Closeness is tested at low order in the overlap only. -/
def Clearance (K : Set Tensor) (s : ℕ) (ε C : ℝ) : Prop :=
  ∀ g ∈ K, ∀ h M, 1 ≤ M → CdBall s (gamma h) M →
    (∀ x ∈ seam, ‖gamma h x - gamma g x‖ ≤ ε) →
    ∃ B, Inverse seam h s B (C * M ^ s) ∧
      ∀ p, Echo p h → ∀ f, B (scroll p f) = scroll p (B f)

class API : Prop where
  annulus {a b : ℝ} {g : Tensor} {p s : ℕ} :
    0 < a → a < b → b < 1 / 4 → Good g → 0 < p → Echo p g →
    16 ≤ s → IsCd s g → Witness g (bandU a b) →
      ∃ B, ∃ C > 0, Inverse (band a b) g (s - 1) B C
  resilient {p s : ℕ} {K : Set Tensor} :
    0 < p → 5 ≤ s → (cdGauge 1).Compact K →
    (∀ g ∈ K, Good g ∧ Echo p g ∧ IsCd 16 g ∧ SeamWitness g) →
      ∃ ε > 0, ∃ C > 0, Clearance K s ε C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog
