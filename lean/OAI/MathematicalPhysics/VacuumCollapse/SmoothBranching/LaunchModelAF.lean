module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Model AF

The extra asymptotic condition on Wide data in §“Cauchy data and incoming radiation”,
CLK W5. Plus ADM four-momentum and the Fine condition for some special data
in the incoming realization (Iq1.3, CLK).

Here `Plane.TT` represents an angular tensor in ambient coordinates,
`Plane.data` is the modeled pair, and the condition on Cauchy data is
`Data.ModelAF` (or `ModelAll` for the all-orders condition).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace Plane

/-- Symmetric trace-free angular tensor, with ambient extension. -/
structure TT (k : ℕ∞ω) (B : V 3 → Mat 3 3) : Prop where
  cd (n : V 3) : rad n = 1 → ContDiffAt ℝ k B n
  symm (n : V 3) : rad n = 1 → (B n).IsSymm
  trace (n : V 3) : rad n = 1 → (B n).trace = 0
  tangent (n : V 3) : rad n = 1 → B n *ᵥ n = 0

def ramp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : V 3 → F) (z : V 4) : F :=
  (2 * Real.pi)⁻¹ • ∫ n, max (z 0 - n ⬝ᵥ sp z) 0 • B n ∂roundArea 3

/-- The circle integral with delta, for use in `|z 0| < rad (sp z)`. Written with
pointwise differentiation: indeed by sphere coordinates about the axis of the
spatial displacement (area is height × angle), the second time derivative here
is exactly the circle integral in angle divided by `2π` and spatial radius. -/
def L {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : V 3 → F) : V 4 → F :=
  pd 0 (pd 0 (ramp B))

/-- Spatial slots only. -/
def pad (A : Mat 3 3) : Mat 4 4 :=
  Matrix.of (Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (A i)))

/-- Linearized spacetime model in rest coordinates, on |t| < r. -/
def field (m : ℝ) (B : V 3 → Mat 3 3) (z : V 4) : Mat 4 4 :=
  (2 * m / rad (sp z)) • 1 + pad (L B z)

/-- Leading mass and angular data, used off the spatial origin. -/
def data (m : ℝ) (B : V 3 → Mat 3 3) : Data :=
  fun x => ((1 + 2 * m / rad x) • 1 + L B (tx 0 x), (2⁻¹ : ℝ) • pd 0 (L B) (tx 0 x))

/-- The remainder is in the indicated weighted spaces on the end:
we express this by existence of extensions.
-/
def Tail (d : Data) (j : ℕ) (m : ℝ) (B : V 3 → Mat 3 3) : Prop :=
  ∃ (e : Data) (R : ℝ),
    ContDiff ℝ j e.h ∧ ContDiff ℝ (↑(j - 1 : ℕ) : ℕ∞ω) e.k ∧
    WideNorm.wtSq j 3 e.h < ⊤ ∧ WideNorm.wtSq (j - 1) 5 e.k < ⊤ ∧
    ∀ x, R ≤ rad x → d x = data m B x + e x

end Plane

namespace Data

def ModelAF (d : Data) : Prop :=
  ∃ m B, Plane.TT 5000 B ∧ Plane.Tail d 1000 m B

def ModelAll (d : Data) : Prop :=
  ∃ m B, Plane.TT ∞ B ∧ ∀ j, Plane.Tail d j m B

lemma ModelAll.modelAF {d : Data} (hd : d.ModelAll) : d.ModelAF := by
  obtain ⟨m, B, h, ht⟩ := hd
  have le : (5000 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact ⟨m, B, { h with cd := fun n hn => (h.cd n hn).of_le le }, ht _⟩

/-- Stronger symbol decay; no angular leading term (CLK Fine AF).
As for model conditions, used with smooth vacuum data.
-/
def Fine (d : Data) (m : ℝ) : Prop :=
  let f := fun x => d.h x - (1 + 2 * m / rad x) • 1
  ∀ j : ℕ, ∃ C R : ℝ, ∀ x, R ≤ rad x →
    rad x ^ (1.6 + (j : ℝ)) * ‖iteratedFDeriv ℝ j f x‖ ≤ C ∧
    rad x ^ (2.6 + (j : ℝ)) * ‖iteratedFDeriv ℝ j d.k x‖ ≤ C

def admEnergy (d : Data) (x : V 3) : V 3 :=
  fun i => ∑ j, (pd j d.h x i j - pd i d.h x j j)

def admMom (d : Data) (x : V 3) : Mat 3 3 :=
  (d.k x).trace • 1 - d.k x

def admFlux (d : Data) (R : ℝ) : V 4 :=
  tx (R^2 / (16 * Real.pi) * ∫ n, d.admEnergy (R • n) ⬝ᵥ n ∂roundArea 3)
    ((R^2 / (8 * Real.pi)) • ∫ n, d.admMom (R • n) *ᵥ n ∂roundArea 3)

/-- ADM four-momentum in the given marking, Euclidean trace convention.
Momentum sign for positive-second-form convention (`k` half Lie derivative).
-/
def HasADM (d : Data) (P : V 4) : Prop :=
  Tendsto d.admFlux atTop (𝓝 P)

end Data

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
