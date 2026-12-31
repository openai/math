module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs

/-!
# Trapping test and exterior regularity for a single sign equation (V G1)

Definitions for `Second.Render.SignAPI`. Work on the torus.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open Set Torus PDO Ray

variable {d : ℕ} {ι : Type}

def localize (χ : X d → ℂ) (u : V d ι) : V d ι :=
  fun i => mulD (fc χ) (u i)

namespace Flow

/-- Whole trajectory over the closure of the periodization of the
interior (typically: over a closed ball). -/
def Trapped (F : Flow d ι) (A : Set (X d)) (z : Phase d) : Prop :=
  z.2 ≠ 0 ∧ ∀ t, (F.ray 0 t z).1 ∈ closure (cell A)

variable [Fintype ι] [DecidableEq ι]

/-- No nonzero trapped polarization with at most linear growth,
in both directions at integer multiples of the period L. -/
def NoPoly (F : Flow d ι) (A : Set (X d)) (L j : ℝ) : Prop :=
  ∀ z, F.Trapped A z → ∀ x (C : ℝ),
    (∀ n : ℤ, ‖(F.wt j 0 (n * L) z).mulVec x‖ ≤ C * (1 + |(n : ℝ)|)) →
    x = 0

/-- Generator hypothesis for a family on a fixed interval. -/
def SignOn (F : Flow d ι) (I : Set ℝ) (g : ℋ (ℝ → Symb d (EndMat ι))) : Prop :=
  ∀ (r : ℋ ℝ) (t : ℝ), Ev (r ∈ I) → Conv r t →
    ∃ p : ℋ (Symb d ℝ), Sign F t p (g r)

end Flow

variable [Fintype ι]

/-- Continuous at level j on exterior patches (off that closure). -/
def Exterior (A : Set (X d)) (j : ℝ) (u : ℝ → V d ι) (I : Set ℝ) : Prop :=
  ∀ χ, Test χ → Disjoint (tsupport χ) (closure (cell A)) →
    (H d ι).ContOn j (fun t => localize χ (u t)) I

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
