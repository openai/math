module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Interfaces to polynomial augmented evolution

[V] L7. Period estimates on a fixed outflow domain in aligned
coordinates. These are the **outputs** used by the augmented
evolution analysis.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Wave Torus Set

/-- Domain swept out by the slices `d` over `I`. -/
def region (d : ℝ → Set (X 3)) (I : Set ℝ) : Set (X 4) :=
  {x | x 0 ∈ I ∧ X.tail x ∈ d (x 0)}

variable {ι : Type} [Fintype ι]

/-- Hypotheses on ambient (torus) equation `p` on `I`. The
negligible-change requirement relative to `a` is **on the domain**,
through a few derivatives. -/
structure Nearby (K : Scale) (d : ℝ → Set (X 3)) (I : ℋ (Set ℝ))
    (a p : ℋ (LinearEq ι)) : Prop where
  valid : Ev (p.Valid .raw I 1)
  out : Ev (Outflow p.wp I d)
  reg : Ev (COn 6 (p-a) (region d I))
  close (x : ℋ (X 4)) : Ev (x ∈ region d I) →
    ∀ w : List (Fin 4), w.length ≤ 6 → K.Negl (pds w (p-a) x)

/-- Polynomial estimates after propagation to any slice followed by
projection, at the indicated level. -/
def Poly (K : Scale) (d : ℝ → Set (X 3)) (I : ℋ (Set ℝ))
    (c : ConeCover 3) (p : ℋ (LinearEq ι)) (m : ℋ Mode) (s : ℝ) : Prop :=
  ∃ C : ℋ ℝ, K.Modt C ∧ Ev (∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    (Y ι).Op s (Y ι) s (Boundary.out.proj c (d b) ∘ p.U m b a) C)

/-- Projected period map. -/
def seam (P : ℝ) (d : ℝ → Set (X 3)) (c : ConeCover 3)
    (p : LinearEq ι) (m : Mode) : State ι → State ι :=
  Boundary.out.proj c (d 0) ∘ p.U m P 0

/-- High-pass decay. After enough (standardly many) period steps,
using any one nearby equation, take unit-ball inputs with negligible
lower norm to a ball of the given small radius. -/
def DiesHigh (K : Scale) (P : ℝ) (d : ℝ → Set (X 3))
    (c : ConeCover 3) (a : ℋ (LinearEq ι)) (m : ℋ Mode) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ p : ℋ (LinearEq ι), Nearby K d (Icc 0 P) a p →
      ∀ x : ℋ (State ι), Ev ((Y ι).Bd s x 1) → K.Negl ((Y ι).norm (s-1) x) →
        Ev ((Y ι).Bd s ((seam P d c p m)^[n] x) ε)

/-- Desired para conclusions with a single coarse scale. -/
def ParaOK (K : Scale) (P : ℝ) (d : ℝ → Set (X 3))
    (c : ConeCover 3) (a : ℋ (LinearEq ι)) (levels : Set ℕ) : Prop :=
  ∃ b : ℋ ℕ, K.Modt ((2 : ℝ)^b) ∧
    (∀ t : ℋ ℝ, ∀ p : ℋ (LinearEq ι), Nearby K d (Icc t (t+P)) a p →
      ∀ k : ℕ, 2 ≤ k → Poly K d (Icc t (t+P)) c p (.para c b) k) ∧
    (∀ k ∈ levels, DiesHigh K P d c a (.para c b) k)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration region uses slice interiors. -/
def spaceTime (d : ℝ → Set (X 3)) (I : Set ℝ) : Set (X 4) :=
  region (fun t => interior (d t)) I

/-- Residual of the homogeneous wave equation. -/
def residual (a : LinearEq ι) (u : X 4 → ι → E) (x : X 4) : ι → E :=
  pd 0 (pd 0 u) x - (a x).acc u x

/-- Value (`none`) and full first derivatives. -/
def first (u : X 4 → E) (x : X 4) : Option (Fin 4) → E :=
  jet u (pd 0 u) x

/-- Slice energy. -/
def eSq (d : ℝ → Set (X 3)) (t : ℝ) (u : X 4 → E) : ℝ :=
  ∫ y in interior (d t), ‖first u (X.cons t y)‖ ^ 2

/-- Level one estimate on a slab. -/
def Estimate (d : ℝ → Set (X 3)) (a : LinearEq ι) (s t C : ℝ) : Prop :=
  ∀ u : X 4 → ι → ℝ, COn 2 u (region d (Icc s t)) →
    eSq d t u ≤ C * (eSq d s u +
      ∫ x in spaceTime d (Icc s t), ‖residual a u x‖ ^ 2)

/-- Polynomial base wave bound over bounded periods. -/
def BaseEnergy (K : Scale) (P : ℝ) (d : ℝ → Set (X 3))
    (a : ℋ (LinearEq ι)) : Prop :=
  ∃ C : ℋ ℝ, K.Modt C ∧ Ev (∀ s t, s ≤ t → t ≤ s+P → Estimate d a s t C)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
