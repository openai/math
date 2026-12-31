module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Flare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar

/-!
# Conormal costs on the strip

In the near region we use polar coordinates at the vertex.
The nominal sheet is `t−χ=edgeTime`; the sharply estimated costs are
conormal to the slightly slid sheet `χ = rim`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years
open scoped FastInstances FastInstances.Normed
open Set
open scoped Real

def polar (t : ℝ) (θ : V 3) (χ : ℝ) : ESU :=
  (t, S3.exp (χ • θ))

variable [Request] [Design]

section
variable [Moment]

/-- Event offset on the cylinder in launch geometry. -/
def edgeTime : ℝ := m * N

/-- Sheet radius with a shift `s`. Used with `s = slide w` or zero. -/
def rim (s : ℝ → V 3 → ℝ) (t : ℝ) (θ : V 3) : ℝ :=
  t - edgeTime - s t θ

def width (s : ℝ → V 3 → ℝ) (t : ℝ) (θ : V 3) (χ : ℝ) : ℝ :=
  m + |rim s t θ - χ|

theorem width_pos (s : ℝ → V 3 → ℝ) (t : ℝ) (θ : V 3) (χ : ℝ) :
    0 < width s t θ χ :=
  add_pos_of_pos_of_nonneg m_pos (abs_nonneg _)

/-- Polar conormal coordinates, centered at `(t,θ,χ)`, with unit `θ`.
The third coordinate grows towards the interior. -/
def chart (s : ℝ → V 3 → ℝ) (t : ℝ) (θ : V 3) (χ : ℝ)
    (p : ℝ × V 3 × ℝ) : ESU :=
  let t' := t + p.1
  let y := θ + p.2.1
  let θ' := (rad y)⁻¹ • y
  let u' := rim s t θ - χ + width s t θ χ * p.2.2
  polar t' θ' (rim s t' θ' - u')

theorem chart_zero (s : ℝ → V 3 → ℝ) (t : ℝ) {θ : V 3} (hθ : rad θ = 1) (χ : ℝ) :
    chart s t θ χ 0 = polar t θ χ := by
  simp [chart, hθ]

/-- Strip time interval for costs. -/
def span : Set ℝ := Icc (time (-10)) (time 6)

end

variable [Scene]

/-- Sharper near-front budget. -/
abbrev strap : Budget := .poly 0 r2⁻¹

/-- Ordinary smooth and rougher near-front budget. -/
abbrev rope : Budget := .poly 0 M⁻¹

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary smooth estimates in Cartesian polar coordinates throughout
the hemisphere, time interval `I`. -/
def Tube (I : Hy (Set ℝ)) (b : Budget) (A : Hy ℝ) (f : Hy (ESU → F)) : Prop :=
  ∀ v : Hy (V 4), Ev (v 0 ∈ I ∧ rad (space v) ≤ π / 2) →
    AllJetAt b A (f ∘ ESU.exp) v

/-- Polar conormal estimates, with `d` inverse powers of the width. -/
def Near (I : Hy (Set ℝ)) (b : Budget) (s : Hy (ℝ → V 3 → ℝ))
    (d : ℕ) (f : Hy (ESU → F)) : Prop :=
  ∀ (t : Hy ℝ) (θ : Hy (V 3)) (χ : Hy ℝ),
    Ev (t ∈ I ∧ rad θ = 1 ∧ χ ∈ Icc (0.7*r0) (1.3*r0)) →
      AllJetAt b (m / width s t θ χ ^ d) (f ∘ chart s t θ χ) 0

/-- Conormal band bounds. -/
structure Band (I : Hy (Set ℝ)) (s : Hy (ℝ → V 3 → ℝ))
    (d : ℕ) (f : Hy (ESU → F)) : Prop where
  off (v : Hy (V 4)) :
    Ev (v 0 ∈ I ∧ rad (space v) ≤ π / 2 ∧ rad (space v) ∉ Ioo (0.8*r0) (1.2*r0)) →
      AllJetAt strap m (f ∘ ESU.exp) v
  sharp : Near I strap s d f
  coarse : Near I rope 0 d f

/-! ## Estimates -/

variable [Dial] [Fleet] [Seed] [Stage]
open scoped ContDiff

section
variable [Voyage] [UIdx]

/-- Smooth strip defects used for the smooth component of the incoming
action force. Includes auxiliary force; any pulse activity is in `pu`. -/
def sm (w : Control) := head (calm w)

/-- Pulse component. -/
def pu (w : Control) := head (seed w) - sm w

/-- Internal support and regularity, including harmless extensions. -/
structure Tail (w : Control) : Prop where
  smooth : Cm ESU ∞ (sm w)
  pulse : Cm ESU ∞ (pu w)
  support (p : ESU) (ht : p.1 ∉ Icc (time (-9)) (time 0)) :
    sm w p = 0 ∧ pu w p = 0
  slide_smooth : ContDiff ℝ ∞ (Function.uncurry (slide w))

end

/-- Conormal estimates for fields and defects. Note the extra gain
(a factor of the width) for the two-form defects.
For these costs the auxiliary force is included in `sm`. -/
structure Folds [Voyage] (w : Hy Control) : Prop where
  slip (t : Hy ℝ) (θ : Hy (V 3)) :
    AllJetAt rope m (Function.uncurry (slide w)) (t, θ)
  smooth : Tube span rope m (graph (calm w - pump))
  pulse : Band span (slide w) 1 (graph (seed w - calm w))
  conn : Band span (slide w) 0 (fun p => ((seed w - calm w) p).a)
  smooth_head : Tube univ rope m (sm w)
  pulse_head : Band univ (slide w) 1 (pu w)
  bell : Band univ (slide w) 0 (fun p => (pu w p).F)

class Ribbon : Prop where
  tail [Voyage] : Ev (∀ w ∈ controlSet, Tail w)
  folds [Voyage] {w : Hy Control} : Ev (w ∈ controlSet) → Folds w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
