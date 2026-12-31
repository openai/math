module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Nonlinear

/-!
# Preparing the synchronization argument

Here we set up the ingredients used in the proof of `Segment.API`:

1. `Feedback` is what we need besides the existing one-cycle sensor conditions:
   decay of the scalar and a Taylor estimate in **differences**, at
   the scale dictated by the weighted norm on that scalar. Verified
   for the camera in Readings.
2. `Slot` captures exact one-cycle nonlinear results. The key comparison:
   under working input bounds, the difference equation with matching
   principal symbol has an error even smaller than the block force budget.
   Proven in Twins using the uniform one-cycle existence theorem,
   secant estimates and `Feedback`.
3. `Machine` packages those and the block bounds just on the cycles in
   question (block estimates at **two** orders). It gives infinite segments
   and synchronization with stride return (Paths).
4. Finally show all this applies to the frozen absolute camera,
   by the single- and block-stability results of `Interior.Long`
   and extraction below nonstandard precision (Provider).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Ultra SmoothBranching.CPU
open SmoothBranching.Interior.Plant (Input Path)
open SmoothBranching.Param (YY)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open SmoothBranching.Interior.Nonlinear

local notation "X" => V 4
local notation "Z" => V 10

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (s : Plant P)

def rate : ℝ := Real.exp (-s.T)

structure Feedback (i : ℕ) (r C : ℝ) : Prop where
  gain {w} : s.Small r 0 w → |s.gain i w| ≤ rate s
  cross {w v l m d δ} : s.Small d l w → s.Small d m v →
    0 < d → 2 * d ≤ r → 0 < δ →
    (∀ x ∈ slab s.J, jnorm 1 (w-v) x ≤ δ) → |l-m| ≤ d * δ →
    ∀ x ∈ slab s.I, jnorm s.j (s.param i l w - s.param i m v - s.push i (w-v)) x ≤ C*d*δ

def weight (ε l m : ℝ) := (ε ^ 8)⁻¹ * |l - m|

/-- One cycle, with comparison estimates at lower order k.
D is a working budget for the comparison distance at the block entrance. -/
structure Slot (k : ℕ) (ε : ℝ) (i : ℕ) : Prop where
  solve {d l} : Start s i d l → ∃ w, Controlled s i s.j l w ∧ state w 0 = d
  gain {l w} : Controlled s i s.j l w → |s.gain i w| ≤ rate s
  pay {l w m v D} : Controlled s i s.j l w → Controlled s i s.j m v →
    energy k (state (w-v) 0) ≤ 2 * D / ε → weight ε l m ≤ D →
    s.err i k (pert s i l w) (w-v) ≤ ε^2 * D ∧
    weight ε (l * s.gain i w) (m * s.gain i v) ≤
      rate s * weight ε l m + (1 - rate s)*(D/4) ∧
    ∀ x ∈ slab s.J, jnorm (k-3) (w-v) x ≤ (ε^4)⁻¹ * D

/-- Pointwise version of `Plant.Blocks` for a fixed scale and block length. -/
def EndsAt (j : ℕ) (ε : ℝ) (B n : ℕ) : Prop :=
  ∀ a ∈ Icc (n+1-B) n,
    ∀ (p : ℕ → X → Mat 4 4) (w : ℕ → X → Z) (R : ℝ),
    (∀ i ∈ Icc a n, Regular s.I (p i) ∧ Regular s.I (w i) ∧
      (∀ x ∈ slab s.I, (p i x).IsSymm) ∧
      full s.J (j-1) (p i) ≤ ε ∧ s.err i j (p i) (w i) ≤ R) →
    s.Resets (Icc a n) w →
    (∀ i ∈ Ico a n, s.Join (p i) (p (i+1))) →
    ε * energy j (s.reset (w n)) ≤
      (if a = n+1-B then ε/4 else 1) * energy j (state (w a) 0) + R

structure Machine (k : ℕ) (ε : ℝ) (B a : ℕ) : Prop where
  order : k ≤ s.j
  margin : 0 < s.o
  period : 4 * s.o < s.T
  cutoff : ContDiff ℝ ∞ s.χ ∧ IsPeriodic s.χ
  fixed : ∀ i, s.ε i = ε
  pos : 0 < ε
  small : ε ≤ 1/16
  stride : 0 < B
  long : rate s ^ B ≤ 1/4
  slot : ∀ i, a ≤ i → Slot s k ε i
  matchesAll : ∀ i l w v, s.Matches i l w v
  high : ∀ i, a ≤ i → EndsAt s s.j ε B i
  low : ∀ i, a ≤ i → EndsAt s k ε B i

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
