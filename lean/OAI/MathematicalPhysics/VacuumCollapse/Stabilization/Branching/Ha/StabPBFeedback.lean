module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Stabilizing feedback (Ha3)

Interface at the level of wave machines. An open spacetime
actuation region is specified; outside its closure one assumes a
geometric propagation conclusion. Admissible sensors are supposed
to collectively detect solutions in this region, and actuators
should approximate continuous forces. Then one can add finitely
many channels ruling out slow ancient solutions.

* `Feedback.Board`: wave machine and region assumptions.
* `Feedback.Dump`, `Feedback.Clear`: shrinking / expanding
  geometry conclusions.
* `Feedback.Listen`, `Feedback.Play`: sensors and senders.
* `Feedback.Suppress`: stability result.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Set MeasureTheory
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Feedback

/-- Active portion of the spatial cube. -/
def stage (c : Shop) : Set (V 3) :=
  (cube ∩ closure c.out) \ c.inner 0

variable {I : Type} [Fintype I]

/-- Hypotheses on the given machine, before adding feedback.
`α` is the rate at or above which modes are to be eliminated. -/
structure Board [DecidableEq I] (l : Machine I) (c : Shop) (P α : ℝ)
    (Ω : Set (V 4)) : Prop where
  post : l.Post c P Machine.threshold
  accepts : ∃ st, c.Accepts st
  cold : ∃ β < α, l.Cold c P 1 β ∧ l.Cold c P 32 β ∧ l.Cold c P 40 β
  profile : Profile 100 l.lc
  span : l.delay.span = P
  inner (t) : c.inner t = c.inner 0
  boot (w) : l.Sol c 32 (Icc 0 P) 0 w → w.Class 23 (Ioo 0 P)
  isOpen : IsOpen Ω
  sub : Ω ⊆ sp ⁻¹' stage c
  null : volume (frontier Ω) = 0

/-- Shrinking: no inner region, no prior delay, and forces played away
from the actuation region's closure have eventually vanishing response. -/
structure Dump (l : Machine I) (c : Shop) (P : ℝ) (Ω : Set (V 4)) : Prop where
  inner : c.inner 0 = ∅
  count : l.delay.count = 0
  kill (f : Ground (I → ℝ)) : Profile 100 f →
    (∀ t, t ∉ Ioo 0 P → f t = 0) → Disjoint (footprint f) (closure Ω) →
    ∃ n : ℕ, 1 < n ∧
      ∀ w, l.Sol c 32 (Icc 0 (n * P)) f w → w.pair 0 = 0 → w.pair (n * P) = 0

/-- Expanding: points away from the actuation region's closure
become unreachable over long enough histories. -/
def Clear (l : Machine I) (c : Shop) (P : ℝ) (Ω : Set (V 4)) : Prop :=
  ∀ z : V 4, z 0 ∈ Ioo 0 P → sp z ∈ stage c → z ∉ closure Ω →
    ∃ n : ℕ, 0 < n ∧
      ∀ w, l.Sol c 32 (Icc (-(n * P)) P) 0 w → w.uncurry z = 0

/-- Sensors on the first half detect fields on the open actuation region there. -/
structure Listen (P : ℝ) (Ω : Set (V 4)) (R : Set (Ground (Jet1 (I → ℝ)))) : Prop where
  profile (r) : r ∈ R → Profile 100 r
  periodic (r) : r ∈ R → Function.Periodic r P
  detect (w : Ground (I → ℝ)) :
    w.Class 2 (Icc 0 P) → w.Per (Icc 0 P) → w.Class 23 (Ioo 0 P) →
    (∀ r ∈ R, sample P 0 (fun t x => Delay.dot (r t x) (w.j1 t x)) = 0) →
    ∀ z ∈ Ω, z 0 ∈ Ioo 0 (P/2) → w.uncurry z = 0

/-- Actuators in the second half. -/
structure Play (P : ℝ) (Ω : Set (V 4)) (S : Set (Ground (I → ℝ))) : Prop where
  profile (s) : s ∈ S → Profile 100 s
  periodic (s) : s ∈ S → Function.Periodic s P
  late (s) : s ∈ S → ∃ pad > 0, Late P pad s
  support (s) : s ∈ S → footprint s ⊆ Ω
  smul (a : ℝ) (s) : s ∈ S → a • s ∈ S
  dense (f : V 4 → I → ℝ) : Continuous f → HasCompactSupport f →
    tsupport f ⊆ Ω ∩ {z | z 0 ∈ Ioo (P/2) P} → ∀ ε > (0 : ℝ),
      ∃ s ∈ S, ∀ z, z 0 ∈ Icc 0 P → sp z ∈ cube → ‖s.uncurry z - f z‖ ≤ ε

/-- Vanishing for trajectories of the machine with the added feedback. -/
def Suppress (l : Machine I) (c : Shop) (α : ℝ) (d : Delay I) : Prop :=
  ∀ w : Ground (I → ℝ),
    w.Class 2 (Iic 0) → c.FitsOn (Iic 0) w →
    (∀ t ≤ 0, ∀ x ∈ c.out, l.raw w t x + d.act w t x = 0) →
    (∃ B, ∀ t ≤ 0, Phase.gauge 32 (w.pair t) (B * Real.exp (α * t))) →
    ∀ t ≤ 0, w t = 0

end Feedback

open Feedback in
class FeedbackAPI : Prop where
  tune {I : Type} [Fintype I] [DecidableEq I]
    {l : Machine I} {c : Shop} {P α : ℝ} {Ω : Set (V 4)}
    {R : Set (Ground (Jet1 (I → ℝ)))} {S : Set (Ground (I → ℝ))}
    (h : Board l c P α Ω)
    (hgeometry : Dump l c P Ω ∨ Clear l c P Ω)
    (hlisten : Listen P Ω R)
    (hplay : Play P Ω S) :
    ∃ d : Delay I, d.span = P ∧
      (∀ i < d.count, d.sensor i ∈ R ∧ d.sender i ∈ S) ∧
      (∀ i ≥ d.count, d.sensor i = 0 ∧ d.sender i = 0) ∧
      Suppress l c α d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
