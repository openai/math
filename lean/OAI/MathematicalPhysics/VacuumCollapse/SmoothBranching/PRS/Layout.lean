module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightSign

/-!
# Layout calibration API

As in PRS IV, we will put gains on a collection of independent relay cycles.
Here we prepare the geometric path along which to run this construction.
See `Path.Schedule` for indexing and conventions.

* First get room in time, increasing periods.
* Then (after any other station settings that determine spatial bounds),
  get a continuous **mark**, or layout with exact contacts.
* Finally, detune. At each contact we prescribe an impact parameter:
  first-order target-minus-source displacement, modulo both ray velocities.
  This is done after seeing the layout with exact contacts, so spectral
  calculations can be carried out right there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Layout

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Flight Stab.Port
open scoped Topology

/-- Spacetime position of a central ray at time `t`. -/
def here (g : Fabric) (b : Bool) (v : Node) (t : ℝ) : V 4 :=
  (sky g b b (launch g b v) t).1

/-- Spatial-impact frame for a contact. -/
def Frame (g : Fabric) (b : Bool) (v w : Node) (t : ℝ) (P : V 4 →L[ℝ] V 2) : Prop :=
  Function.Surjective P ∧ P (deriv (here g b v) t) = 0 ∧ P (deriv (here g b w) t) = 0

/-- Layout with intended contact times; ignores sibling index at this stage. -/
structure Mark where
  node : Cards Node
  time : Cards ℝ

/-- Layout with desired contacts and no other home contacts at distinct tags.
The proof also avoids all other contacts (including involving away branches),
but we needn't state this until after detuning. -/
structure Mark.OK (m : Mark) (a : Road) (δ : ℕ → ℝ) : Prop where
  node_match : Cards.Match m.node a.schedule Node.shift
  time_match : Cards.Match m.time a.schedule (fun T t => t + T)
  node_single : Cards.Single m.node
  time_single : Cards.Single m.time
  node (n s) {i : UnitID} : i.Active n →
    SafeNode (a.raw n s) i.origin (m.node n s i)
  slot (n s) {i : UnitID} : i.Active n → InSlot i (m.node n s i)
  small (n s) {i : UnitID} : i.Active n → rad (sp (m.node n s i).event) < δ n
  earlier (n s) {i j : UnitID} : i.Active n → j.Active n →
    i.origin = j.origin → i.toTag < j.toTag →
    Earlier (a.raw n s) i.origin (m.node n s i).event (m.node n s j).event
  hit (n s) {i : UnitID} : i.Active n →
    let f := fun j => launch (a.raw n s) i.origin (m.node n s j)
    Hit (a.raw n s) i.origin (f i) (f i.succ) (m.time n s i)
  miss (n s) {i j : UnitID} : i.Active n → j.Active n →
    i.origin = j.origin → i.toTag < j.toTag → i.toTag.succ ≠ j.toTag →
    let f := fun j => launch (a.raw n s) i.origin (m.node n s j)
    ∀ t, ¬Hit (a.raw n s) i.origin (f i) (f j) t

/-- Desired first-order impact at each contact. -/
structure Aim where
  P : Cards (V 4 →L[ℝ] V 2)
  ip : Cards (V 2)

structure Aim.OK (A : Aim) (m : Mark) (a : Road) : Prop where
  P_match : Cards.Match A.P a.schedule (fun _ => id)
  ip_match : Cards.Match A.ip a.schedule (fun _ => id)
  P_single : Cards.Single A.P
  ip_single : Cards.Single A.ip
  frame (n s) {i : UnitID} : i.Active n →
    Frame (a.raw n s) i.origin (m.node n s i) (m.node n s i.succ) (m.time n s i) (A.P n s i)
  ne (n s) {i : UnitID} : i.Active n → A.ip n s i ≠ 0

/-- Detuned roster. Separate twins at second order. -/
def move (m : Mark) (v : Cards Node) (ε : ℝ) : Cards Node := fun n s i =>
  Node.shift (if i.sib then ε^2 else 0) (m.node n s i + ε • v n s i)

/-- Motion accomplishes detuning and clearance. -/
structure Shot (m : Mark) (A : Aim) (a : Road) (v : Cards Node) : Prop where
  matching : Cards.Match v a.schedule (fun _ => id)
  single : Cards.Single v
  clear (n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s, Clear n (a.raw n s) (move m v ε n s)
  /-- First-order target-minus-source displacement realizes desired impact,
  including along varying base point for use in compactness arguments.
  Covers all four choices of siblings. -/
  impact (n s) {i j : UnitID} : i.Active n → i.succ.Twin j →
    ∃ q, A.P n s i q = A.ip n s i ∧
    Filter.Tendsto (fun z : unitInterval × ℝ =>
      let f := fun k => here (a.raw n z.1) i.origin (move m v z.2 n z.1 k) (m.time n z.1 i)
      z.2⁻¹ • (f j - f i)) (𝓝 s ×ˢ 𝓝[>] (0:ℝ)) (𝓝 q)

/-- Prepared for laying out the contacts, including detuning. -/
def Stencil (a : Road) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) →
    ∃ m : Mark, m.OK a δ ∧ ∀ A : Aim, A.OK m a → ∃ v, Shot m A a v

class API : Prop where
  prepare {k : ℕ} {a : Road} : 5 ≤ k → a.Good k →
    ∃ S : Schedule, (∀ n, a.pitch n ∣ S.ticks n) ∧ Stencil (a.reschedule S)

export API (prepare)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Layout
