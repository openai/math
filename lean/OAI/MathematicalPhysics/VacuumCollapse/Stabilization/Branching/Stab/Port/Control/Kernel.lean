module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Direct kernel: interface to controller design

`Sound` describes a direct kernel `K z z'` (send from `z`, read
at `z'`). Includes the key signed-transfer hypothesis for the
relay design. See Hi2, Xn2, Hk. The interface for reconstruction with polar pulses
is separate.

The domain of ports `O` consists of the ordinary usable ports at
a base rig. Geometry uses the **fake** metric in chamber I. At
event pairs used here, chrono-order is witnessed by a timelike chord.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal SmoothBranching.Geometry Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances

/-- Timelike chord. -/
structure Earlier (s : Shell) (a b : V 4) : Prop where
  lt : a 0 < b 0
  time : ∀ x ∈ segment ℝ a b, (Cone.ofSlice (s.fi x)).time (b - a)

/-- Forward ray meets backward ray. -/
def Contact (s : Shell) (z z' : Sky) : Prop :=
  ∃ y, Incidence s.fi Sector.R 1 z.1 (dir z.2) y ∧
    Incidence s.fi Sector.R (-1) z'.1 (dir z'.2) y

structure Ordered (s : Shell) (O : Set Sky) (z z' : Sky) : Prop where
  src : z ∈ O
  dst : z' ∈ O
  earlier : Earlier s z.1 z'.1

/-- Noncontact pair, where the direct kernel must be smooth. -/
structure Free (s : Shell) (O : Set Sky) (z z' : Sky) : Prop extends Ordered s O z z' where
  not_contact : ¬Contact s z z'

/-- Admissible node. -/
structure Admitted (s : Shell) (O : Set Sky) (a : Node) : Prop where
  good : a.Good s.i
  mem : a.ray ∈ O

abbrev Kernel := Sky → Sky → ℝ

def remainder (K : Kernel) {d : ℕ} (R : Responses d) (z z' : Sky) : ℝ :=
  K z z' - R.C z' ⬝ᵥ R.S z

def fixedTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Shell) (a : Node) (f : Sky → E) : E :=
  mixed fun w => f (a.spot s.i (0, w))

def gain (s : Shell) (K : Kernel) (a b : Node) : ℝ :=
  fixedTest s b (fun z' => fixedTest s a (fun z => K z z'))

/-- Hypotheses on the port set (for a header). No obstacles on rays
through the event, including in directions other than the port. -/
structure ZoneOK (φ : Farm) (s : Shell) (O : Set Sky) : Prop where
  isOpen : IsOpen O
  tube {z} : z ∈ O → rad (sp z.1) < φ.rho
  smooth {z} : z ∈ O → ∀ᶠ x in 𝓝 z.1, ContDiffAt ℝ ∞ s.i x ∧ Sliced (s.i x)
  beam {z} : z ∈ O → Beam φ s z.1 z.2
  of_beam {z p} : z ∈ O → Beam φ s z.1 p → (z.1, p) ∈ O
  avoids {z d p y} : z ∈ O → |d| = 1 → Incidence s.fi Sector.R d z.1 p y → y ∉ s.dirty
  shift (z) (k : ℤ) : Sky.shift (k * s.P) z ∈ O ↔ z ∈ O

/-- Geometric consequences. -/
structure Floor (s : Shell) (O : Set Sky) : Prop where
  pair {z z'} : Ordered s O z z' →
    s.sheet.Pair s.fi Sector.R 1 z.1 z'.1
  ordered_nhds {z z'} : Ordered s O z z' →
    ∀ᶠ w in 𝓝 (z, z'), Ordered s O w.1 w.2
  free_nhds {z z'} : Free s O z z' →
    ∀ᶠ w in 𝓝 (z, z'), Free s O w.1 w.2
  only_dir {a b p p' q q'} (e : dir p = dir q) (e' : dir p' = dir q') :
    Free s O (a, p) (b, p') → Free s O (a, q) (b, q')
  free_shift (z z' : Sky) (k : ℤ) :
    Free s O (z.shift (k * s.P)) (z'.shift (k * s.P)) ↔ Free s O z z'
  long {z z'} : z ∈ O → z' ∈ O →
    ∃ U ∈ 𝓝 z, ∃ V ∈ 𝓝 z', ∀ᶠ k : ℕ in atTop, ∀ x ∈ U, ∀ y ∈ V,
      Free s O x (y.shift (k * s.P))
  spot_mem {a} : Admitted s O a →
    ∀ᶠ p : Node × Desk in 𝓝 (a, 0), p.1.spot s.i p.2 ∈ O
  short {a} : Admitted s O a →
    ∀ᶠ p : Node × Desk × Desk in 𝓝 (a, 0, 0), p.2.1.1 < p.2.2.1 →
      Free s O (p.1.spot s.i p.2.1) (p.1.spot s.i p.2.2)

class FloorAPI [SiteCore] : Prop where
  floor {φ : Farm} {r : ℝ} {s : Shell} {O : Set Sky} :
    Header φ r s → ZoneOK φ s O → Floor s O

/-- Direct kernel hypotheses:

* nonpositive delay omitted (including zero);
* smoothness and echo covariance on positive, noncontact pairs;
* after subtracting the unstable response, decay for many-period delays;
* smooth extension for self pairs through zero delay;
* **signed** large gains near contact by varying just the first node.
-/
structure Sound (s : Shell) (O : Set Sky) (η : ℝ) {d : ℕ} (R : Responses d)
    (K : Kernel) : Prop where
  zero (z z' : Sky) : z'.t ≤ z.t → K z z' = 0
  smooth {z z'} : Free s O z z' →
    ContDiffAt ℝ ∞ (Function.uncurry K) (z, z')
  shift {z z'} (h : Free s O z z') (k : ℤ) :
    K (z.shift (k * s.P)) (z'.shift (k * s.P)) = K z z'
  tail {z z'} (h : z ∈ O) (h' : z' ∈ O)
    (n : Hy ℕ) (hn : Near atTop n) (p : Hy (Sky × Sky)) (hp : Near (𝓝 (z, z')) p) :
    AllJetAt Budget.base (Real.exp (-η * (n * s.P)))
      (fun w : Sky × Sky => remainder K R w.1 (w.2.shift (n * s.P))) p
  extends_self {a} : Admitted s O a →
    ∃ F : Node × Desk × Desk → ℝ, ∀ᶠ p in 𝓝 (a, 0, 0),
      ContDiffAt ℝ ∞ F p ∧
        (p.2.1.1 < p.2.2.1 → F p = K (p.1.spot s.i p.2.1) (p.1.spot s.i p.2.2))
  tune {a b} (ha : Admitted s O a) (hb : Admitted s O b)
    (hab : Earlier s a.event b.event) (hc : Contact s a.ray b.ray)
    (M : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ᶠ a' in 𝓝 a, Free s O a'.ray b.ray ∧ M < σ * gain s K a' b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
