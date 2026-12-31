module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# Weak stage

Challenge at the second placement (Ni, Xl). We fix a base disk;
the other parameters here are chosen later. First the client
chooses a finite set of vertices in the available space. For this
choice, we offer directional caps and a small tolerance for motion.
Then we require that any sufficiently small motion with profiles
(as a compact family) be answerable *badly*, at an infinitesimal
wavelength, i.e. with the barrier from surgery.

The contract `WeakLaw` is the negative solution of this challenge.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Set Cal SmoothBranching.Hb SmoothBranching.Ultra SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise

/-- Pin, detunings, base readings. -/
abbrev Brief.Zone (m : Brief) :=
  ℝ × (m.c.nodes → ℝ) × ((m.job .base 0).rows → ℝ)

structure Desk (m : Brief) where
  s : Site
  kit : MarkKit
  bg : m.Zone → Shell
  z : m.Zone → (Knob → ℝ)
  r : ℝ
  /-- Space for ports (and tiny vertices). -/
  stage : Set (V 4)
  /-- Space for weak lens vertices. -/
  wing : Set (V 4)

namespace Desk

variable {m : Brief} (d : Desk m)

abbrev j := m.job .base d.s.p

def disk : Set m.Zone := Metric.closedBall 0 d.r

structure Space (U : Set (V 4)) : Prop where
  periodic : Function.Periodic (· ∈ U) (tx d.s.P 0)
  isOpen : IsOpen U
  tube : ∀ z ∈ U, rad (sp z) < m.φ.rho

structure Base [SiteCore] : Prop where
  marked : Marked m .base d.s.shell d.s.program
  stage : d.Space d.stage
  wing : d.Space d.wing
  disjoint : Disjoint d.stage d.wing
  spare : Spare m.c d.s.i d.s.program d.stage
  hinges : Hinges m d.s.shell d.s.program d.wing
  works : ∃ n, d.kit.Works d.j n
  mounted : d.kit.Mounted d.j Weak.tube d.s.i (d.z 0) d.s.program
  radius : 0 < d.r
  zero : d.bg 0 = d.s.shell
  period : ∀ u ∈ d.disk, (d.bg u).p = d.s.p
  header : ∀ u ∈ d.disk, Header m.φ 0.200 (d.bg u)
  tracks : Tracks m.order d.disk (Shell.g ∘ d.bg)
  tracks_f : Tracks m.order d.disk (Shell.f ∘ d.bg)
  cont : ContinuousOn d.z d.disk
  detune : ∀ u ∈ d.disk, ∀ i : m.c.nodes, d.kit.detune d.j (d.bg u).i i = u.2.1 i
  rows : ∀ u ∈ d.disk, ∀ i : d.j.rows, d.kit.eval d.j (d.bg u).i (d.z u) 0 0 i = u.2.2 i

/-! ## Cart, offer and cast -/

structure Cart where
  slots : Finset ℕ
  tiny : Finset ℕ
  v : ℕ → Vertex

structure Valid (c : Cart) : Prop where
  sub : c.tiny ⊆ c.slots
  seat : ∀ i ∈ c.slots, Seat d.s.i (c.v i)
  stage : ∀ i ∈ c.tiny, (c.v i).x ∈ d.stage
  wing : ∀ i ∈ c.slots \ c.tiny, (c.v i).x ∈ d.wing
  apart : ∀ i ∈ c.slots, ∀ j ∈ c.slots, ∀ k : ℤ,
    (c.v i).x = (c.v j).x + tx (k * d.s.P) 0 → i = j

structure Offer where
  cap : ℕ → Set (V 3)
  window : ℕ → Set Vertex
  tol : ℝ

structure Viable (c : Cart) (o : Offer) : Prop where
  tol : o.tol ∈ Ioc 0 d.r
  window : ∀ i ∈ c.slots, o.window i ∈ 𝓝 (c.v i)
  cap : ∀ i ∈ c.slots, ∃ n ∈ interior (o.cap i), rad n = 1 ∧
    (IsRound (d.s.i (c.v i).x) ((c.v i).E.col 0) 0.0001 → n 0 < 0)

variable {X : Type}

structure Order [TopologicalSpace X] (c : Cart) (o : Offer)
    (K : Set X) (y : X → m.Zone) (a : Weak.Cast X) : Prop where
  comp : IsCompact K
  maps : MapsTo y K (Metric.ball 0 o.tol)
  cont : ContinuousOn y K
  good : a.Good d.s.P (Shell.i ∘ d.bg ∘ y) K
  slots : a.slots = c.slots
  tiny : a.tiny = c.tiny
  window : ∀ x ∈ K, ∀ i ∈ c.slots, a.v x i ∈ o.window i
  cap : ∀ x ∈ K, ∀ i ∈ c.slots, (a.profile x i).Support (o.cap i)

/-! ## Hire -/

def won (_ : X) (s : Shell) (q : Program) : Prop :=
  Marked m .top s q ∧ Spare m.c s.i q d.stage

def limited (K : Set X) (y : X → m.Zone) (ε : ℝ) : Set X :=
  {x ∈ K | |(y x).1| ≤ ε}

def pin (y : X → m.Zone) (ε : ℝ) (x : X) : ℝ := (y x).1 / ε

variable [SiteCore]

/-- Optical laws in a trial with limiting cast parameter `x₀`. -/
structure Payload (y : X → m.Zone) (a : Weak.Cast X)
    (ε : Hy ℝ) (x₀ : X) (x : Hy X) (s : Hy Shell) : Prop where
  limit : ∃ c ci, HeaderLimit m.φ 0.197 s c ci (d.bg (y x₀))
  lite : Lite uf (fun _ => s.i) (d.bg (y x₀)).i {z | rad (sp z) < 0.14}
  off : TendsCOn 1 uf (fun _ => s.i) (d.bg (y x₀)).i {z | rad (sp z) ∈ Ioo m.φ.rho 0.14}
  reply : a.Reply d.s.P m.order ε (d.bg (y x₀)).i (d.bg (y x)).i s.i x₀ x

structure Trouble [TopologicalSpace X] (K : Set X) (y : X → m.Zone) (a : Weak.Cast X)
    (ε : Hy ℝ) (u : Hy (Bad X)) : Prop where
  small : Near (𝓝[>] 0) ε
  legal : Ev (u.Legal m.φ 0.196 d.s.p m.order (limited K y ε) (pin y ε) d.won)
  payload : ∀ x₀ ∈ K, ∀ t : Hy Param, Ev (t ∈ u.T) → Near (𝓝 x₀) (u.σ t) →
    d.Payload y a ε x₀ (u.σ t) (u.shell t)

structure Hire : Prop extends d.Base where
  pay : ∀ c, d.Valid c → ∃ o, d.Viable c o ∧
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      (K : Set X) (y : X → m.Zone) (a : Weak.Cast X),
      d.Order c o K y a → ∃ ε u, d.Trouble K y a ε u

end Desk

class WeakLaw [SiteCore] : Prop where
  exclude (m : Brief) (d : Desk m) : m.Valid → ¬d.Hire

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
