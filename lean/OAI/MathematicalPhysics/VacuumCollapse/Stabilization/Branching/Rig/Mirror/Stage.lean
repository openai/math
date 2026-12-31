module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNHingeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Force
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# The two placement challenges

This is part of assembling the pulse placements and station design
(Xl; Na, Nb, Ni). We set up some common vocabulary:

* a finite design brief at fixed calibration parameters;
* space for a second stage after the strong placement;
* a barrier (by contradiction) for solving a calibration problem.

The latter encapsulates freedom in surgery. Once a placement is
available we don't ask it to supply the rank conditions at successful
programs directly; we will make small perturbations of the placement.
In the challenge, we are given a would-be family of responses blocking
degree success under this freedom.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Set
open Cal SmoothBranching.Hb SmoothBranching.Geometry SmoothBranching.Bichar

/-! ## Input and success conditions -/

structure Brief where
  φ : Farm
  π : Plan
deriving Inhabited

namespace Brief

variable (m : Brief)

abbrev c := m.π.circuit
abbrev θ := m.φ.θ

structure Valid [SiteCore] : Prop where
  farm : m.φ.Valid
  J : m.π.design.J = m.θ.J
  design : m.π.design.Good m.c m.θ.Λ

def job (t : Tier) (p : ℕ) : Job :=
  ⟨m.c, m.π.design, t, Cyl.shift p, m.θ.a, false⟩

/-- Regularity level offered throughout a challenge. -/
def order : ℕ :=
  m.φ.j + 100000 * (m.θ.J + m.θ.a + 1)

end Brief

/-- Program calibration, not including spin separation. -/
structure Marked (m : Brief) (t : Tier) (s : Shell) (q : Program) : Prop where
  marks : IsMarked (m.job t s.p) s.i q
  geo : MarkedGeo m.c s.P Sector.R s.i s.sheet s.src s.sink q
  crossing : t = .top → ClearCrossing m.c s.P s.i s.sheet q

/-- Selected observations are in usable space. This suffices both for
  ports and (before the second stage) room at logic events. -/
structure Spare (c : Code.Circuit) (g : Met) (q : Program) (W : Set (V 4)) : Prop where
  logic : ∀ k ∈ c.emitters, logicEvent q.knob k ∈ W
  link : ∀ l ∈ c.links, q.event (.link l) ∈ W
  bridge : ∀ i ∈ c.nodes, ∃ t, q.bridgePoint g i t ∈ W

lemma Spare.mono {c : Code.Circuit} {g : Met} {q : Program} {W W' : Set (V 4)}
    (h : Spare c g q W) (hs : W ⊆ W') : Spare c g q W' where
  logic _ hk := hs (h.logic _ hk)
  link _ hl := hs (h.link _ hl)
  bridge _ hi := (h.bridge _ hi).imp fun _ ht => hs ht

/-! ## Strong-stage space condition -/

/-- Hinge emitters suitable for the second stage. -/
def Hinges (m : Brief) (s : Shell) (q : Program) (U : Set (V 4)) : Prop :=
  ∀ i ∈ m.c.nodes, ∃ v : Vertex, v.x ∈ U ∧
    Hinge m.θ.Λ s.P s.i (q.bridge i) v ∧ IsRound (s.i v.x) (v.E.col 0) 0.0001

lemma Hinges.mono {m : Brief} {s : Shell} {q : Program} {U U' : Set (V 4)}
    (h : Hinges m s q U) (hs : U ⊆ U') : Hinges m s q U' :=
  fun i hi => (h i hi).imp fun _ hv => ⟨hs hv.1, hv.2⟩

/-- Space for hinges amidst existing holes, with spare observations
  outside both sets of reserved holes. We work with the *union*
  `Y` of old centers `X` and new centers, all echoes included. -/
structure Board (m : Brief) (b w : ℝ) (X Y : Set (V 4)) (s : Shell) (q : Program) :
    Prop where
  subset : X ⊆ Y
  periodic : Function.Periodic (· ∈ Y) (tx s.P 0)
  tube : ∀ y ∈ Y, rad (sp y) < w
  separated : Y.Pairwise (fun y z => b ^ 500 < dist y z)
  spare : Spare m.c s.i q {z | rad (sp z) < w ∧ ∀ y ∈ Y, b ^ 500 < dist z y}
  hinges : Hinges m s q (Y \ X)

/-! ## Perturbation barrier -/

/-- Family of responses to a compact request on a subset of `X`.
    For compatibility we reserve the pin coordinate: in SB with
    pinning we would only track responses where the pin test succeeds.
    `σ` projects to the requests. -/
structure Bad (X : Type) where
  T : Set Param
  σ : Param → X
  shell : Param → Shell

namespace Bad

variable {X : Type} (d : Bad X)

/-- Pullback of `T` to the box. -/
def total {E : Type} (Q : Set E) (e : E → X) : Set (E × Param) :=
  {u | u.1 ∈ Q ∧ u.2 ∈ d.T ∧ d.σ u.2 = e u.1}

def box {Y : Type} (B : Set Y) : Set (ℝ × Y) :=
  Icc (-1) 1 ×ˢ B

variable [TopologicalSpace X]

/-- Continuation in the box, avoiding a proposed closed
    family of successes. This is needed on finite-dimensional boxes
    even if the original requests are higher dimensional. -/
def Stop (K : Set X) (pin : X → ℝ) (P : X → Shell → Program → Prop) : Prop :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (B : Set Y), B.Nonempty → IsCompact B → Convex ℝ B →
    ∀ e : ℝ × Y → X, ContinuousOn e (box B) → MapsTo e (box B) K →
      (∀ x ∈ box B, pin (e x) = x.1) →
      ∀ W, (∃ C, IsClosed C ∧ W = d.total (box B) e ∩ C) →
      ∀ q, ContinuousOn q W → (∀ u ∈ W, P (e u.1) (d.shell u.2) (q u)) →
      ∃ (A : Set (ℝ × Y)), A ⊆ box B ∧ Force A B Prod.snd ∧
        ∃ f, ContinuousOn f A ∧ MapsTo f A d.T ∧
          ∀ x ∈ A, d.σ (f x) = e x ∧ (x, f x) ∉ W

structure Legal [SiteCore] (φ : Farm) (r : ℝ) (p n : ℕ) (K : Set X)
    (pin : X → ℝ) (P : X → Shell → Program → Prop) : Prop where
  maps : MapsTo d.σ d.T K
  cont : ContinuousOn d.σ d.T
  period : ∀ t ∈ d.T, (d.shell t).p = p
  header : ∀ t ∈ d.T, Header φ r (d.shell t)
  tracks : Tracks n d.T (Shell.g ∘ d.shell)
  tracks_f : Tracks n d.T (Shell.f ∘ d.shell)
  stop : d.Stop K pin P

end Bad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
