module

public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
public import OAI.MathematicalPhysics.NewtonianGravity.One.TerminalSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.OuterDefs

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Three (Dim)
open Geographic
open Filter NC
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

@[expose] section

/-- One half (from its terminal to the middle), at fixed panel. -/
@[ext]
structure Half (P : Problem) (s : Side) where
  q : P.Query
  p : Panel P.D

variable {P : Problem} {s : Side}

namespace Half

/-- Energy (encounter units), angular level (flight units), seat, ticket. -/
abbrev Args (D : Dim) := View D (Ticket D.d)

namespace Args
variable {D : Dim} (x : Args D)

abbrev c := x.2.1.2
abbrev ticket := x.2.2

end Args

variable (h : P.Half s)

abbrev r := h.q.enc h.p
abbrev dispatch := h.q.dispatch h.p s
abbrev tip := h.p.tip s

/-- Query for the departure end of the containing flight (common units). -/
def dep : P.Query := if s = .future then h.q else h.q.prev

/-- Gains from departure units to own units. -/
def gain : Gain := if s = .future then (1, 1) else h.dep.gain

/-- Scaled number of revolutions, departure units. -/
def count (n : ℕ) : ℝ := n / h.dep.L

/-! ### Straight data and references -/

/-- Circular momentum magnitude at the reference, own encounter units. -/
def circ := P.t.circ P.m h.q.site h.q.y 0 (h.q.vel s)

/-- Reference apocenter data, own encounter units (before acting by `g`). -/
irreducible_def refEllipse : Ray P.D.d :=
  let r := (h.tip.rays h.q.sign (h.r.w₀.I / h.circ)).2
  (r.1, h.circ • r.2)

def ticket : Ticket P.D.d := (h.q.vel s, Ell.read h.refEllipse)

def ref (g : Gr P.D.d) : Args P.D := (0, (0, Seat.center _ g), h.ticket)

def refCount (g : Gr P.D.d) : ℝ := g.zeta * h.dep.ω / 2

/-- Local spinor at reference; uses the individual pole from this half,
but the level longitude of the incoming tip (as for the installed common spinor). -/
irreducible_def spin : Spinor P.D.d :=
  (2 * Real.sqrt h.r.w₀.I) • Spinor.yaw (h.p.tip .past).level (Spinor.meridian h.tip.pole)

/-- Synthetic sticking sites (exterior angular momentum put equal to target
total angular momentum). Own flight units. -/
def y (x : Args P.D) : Y P.D.Ext P.D.d :=
  makeY h.q.y x.c.xi x.c.gr x.2.1.1

/-- Split with velocity from ticket, propagate. Departure flight units. -/
def sites (u : ℝ) (x : Args P.D) : Y (Option P.D.Ext) P.D.d :=
  Y.atCount P.sep P.κ (h.gain.2 ^ 2 * x.1) (s.time u)
    (Y.split P.sep h.q.site (Y.scale h.gain.1 h.gain.2 (h.y x)) 0
      ((h.gain.2 * x.c.gr.sigma) • x.c.gr.Q x.ticket.1))

abbrev Ellipse (d : ℕ) := V (d-1) × V (d-1)

/-- Synthetic apocenter data in local axes (rotation and velocity similarity
removed; the same axes as the ticket). -/
def ellipse (x : Args P.D) : Ray P.D.d :=
  Ell.put (h.spin + x.c.beta).J x.ticket.1 x.ticket.2

/-- Synthetic apocenter displayed in departure encounter units. -/
def showEllipse (x : Args P.D) : Ellipse P.D.d :=
  let e := h.ellipse x
  let g := x.c.gr
  Middle.coords (g.Q e.1, (h.gain.2 * g.sigma)⁻¹ • g.Q e.2)

/-- Undo group frame and velocity similarity, read apocenter in angular
momentum coordinates. -/
def unshow {d : ℕ} (g : Gr d) (w : Ellipse d) : Biv d × ℝ :=
  let e := stereo ((Center.toQP d).symm w)
  Ell.encode (g.R e.1, g.sigma • g.R e.2)

/-- Straight prediction at (half-)count `u`. Middle is in common
departure units; terminal inputs in own units. -/
def straight (u : ℝ) (x : Args P.D) : Middle P.D.Ext P.D.d :=
  (h.sites u x, h.showEllipse x)

/-! ### The actual half-flight -/

/-- Triple units computed ballistically with synthetic sites;
in local axes as above. -/
def localUnits (x : Args P.D) : Triple.Scale :=
  let u := P.t.units P.m h.q.site (h.y x) x.1
  (u.mass, u.speed / x.c.gr.sigma)

/-- Ticket-to-terminal chart. -/
def look (x : Args P.D) : Look P.D.d :=
  P.t.request P.m h.q.site s h.q.sign (h.localUnits x)
    (Spinor.yaw (h.p.angle s) (h.spin + x.c.beta)) x.ticket

def call (x : Args P.D) : Call P.D := (x.1, x.2.1, h.look x)

/-- Reading in virtual coordinates. -/
irreducible_def z (x : Args P.D) : P.D.Z := h.dispatch.z (h.call x)

def virt (x : Args P.D) : View P.D P.D.Z := (x.1, x.2.1, h.z x)

theorem card_call (x : Args P.D) : h.dispatch.card (h.call x) = h.virt x := by
  rw [virt, z_def]
  rfl

/-- Terminal cut map, on virtual coordinates. Physical. -/
abbrev state := h.dispatch.state

irreducible_def flight (n : ℕ) (x : Args P.D) : K.Out P.D.Ext P.D.d :=
  K.fly P.t P.m h.q.site s h.q.L n (h.dispatch.launch (h.call x))

/-- Signed duration in own flight units. -/
def duration (n : ℕ) (x : Args P.D) : ℝ := (h.flight n x).2

/-- Physical endpoint (middle). -/
irreducible_def endpoint (n : ℕ) (x : Args P.D) : P.D.State :=
  similarity h.q.V⁻¹ (P.t.write P.m h.q.L⁻¹ (h.flight n x).1)

/-- Reading in middle coordinates (used for matching). -/
irreducible_def middle (n : ℕ) (x : Args P.D) : Middle P.D.Ext P.D.d :=
  P.t.report P.m h.dep.L h.dep.V (h.endpoint n x)

/-- Ticket derivative of the virtual-coordinate reading. -/
def dz (x : Args P.D) : Ticket P.D.d →L[ℝ] P.D.Z :=
  fderiv ℝ (fun t => h.z (x.1, x.2.1, t)) x.ticket

/-! ### Interface -/

open scoped RealInnerProductSpace

/-- Pointwise truths near a reference. `called` enables using all cut conclusions
of Terminal (e.g., `StateOK` and passage to/from processor). Reset formulas
remove fixed rotation and velocity similarity as given by `g`. -/
structure Exact (g : Gr P.D.d) (x : Args P.D) : Prop where
  unshow_eq : unshow x.c.gr (h.showEllipse x) =
    h.gain.2⁻¹ • (Ell.mom (h.spin + x.c.beta).J x.ticket.1 x.ticket.2,
      ⟪axis _ 0, x.ticket.2⟫)
  called : h.call x ∈ h.dispatch.good
  reset_z : h.z (g.resetView x) = h.z x

/-- Physical truths along actual half flight. -/
structure Valid (g : Gr P.D.d) (x : Args P.D) (n : ℕ) : Prop where
  good : P.t.Good P.m (h.endpoint n x)
  axis_ne : (P.t.binary P.m (h.endpoint n x)).n ≠ -axis _ 0
  H : P.m.H (h.endpoint n x) = x.1 * h.q.V ^ 2
  J : P.m.J (h.endpoint n x) = (h.q.L / h.q.V) • x.2.1.1
  portion : K.Portion P.t P.m h.q.site s h.q.L h.dispatch.permit.C (h.duration n x)
    (similarity h.q.V (h.state (h.virt x))) (similarity h.q.V (h.endpoint n x))
  reset : h.endpoint n (g.resetView x) =
    similarity g.sigma (rotatePhase g.R (h.endpoint n x))
  /-- Section change of variables before angular conditioning (cf. §J.6). -/
  density : Middle.density P.D.Ext P.D.d h.dep.L h.dep.V *
      jac (fderiv ℝ (fun a => h.middle n (x.1, a)) x.2) =
    (h.r.fullFactor * h.r.rho x.1 x.2.1.1 x.c) * jac (h.dz x)

end Half

namespace Half

def box (d : ℕ) := Metric.closedBall (gb d) 0.02

variable {α : Type}

/-- A family tending to late scenarios. -/
structure Active (l : Filter α) (h : α → P.Half s) : Prop where
  query : Tendsto (fun i => (h i).q) l P.queries
  panel : ∀ᶠ i in l, (h i).p ∈ Set.range (h i).q.panel

abbrev Aware (S : Late P.Outer α) (h : α → P.Half s) :=
  Problem.Aware S (fun i => (h i).q) (fun i => (h i).p)

variable (l : Filter α) (h : α → P.Half s) (g : α → Gr P.D.d) (x : α → Args P.D) (n : α → ℕ)

abbrev scale := fun i => (h i).q.a

/-- Inputs near a reference on the encounter microscale. -/
structure Near : Prop where
  active : Active l h
  mem : ∀ᶠ i in l, g i ∈ box P.D.d
  tiny : Tiny l (scale h) (fun i => x i - (h i).ref (g i))

/-- Scaled half-count near half of the reference winding. -/
def CountNear : Prop :=
  Tiny l (scale h) (fun i => (h i).count (n i) - (h i).refCount (g i))

structure Estimates : Prop where
  exact : ∀ᶠ i in l, (h i).Exact (g i) (x i)
  dz : ModIso l (scale h) (fun i => (h i).dz (x i))
  z : Tame 3 l (scale h) x (fun i => (h i).z)
  showEllipse : Tame 3 l (scale h) x (fun i => (h i).showEllipse)
  unshow : Tame 3 l (scale h) (fun i => ((x i).c.gr, (h i).showEllipse (x i)))
    (fun _ p => unshow p.1 p.2)
  straight : Tame 3 l (scale h) (fun i => ((h i).refCount (g i), x i))
    (fun i p => (h i).straight p.1 p.2)

structure FlightEstimates : Prop where
  valid : ∀ᶠ i in l, (h i).Valid (g i) (x i) (n i)
  middle : Tame 3 l (scale h) x (fun i => (h i).middle (n i))
  error : Tame 3 l (scale h) x
    (fun i z => (h i).middle (n i) z - (h i).straight ((h i).count (n i)) z)
    (fun i => (h i).q.L⁻¹)
  duration : Tiny l (scale h) (fun i =>
    (h i).duration (n i) (x i) - s.time ((g i).timeFactor * (h i).q.ownTime s / 2))

end Half

/-- Ellipse agreement on matched references. -/
def AgreeEllipse (h : P.Half .future) (h' : P.Half .past) : Prop :=
  ∀ g ∈ Half.box P.D.d, h.showEllipse (h.ref g) = h'.showEllipse (h'.ref g)

/-- Interface: half flights suitable for joining. -/
structure GoodHalf (P : Problem) : Prop where
  agree : ∀ᶠ q in P.queries, ∀ ζ, AgreeEllipse ⟨q, q.panel ζ⟩ ⟨q.next, q.next.panel ζ⟩
  ticket {s α} {l : Filter α} {h : α → P.Half s} :
    Half.Active l h → OuterBound l (fun i => (h i).q.o) (fun i => (h i).ticket)
  estimates {s α} {l : Filter α} {h : α → P.Half s} {g x} :
    Half.Near l h g x → Half.Estimates l h g x
  flight {s α} {l : Filter α} {h : α → P.Half s} {g x n} :
    Half.Near l h g x → Half.CountNear l h g n → Half.FlightEstimates l h g x n
  cheap_ticket {s α} {S : Late P.Outer α} {h : α → P.Half s} :
    Half.Aware S h → Half.Active S.l h → Cheap S (fun i => (h i).ticket)
  cheap_z {s α} {S : Late P.Outer α} {h : α → P.Half s} {g x} :
    Half.Aware S h → Half.Near S.l h g x → Cheap S x →
    Cheap S (fun i => (h i).z (x i))
  cheap_middle {s α} {S : Late P.Outer α} {h : α → P.Half s} {g x n} :
    Half.Aware S h → Half.Near S.l h g x → Half.CountNear S.l h g n →
    Cheap S x → Free S n → Cheap S (fun i => (h i).middle (n i) (x i))

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
