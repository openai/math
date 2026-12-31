module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Storybook
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserPolarLocalSnapshot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.ReefSingular
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Interior iteration: interface

The iteration works on a single focus diamond at a time (`Cove`,
`Pier`). All operations work with finite histories (`Story`), and
all field arguments in the interface are **local** (variables z),
except for the force in a linearization. See Storybook for the
invariant `Run` and mixing and initialization laws.

We isolate as `Loom` the operations on histories used by the
interior session strategies. These work even for an ensemble of
diamonds parametrized by a large finite type (for instance), since
the underlying choices can all be made as ordinary deterministic
functions (`Spindle`). We also allow angular widths tending to
zero and geometry varying. Thus the iteration can be used both for
the SB construction and in the PRS problem.

* Seam for **stage** -- an order n divergence of the deleted
  equations is corrected in three stages. For the first two
  the iteration extends the run given sample tickets. Which
  tickets can be purchased is controlled by the relevant outer
  equations (and quartic feedback in the pinned case).
* Seam for **synchronizing** -- in addition to ordinary grid
  mixing we have special features when the focus is passive.
* **Evaluation** of histories meets the separate interface
  (Snapshot) for data at the designated wavelength.

The mechanism for the two faces, the low-order matching and the
quartic feedback matches that of [V] K. The sessions in which these
operations are used also handle the exact communication across edges.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Cove hiding diamond
open Polar.Stream (Past darkPhase darkWave)

/-! ## Outer bill

Reporting the remaining divergence (outer error) when entering a stage.
`R : Res` here means **one** log sample. Sampling the bill
`S : ℝ → Res` gives corresponding `R`s of guaranteed quality. -/

def charge (R : Res) (z : V 4) := circleMean fun θ ↦ R.2 (z, θ)

def wobble (i : Half) (R : Res) : WaveFn :=
  fun (z, θ) ↦ cap i (sp z) • (R.2 (z, θ) - charge R z)

/-- Stage-specific constraints. -/
structure OrderSlip (d : ℝ) (n : ℕ) (s : Stage) (R : Res) : Prop where
  parity : Parity d .ext n R
  continuous (z) : punct d z → Continuous (fun θ ↦ R.2 (z, θ))
  split (z) : punct d z → ∀ θ, R.2 (z, θ) = charge R z +
    wobble .back R (z, θ) + wobble .out R (z, θ)
  second : s = .b → ∀ z, punct d z → charge R z = 0 ∧ ∀ i, R.1 i z = 0
  low : n = 2 → ∀ z, punct d z → ∀ θ, R.2 (z, θ) = charge R z

def billMuted (d : ℝ) (P : ℝ → Prop) (R : Res) : Prop :=
  (∀ i, darkPhase d P (R.1 i)) ∧ darkWave d P R.2

namespace Cove

variable (c : Cove)

def crossCost (i : Half) (u v : WaveFn) (z : V 4) :=
  let g := c.base (c.chart z)
  intensity g (firstHarmonic u z) (firstHarmonic v z) •
    Reduced.emit g (grad (c.φ i) (c.chart z))

/-- Formula for the order two slip at entrance to stage A. -/
def pairCharge (k : Kind) (A : DomeAmp) (z : V 4) : Ten ℝ :=
  if k = .nonlinear then
    let piece i := c.crossCost i (c.flash i A) (c.flash i A) z
    (-1/2 : ℝ) • (piece .back + piece .out)
  else 0

end Cove

namespace Pier

structure Quote (p : Pier) (d : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (R : Hy Res) : Prop
    extends p.OuterSource d n R where
  slip : Ev (OrderSlip d n s R)
  mean : Axis p.cost d (fun z ↦ rz z ^ 2 • charge R z)
  signal (i) : p.Signal i p.cost d n (wobble i R)
  low : n = 2 → s = .a → Ev (∀ z, punct d z →
    charge R z = p.c.pairCharge k A z ∧ ∀ i, R.1 i z = 0)

structure Bill (p : Pier) (d : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (f : Hy MeanFn) (bg H : Hy Story) (S : Hy (ℝ → Res)) : Prop where
  poly : ∃ m : ℕ, Ev (P1 m S)
  image : Ev (Image d .ext n (p.c.active k f bg H) S)
  quote (ℓ : ℝ) : p.Quote d k n s A (S ℓ)
  wave (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away z →
    Ev (∀ θ, Trace n (fun b ↦ (p.c.active k f bg H b).2 (z, θ)) (fun ℓ ↦ (S ℓ).2 (z, θ)))
  muted {P : Hy (ℝ → Prop)} : p.Blackout d k f P H → Ev (∀ ℓ, billMuted d P (S ℓ))

end Pier

/-! ## Outer tickets

Over one log sample, these are valid increments of the active story.
For each ticket, the outer linearized deletion at order n must be `-R`,
leaving possibly a purely oscillatory extra if about to enter stage B
past row two. -/

def loosen (n : ℕ) (s : Stage) := s = .a ∧ slack n

def debit (R : Res) (_ : ℝ) : Frames
  | .ext => -R
  | .int => 0

namespace Pier

/-- Relative to linearization story X.
In nonlinear sessions X is the active story of the run itself. -/
structure Ticket (p : Pier) (d : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (X : Hy Story) (R : Hy Res) (D : Hy Story) : Prop where
  fit : p.Fit d (rating k) D
  shift : k = .nonlinear → p.Shift d n D
  faint : Ev (Faint d 3 D)
  solves : Ev (p.c.Solves d False (loosen n s) n X D (debit R))

end Pier

/-! ## Through sources and purchases -/

abbrev SkyFace := SkyPt → ℝ

/-- Regular Cartesian. -/
def Clear (β : Budget) (d : ℝ) (g : Hy MeanFn) :=
  ∀ z : Hy (V 4), Ev (Polar.diamond d z) → TameAt β g z

structure Halo (β : Budget) (d : ℝ) (v : Hy MeanFn) : Prop where
  axis : Axis β d v
  gone (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away z → Ev (v z = 0)

/-- Explicit split mean and pair of phase increments. -/
structure OrderForm where
  g : MeanFn
  v : MeanFn
  ψ : Phases

abbrev OrderForm.u (m : OrderForm) := m.g + m.v

def darkMean (d : ℝ) (P : ℝ → Prop) (g : MeanFn) :=
  ∀ z, Polar.diamond d z → P (z 0) → g z = 0

def unlit (d : ℝ) (P : ℝ → Prop) (m : OrderForm) :=
  darkMean d P m.g ∧ darkMean d P m.v ∧ ∀ i, darkPhase d P (m.ψ i)

namespace Cove

variable (c : Cove)

/-- Eikonal linearization due to local fields. -/
def eikOp (i : Half) (u : MeanFn) (ψ : PhaseFn) (z : V 4) :=
  c.phaseOp i ψ z + c.h (c.φ i) (u ∘ c.toChart) (c.chart z)

def ClearsPhase (d : ℝ) (R : Res) (m : OrderForm) : Prop :=
  ∀ i z, punct d z → c.eikOp i m.u (m.ψ i) z = -R.1 i z

def ClearsMean (d : ℝ) (R : Res) (m : OrderForm) : Prop :=
  ∀ z, punct d z → c.bar m.u z = -charge R z

abbrev beam := c.stream .out

/-- Effective cost of a pinned phase increment. -/
def ClearsPressure (d : ℝ) (A : DomeAmp) (R : Res) (m : OrderForm)
    (B : Screen) : Prop :=
  ∀ z, punct d z →
    lorOK (c.base (c.chart z)) (grad (c.φ .out) (c.chart z))
      (firstHarmonic (c.beam B) z) ∧
    c.bar m.u z =
      -charge R z + c.crossCost .out (c.flash .out A) (c.beam B) z

def ClearsWave (d : ℝ) (R : Res) (w : Half → WaveFn) : Prop :=
  ∀ i z, punct d z → ∀ θ, c.waveOp i (w i) z θ = -wobble i R (z, θ)

end Cove

structure ThroughSource where
  F : MeanFn
  v : MeanFn

namespace Pier

structure Shim (p : Pier) (β : Budget) (d : ℝ) (R : Hy Res)
    (q : Hy ThroughSource) : Prop where
  clear : Clear β d q.F
  halo : Halo β d q.v
  add : Ev (∀ z, punct d z → p.c.bar q.v z + q.F z = -charge R z)
  away (z : Hy (V 4)) : Ev (Polar.diamond d z) → Away z → Ev (q.F z = -charge R z)

structure InOrder (p : Pier) (d : ℝ) (y : Hy SkyFace)
    (m : Hy OrderForm) : Prop where
  clear : Clear p.cost d m.g
  halo : Halo p.cost d m.v
  face : DomeTame p.cost d y
  phase (i) : Axis p.cost d (fun z ↦ (m.ψ i z - y (p.c.origin i z)) / rz z)

end Pier

/-- An interior correction carrying also a screen polynomial. -/
structure Message where
  D : Story
  B : ℝ → Screen

namespace Cove

def band (B : Screen) (t : ℝ) (k : ℤ) (x : V 3) :=
  harmon k (fun θ ↦ B ((t,dir x),θ))

def feather (y : SkyFace) : SkyFace :=
  fun u ↦ cap .out u.2 * y u

/-- The probe for the quartic law; no nontriviality hypothesis. -/
def Tested (c : Cove) (d : ℝ) (A : DomeAmp) (y : SkyFace) (B : Screen) :=
  ∀ t, |t| < d → ∃ U, Quart.Full (c.axisFrame t) (domeSlice A t)
    (domeSlice (feather y) t) (band B t 1) U

/-- Read logarithmic outgoing profile. -/
def replay (c : Cove) (n : ℕ) (B : ℝ → Screen) : Story :=
  fun b ↦ b^n • song (c.beam (B (Real.log b)))

end Cove

def outerMean (n : ℕ) (m : OrderForm) : Story := note n (m.u, m.ψ, 0)

def bothWaves (n : ℕ) (w : Half → WaveFn) : Story :=
  note n (song (w .back + w .out))

namespace Pier

structure Shower (p : Pier) (d : ℝ) (n : ℕ) (B : Hy (ℝ → Screen)) : Prop where
  poly : ∃ m : ℕ, Ev (P1 m B)
  screen (ℓ : ℝ) : p.ScreenOK p.cost d n (B ℓ)

/-- A pin response can be prepared before verifying any equations,
so also in a larger diamond. It tells us exactly which wave to test for
pressure and how it was produced by the quartic probe.

`ticket` is conditional: if the mean bill (at entrance to A) requires a
drive which we meet **including the pressure feedback**, and we cover
the phase bill, the pin response gives a ticket. These requirements for
a ticket on d₀ apply just there. -/
structure TestedPin (p : Pier) (d : ℝ) (n : ℕ)
    (A : Hy DomeAmp) (bg : Hy Story) (m : Hy OrderForm)
    (y : Hy SkyFace) (x : Hy Message) : Prop where
  shower : p.Shower d 3 x.B
  tested (ℓ : ℝ) : Ev (p.c.Tested d A y (x.B ℓ))
  seen : p.Seen d x.D (outerMean n m + p.c.replay (n-1) x.B)
  ticket {d₀ : ℝ} {R : Hy Res} :
    p.Range d₀ → d₀ ≤ d → Ev (OrderSlip d₀ n .a R) →
    Ev (p.c.ClearsPhase d₀ R m) →
    (∀ ℓ : ℝ, Ev (p.c.ClearsPressure d₀ A R m (x.B ℓ))) →
    p.Ticket d₀ .pin n .a bg R x.D

/-- Advance with an increment. -/
structure Advance (p : Pier) (d : ℝ) (k : Kind) (n : ℕ) (s : Stage)
    (A : Hy DomeAmp) (f : Hy MeanFn) (bg H D : Hy Story) : Prop where
  run : p.Run d k (s.nextRow n) s.next A f bg (H + D)
  shift : k = .nonlinear → p.Shift d n D

/-- Stage C correction. No bill, new screen polynomial (zero for row two). -/
structure Hem (p : Pier) (d : ℝ) (k : Kind) (n : ℕ)
    (A : Hy DomeAmp) (f : Hy MeanFn) (bg H : Hy Story) (x : Hy Message) : Prop where
  advance : p.Advance d k n .c A f bg H x.D
  shower : p.Shower d n x.B
  seen : p.Seen d x.D (p.c.replay n x.B)
  low : n = 2 → Ev (x.B = 0)

end Pier

/-! ## Passive amendment -/

structure Amendment where
  D : Story
  ψ : ℝ → Phases

def Cove.meanTarget (c : Cove) (d : ℝ) (n : ℕ) (g : ℝ → MeanFn) :=
  ∀ z, Polar.diamond d z → Weak n (fun b ↦
    Reduced.form.resid
      (c.param (c.chart z), j2 (c.base + g b ∘ c.toChart) (c.chart z)))

namespace Pier

structure Amends (p : Pier) (d : ℝ) (n : ℕ) (H : Hy Story)
    (f : Hy (ℝ → MeanFn)) (m : Hy Amendment) : Prop where
  dry : p.Dry d (n+1) (H + m.D)
  shift : p.Shift d n m.D
  mean : Ev (∀ b, (m.D b).1 = f b)
  seen : p.Seen d m.D (fun b ↦ (f b, b^n • m.ψ (Real.log b), 0))
  poly : ∃ k : ℕ, Ev (P1 k m.ψ)
  phase (ℓ : ℝ) (i) : Axis p.cost d (m.ψ ℓ i)
  odd : Odd n → Ev (m.ψ = 0)

end Pier

/-! ## Operations

Every operation returning new raw data is an ordinary function.
This matters for simultaneous iteration on many diamonds and for matching
solutions along a common part of separately constructed histories. -/

/-- Input physical scales together with local geometry. -/
structure Bed where
  c : Cove
  K : ℝ
  spread : ℝ

def Pier.bed (p : Pier) : Hy Bed := ⟨p.c, p.ω.K, p.spread⟩

/-- d = input size, e = output size when shrinking. -/
class Spindle where
  kick (w : Bed) (d e : ℝ) (A : DomeAmp) : Story
  bill (d : ℝ) (n : ℕ) (r : ℝ → Res) : ℝ → Res
  shim (w : Bed) (slim : Bool) (d e : ℝ) (R : Res) : ThroughSource
  free (n : ℕ) (m : OrderForm) : Story
  pin (w : Bed) (d e : ℝ) (n : ℕ) (bg : Story) (m : OrderForm) : Message
  driven (n : ℕ) (v : Half → WaveFn) : Story
  hem (w : Bed) (d e : ℝ) (k : Kind) (n : ℕ) (f : MeanFn) (bg H : Story) : Message
  amend (w : Bed) (d e : ℝ) (n : ℕ) (H : Story) (f : ℝ → MeanFn) : Amendment

namespace Pier

abbrev tab [Spindle] (p : Pier) (d : ℝ) (k : Kind) (n : ℕ)
    (f : Hy MeanFn) (bg H : Hy Story) : Hy (ℝ → Res) :=
  Spindle.bill d n (p.c.active k f bg H)

structure Tighten (p : Pier) (d e : ℝ) : Prop where
  hall : p.Hall d
  range : p.Range e
  lt : e < d

variable {p : Pier} {d e : ℝ}

lemma Tighten.inner (g : p.Tighten d e) : p.Hall e := ⟨g.hall.core, g.range⟩

def fee (p : Pier) (slim : Bool) := if slim then p.ω.slim else p.cost

end Pier

open Spindle

/-- Interior iteration for one focus. -/
class Loom [Spindle] : Prop where
  launch {p : Pier} {d e : ℝ} {A : Hy DomeAmp} :
    p.Tighten d e → p.Rune p.cost d A →
    let H : Hy Story := kick p.bed d e A
    p.Built e 2 A H ∧ p.Shift e 1 H ∧ p.Seen e H (note 1 (song (p.c.dawn A)))
  report {p : Pier} {d k n s} {A : Hy DomeAmp} {f : Hy MeanFn} {bg H : Hy Story} :
    p.Hall d → p.Run d k n s A f bg H → s ≠ .c →
    p.Bill d k n s A f bg H (p.tab d k n f bg H)
  zero_bill (d : ℝ) (n : ℕ) : bill d n 0 = 0

  /-- Halo split. Use slim = true at the low row for SB. -/
  through_source {p : Pier} {d e k n} {A : Hy DomeAmp} {f : Hy MeanFn} {bg H : Hy Story}
      (slim : Bool) (ℓ : ℝ) :
    p.Tighten d e → p.Run d k n .a A f bg H →
    (slim = true → n = 2 ∧ p.Rune p.ω.slim d A) →
    let R : Hy Res := p.tab d k n f bg H ℓ
    let q : Hy ThroughSource := shim p.bed slim d e R
    p.Shim (p.fee slim) e R q ∧
    ∀ P : Hy (ℝ → Prop), p.Blackout d k f P H →
      Ev (darkMean e P q.F ∧ darkMean e P q.v)

  free_ticket {p : Pier} {d k n} {X : Hy Story} {R : Hy Res} {m : Hy OrderForm} :
    p.Hall d → p.Fit d 2 X → 2 ≤ n → Even n →
    Ev (OrderSlip d n .a R) →
    p.InOrder d 0 m → Ev (p.c.ClearsPhase d R m) → Ev (p.c.ClearsMean d R m) →
    p.Ticket d k n .a X R (free n m) ∧ p.Seen d (free n m) (outerMean n m) ∧
    ∀ P : Hy (ℝ → Prop), Ev (unlit d P m) → p.Dark d P (free n m)

  pin_ticket {p : Pier} {d e n} {A : Hy DomeAmp} {bg : Hy Story}
      {m : Hy OrderForm} {y : Hy SkyFace} :
    p.Tighten d e → p.Built d (n+1) A bg → 4 ≤ n → Even n →
    p.InOrder d y m →
    let x : Hy Message := pin p.bed d e n bg m
    p.TestedPin e n A bg m y x ∧
    ∀ P : Hy (ℝ → Prop), Ev (Past P) → Ev (unlit d P m) → p.Dark e P x.D

  driven_ticket {p : Pier} {d k n} {X : Hy Story} {R : Hy Res} {w : Hy (Half → WaveFn)} :
    p.Hall d → p.Fit d 2 X → 3 ≤ n →
    Ev (OrderSlip d n .b R) →
    (∀ i, p.Broadcast i p.cost d n (w i)) → Ev (p.c.ClearsWave d R w) →
    p.Ticket d k n .b X R (driven n w) ∧ p.Seen d (driven n w) (bothWaves n w) ∧
    ∀ P : Hy (ℝ → Prop), Ev (∀ i, darkWave d P (w i)) → p.Dark d P (driven n w)

  /-- Stage C always succeeds, after a strict shrinking. -/
  finish {p : Pier} {d e k n} {A : Hy DomeAmp} {f : Hy MeanFn} {bg H : Hy Story} :
    p.Tighten d e → p.Run d k n .c A f bg H →
    (k ≠ .nonlinear → p.Built d (n+1) A bg) →
    let x : Hy Message := hem p.bed d e k n f bg H
    p.Hem e k n A f bg H x ∧
    ∀ P : Hy (ℝ → Prop), p.Blackout d k f P H → p.Dark e P x.D

  passive {p : Pier} {d e n} {H : Hy Story} {f : Hy (ℝ → MeanFn)} :
    p.Tighten d e → p.Dry d n H → Pier.Tweak p.ω (dia d) n f →
    Ev (p.c.meanTarget d (n+1) (fun b ↦ (H b).1 + f b)) →
    p.Amends e n H f (amend p.bed d e n H f)

  /-- Evaluation at actual small parameter. For residual accuracy
  see also `Pier.Run.focus`. -/
  stamp {p : Pier} {d j} {H : Hy Story} :
    p.Hall d → p.Fit d j H → p.Stamp d j (H p.a)
  nick {p : Pier} {d n} {H : Hy Story} :
    p.Hall d → p.Shift d n H → p.Nick d n (H p.a)
  glint {p : Pier} {d n} {A : Hy DomeAmp} {H : Hy Story} :
    p.Hall d → p.Built d n A H → p.Glint d (p.c.dawn A) (H p.a)

  /-- Change of actual small parameter for rebasing. -/
  nearby {p : Pier} {d} {H : Hy Story} {b : Hy ℝ} :
    p.Hall d → p.Reg d H → Ev (bOK p.a b) → b - p.a ≺[p.ω.poly] 1 →
    ∀ (x : Hy (V 4)), Ev (x ∈ p.c.diamond d) → ∀ θ : Hy ℝ,
      ‖p.c.cam b (H b) θ x - p.c.cam p.a (H p.a) θ x‖ ≺[p.ω.poly] 1

/-! ## Using tickets -/

variable {p : Pier} {d e : ℝ} {k : Kind} {n : ℕ} {s : Stage}

namespace Pier

lemma Ticket.mono {X : Hy Story} {R : Hy Res} {D : Hy Story} (t : p.Ticket d k n s X R D) (hd : e ≤ d) :
    p.Ticket e k n s X R D where
  fit := t.fit.mono hd
  shift h := (t.shift h).mono hd
  faint := t.faint.mono fun i ↦ i.mono hd
  solves := t.solves.mono fun i ↦ ⟨fun _ _ hz ↦ i.soft _ _ (hz.mono hd), i.aim.mono hd⟩

lemma Ticket.congr {X D X' D' : Hy Story} {R R' : Hy Res} (t : p.Ticket d k n s X R D)
    (x : Ev (X = X')) (r : Ev (R = R')) (h : Ev (D = D')) :
    p.Ticket d k n s X' R' D' where
  fit := t.fit.congr h
  shift a := (t.shift a).congr h
  faint := (t.faint.and h).mono fun ⟨i,e⟩ ↦ e ▸ i
  solves := by filter_upwards [t.solves,x,r,h] with i b x r h; rw [← x,← r,← h]; exact b

lemma Trial.replay [Reduced.ReducedAPI] (g : p.Hall d)
    {f : Hy MeanFn} {bg H D : Hy Story} (r : p.Trial d k f bg H)
    {I P : Prop} (hn : 1 ≤ n) {S : Hy (ℝ → Frames)}
    (hd : k = .nonlinear → p.Shift d n D)
    (a : Ev (Aim d I P n (p.c.active k f bg H) S))
    (b : Ev (p.c.Solves d I P n (canvas k bg H) D (-S))) :
    Ev (Aim d I P n (p.c.active k f bg (H+D)) 0) := by
  have u := r.canvas_fit.first.runs g
  by_cases hk : k = .nonlinear
  · subst k
    filter_upwards [g.shell,u,a,b,Reg.runs g (hd rfl)] with i g u a b v
    exact u.replay g hn v a b.aim
  · simp only [active, canvas, ite_eq_right hk] at u a b ⊢
    filter_upwards [g.shell,u,a,b,r.fit.reg.soft g] with i g u a b v
    exact u.replay_linear g v b.soft a b.aim

end Pier

def credit : Res →ₗ[ℝ] Frames where
  toFun r
  | .ext => r
  | .int => 0
  map_add' _ _ := by funext s; cases s; rfl; exact (add_zero _).symm
  map_smul' a _ := by funext s; cases s; rfl; exact (smul_zero a : a • (0:Res) = 0).symm

lemma debit_eq (R : Res) : debit R = fun _ ↦ -credit R := by
  funext _ s; cases s; rfl; exact (neg_zero).symm

lemma Cove.Faint.log {m : ℕ} {D : Fin (m+1) → Story}
    (h : ∀ i, Faint d n (D i)) : Faint d n (logmix D) := by
  have g (i) := (h i).smul (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)).weak_log
  convert! Faint.sum (s := Finset.univ) g using 1
  funext; rw [Finset.sum_apply]; rfl

namespace Pier

variable {X bg H K : Hy Story} {A : Hy DomeAmp} {f : Hy MeanFn}

lemma Trial.add (r : p.Trial d k f bg H) (h : p.Fit d (rating k) K) :
    p.Trial d k f bg (H+K) :=
  ⟨r.fit.add h, r.force, r.backdrop⟩

lemma step_ab (h : s ≠ .c) : s.nextRow n = n ∧ s.next ≠ .a := by
  cases s <;> simp [Stage.nextRow,Stage.next] at *

lemma step_progress {R : ℝ → Res} (a : Aim d False (loosen n s) n R 0) :
    Progress d n s.next R where
  order := a.order
  mid _ := a.outer.relax fun t ↦ t.2
  last e := Hit.next (a.outer.relax fun t ↦ by simp [t.1,Stage.next] at e)

/-- Stage A/B advance using tickets at sufficiently many log samples.
The bill need only have the right full outer image, e.g., we may use a
bill issued for a larger diamond. -/
theorem advance [Reduced.ReducedAPI] (g : p.Hall d) (r : p.Run d k n s A f bg H)
    (hs : s ≠ .c) {m} {S : Hy (ℝ → Res)}
    (poly : Ev (P1 m S))
    (image : Ev (Image d .ext n (p.c.active k f bg H) S))
    {D : Hy (Fin (m+1) → Story)} (t : ∀ i : Fin (m+1), p.Ticket d k n s (canvas k bg H) (S i.val) (D i)) :
    p.Advance d k n s A f bg H (logmix D) := by
  have hd : k = .nonlinear → p.Shift d n (logmix D) :=
    fun hk ↦ shift_rule.log (fun i ↦ (t i).shift hk)
  refine ⟨?_, hd⟩
  rw [(step_ab hs).1]
  refine { r with
    toTrial := r.toTrial.add (fit_rule.log (fun i ↦ (t i).fit))
    progress := ?_
    luster := ?_
    armor := fun _ h ↦ ((step_ab (n:=n) hs).2 h).elim }
  · refine Ev.mono (r.toTrial.replay g (one_le_two.trans r.row)
      (I := False) (P := loosen n s) (S := fun ℓ ↦ credit (S ℓ)) hd ?_ ?_) step_progress
    · filter_upwards [r.progress,image] with i a w
      exact ⟨w.relax False.elim, a.order .int, False.elim⟩
    · have u : Ev (∀ i : Fin (m+1), p.c.Solves d False (loosen n s) n (canvas k bg H) (D i)
          (debit (S i.val))) :=
        eventually_all.mpr fun i ↦ (t i).solves
      filter_upwards [u, poly, g.shell, r.toTrial.canvas_fit.first.runs g] with i u poly g a
      refine Solves.mix g a (poly.map credit).neg fun j ↦ ?_
      exact debit_eq _ ▸ u j
  · have h : Ev (∀ i, Faint d 3 (D i)) :=
      eventually_all.mpr fun i ↦ (t i).faint
    filter_upwards [r.luster,h] with i a h
    rw [Luster,add_sub_right_comm]
    exact a.add (Faint.log h)

end Pier

lemma Image.cover {r S : ℝ → Res} (w : Image d .ext n r S) {P : Prop} {R : Res}
    (h₁ : ∀ z, punct d z → ∀ i ℓ, (S ℓ).1 i z = -R.1 i z)
    (h₂ : ∀ z, punct d z → ∀ ℓ, Slack P (fun θ ↦ (S ℓ).2 (z, θ) + R.2 (z, θ))) :
    Hit d .ext P n r (fun _ ↦ -R) where
  eik i z hz := (w.eik i z hz).congr' (fun _ ↦ rfl) (h₁ z hz i)
  residual z hz := ⟨_, h₂ z hz, fun θ ↦
    (Hit.wave w z θ hz).congr' (fun _ ↦ rfl) fun _ ↦ by
      rw [add_comm _ (R.2 _), Prod.snd_neg, Pi.neg_apply, neg_add_cancel_left]⟩

lemma OrderSlip.mono {R} (h : OrderSlip d n s R) (hd : e ≤ d) :
    OrderSlip e n s R where
  parity := ⟨fun hn i z hz ↦ h.parity.odd hn i z (hz.mono hd),
    fun z θ hz ↦ h.parity.wave z θ (hz.mono hd)⟩
  continuous z hz := h.continuous z (hz.mono hd)
  split z hz := h.split z (hz.mono hd)
  second a z hz := h.second a z (hz.mono hd)
  low a z hz := h.low a z (hz.mono hd)

namespace Pier

lemma Ticket.zero [Reduced.ReducedAPI] (g : p.Hall d) {X : Hy Story} (x : p.Fit d 2 X)
    {R : Hy Res} (h : Ev (OrderSlip d n s R)) (a : (s = .a ∧ Odd n) ∨ (s = .b ∧ n = 2)) :
    p.Ticket d k n s X R 0 where
  fit := .zero
  shift _ := .zero
  faint := .of_forall Faint.zero
  solves := by
    filter_upwards [h, g.shell, x.first.runs g] with i h g x
    have z : p.c.Solves d False False n X 0 0 := .zero g x
    refine ⟨z.soft, Image.cover z.aim.outer ?_ ?_, z.aim.inner, False.elim⟩
    · intro z hz i _
      rcases a with ⟨_,hn⟩ | ⟨hs,_⟩
      · rw [h.parity.odd hn i z hz, neg_zero]; rfl
      · rw [(h.second hs z hz).2 i, neg_zero]; rfl
    · intro z hz _
      change Slack _ (fun θ ↦ 0 + R.2 (z, θ))
      simp only [zero_add]
      rcases a with ⟨hs,hn⟩ | ⟨hs,hn⟩
      · have v : loosen n s := ⟨hs, by rcases hn with ⟨j,h⟩; unfold slack; omega⟩
        exact ⟨h.continuous z hz, h.parity.mean hn hz, fun u ↦ (u v).elim⟩
      · exact ⟨h.continuous z hz, (h.second hs z hz).1,
          fun _ θ ↦ (h.low hn z hz θ).trans (h.second hs z hz).1⟩

end Pier

/-! ## Phase cross term -/

namespace Cove

variable (c : Cove) (φ : PhaseFn) (v w : MeanFn) (x : V 4)

def hCoeff (c : Cove) (φ : PhaseFn) (x : V 4) : Ten ℝ →L[ℝ] ℝ :=
  (symbL (grad φ x)).comp (fderiv ℝ Reduced.psym (c.base x))

lemma h_eq : c.h φ v x = c.hCoeff φ x (v x) := rfl

lemma h_add : c.h φ (v + w) x = c.h φ v x + c.h φ w x :=
  map_add (c.hCoeff φ x) _ _

lemma h_vanish (h : v x = 0) : c.h φ v x = 0 := by rw [h_eq, h, map_zero]

end Cove

namespace Pier.Core

variable (g : p.Core) (hd : p.Range d)
include g hd

lemma axis_dpsym : Axis .base d (fun z => fderiv ℝ Reduced.psym (p.c.base (p.c.chart z))) := by
  apply Axis.of_tame
  intro z hz
  have h : p.Hall d := ⟨g,hd⟩
  have hx := h.chart hz
  obtain ⟨_,ha,hb⟩ := g.base_good hx
  apply ((h.chart_jet hz).comp_left (g.base hx)).comp_left
  apply JAt.of_near _ ha
  filter_upwards [Reduced.isOpen_good.mem_nhds hb] with y hy
  have hc : ContDiffAt ℝ ∞ Reduced.psym y := Reduced.psym_cd contDiffAt_id hy
  exact hc.fderiv_right (by simp)

lemma axis_grad (i : Half) : Axis .base d (fun z => grad (p.c.φ i) (p.c.chart z)) := by
  refine ⟨_,LogChart.of_base (f := fun w => p.c.cone.k (point i w.1 w.2)) ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := shadow (JAt.id (axis_bound hx))
    have h : 1 / 2 ≤ rz y.2 := (Near.const _).le (hy.snd.map (continuous_rz.tendsto _))
      (hx.mono fun a => (ann_zero_iff.mp a.2.1).1.le)
    have t : TameAt .base (fun w => point i w.1 w.2) x := by
      apply JAt.of_near _ hy
      filter_upwards [((continuous_rz.comp continuous_snd).tendsto y).eventually
        (lt_mem_nhds ((by norm_num : (0:ℝ) < 1/2).trans_le h))] with w hw
      exact point_cd i hw
    apply t.comp_left
    apply g.k
    filter_upwards [hx] with _ h
    have hz := h.2.1.rz_pos
    refine ⟨point_mem i hz (h.2.2.mono hd.2.le),?_⟩
    change rad (i.sign • dir (sp _)) = _
    rw [rad_smul,Half.abs_sign,rad_dir (rad_pos_iff.mp hz), one_mul]
  · filter_upwards [g.core,g.top hd] with _ g hd r z hz hr
    have hp : sp (sh r z) ≠ 0 := rad_pos_iff.mp (show 0 < rz (sh r z) by
      rw [rz_sh hr.le]; exact mul_pos hr hz.2.1.rz_pos)
    have e := g.star.grad_φ (signed_mem i (hz.2.2.mono hd.le) hp) (signed_pos i hp)
    rwa [Cove.image, point_signed, point_eq _ hr] at e

lemma axis_h (i : Half) {β : Budget} {v : Hy MeanFn} (hv : Axis β d (v ∘ p.c.chart)) :
    Axis β d (p.c.h (p.c.φ i) v ∘ p.c.chart) := by
  let k : Hy (V 4 → V 4) := fun z => grad (p.c.φ i) (p.c.chart z)
  have hk : Axis β d k := (g.axis_grad hd i).mono_budget β.base_le
  have hk' : Axis β d (fun z i j => k z i * k z j) :=
    Axis.pi fun i => Axis.pi fun j => (hk.apply i).mul (hk.apply j)
  exact Axis.bilinear (boxJetL ℝ)
    (((g.axis_dpsym hd).mono_budget β.base_le).clm_apply hv) hk'

end Pier.Core

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
