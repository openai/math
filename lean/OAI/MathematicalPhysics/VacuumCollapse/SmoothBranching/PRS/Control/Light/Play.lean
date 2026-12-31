module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlLightLantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper

/-!
# Light: wave and phase solvers

Interface for the transport steps, including emission pressure, in exterior
laser constructions of PRS III. Compare `Stab.Laser.Exterior.Beam.Solver`.

* `Hand`: algorithms acting on ordinary data, including interaction with
  interiors. This lower dependence is useful for the synchronization arguments.
* `Wins`: properties of these algorithms for sessions in a theater.
* `Leading`: properties of the distinguished first amplitude.
* `API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Cyl Stab.Laser Stab.Laser.Ray
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Optic Games
open scoped Matrix

/-! ## Eikonal -/

variable (w : Theater) (r : Ask)

/-- Slot phase messages. We use the total source (drift from the metric change
already incorporated). -/
def Inbox (T : ℝ) (e : Hy (Duo PhaseFn)) (h : Half)
    (ψ : Hy (Multi UnitID PhaseFn)) : Prop :=
  ∀ q : HSlot UnitID, (venue w r).Live q →
    PhaseAt ((venue w r).harbor q.idx) T
      (0, w.site.way.liftSe q.idx (e q.bit), 0) h 0 (ψ q.val)

/-- Vanish on the aperture of a specified sibling. -/
def Quiet (s : Site) (b : Bool) (f : Duo PhaseFn) : Prop :=
  ∀ c y i l, s.way.On c i l y → putAt c y ∈ s.aperture →
    i.sib = b → ∀ j, f j (putAt c y) = 0

/-- Exterior phase response. -/
structure PhaseReply (T : ℝ) (e : Hy (Duo PhaseFn))
    (ψb ψo : Hy (Multi UnitID PhaseFn)) (p : Hy (Duo PhaseFn)) : Prop where
  phase : Phase w r p
  solve : Ev (∀ i x, x ∈ w.site.aperture → w.site.D (p i) x = -e i x)
  edge (q : HSlot UnitID) : (venue w r).Live q →
    Ev (Set.EqOn (w.site.way.liftPhi q.idx (p q.bit))
      (combine (w.site.inlet q.idx) (ψb q.val) (ψo q.val))
      ((w.site.inlet q.idx).aperture T))
  /-- A convenience for rebase. -/
  quiet (b : Bool) : ¬r.pin → Ev (Quiet w.site b e) →
    (∀ q : HSlot UnitID, (venue w r).Live q → Ev (q.idx.sib = b) →
      Ev (Set.EqOn (combine (w.site.inlet q.idx) (ψb q.val) (ψo q.val)) 0
        ((w.site.inlet q.idx).aperture T))) →
    Ev (Quiet w.site b p)

/-! ## Amplitude transport -/

/-- Driven slot messages. -/
def Driven (T : ℝ) (n : ℕ) (s : Hy (Duo WaveFn)) (h : Half)
    (B : Hy (Multi UnitID WaveFn)) : Prop :=
  ∀ q : HSlot UnitID, (venue w r).Live q →
    WaveDriven ((venue w r).harbor q.idx) T n
      (0, 0, w.site.way.span q.idx ^ 2 • w.site.way.liftV q.idx (s q.bit)) h (B q.val)

/-- Outgoing slot messages for homogeneous transport. -/
def Send (T : ℝ) (n : ℕ) (B : Hy (Multi UnitID WaveFn)) : Prop :=
  ∀ q : HSlot UnitID, (venue w r).Live q →
    WaveFree ((venue w r).harbor q.idx) T n (B q.val)

/-- Exterior amplitude response. -/
structure WaveReply (T : ℝ) (n : ℕ) (s brim : Hy (Duo WaveFn))
    (B : Hy (Multi UnitID WaveFn)) (v : Hy (Duo WaveFn)) : Prop where
  wave : Wave w r n v
  solve : Ev (∀ i (z : V 4 × ℝ), z.1 ∈ w.site.young → w.site.W (v i) z = -s i z)
  edge (q : HSlot UnitID) : (venue w r).Live q →
    Ev (Set.EqOn (w.site.way.liftV q.idx (v q.bit)) (B q.val)
      (Prod.fst ⁻¹' (w.site.inlet q.idx).overlap T))
  launch : Ev (∀ i (z : V 4 × ℝ), z.1 ∈ r.cue.brim → v i z = brim i z)

/-! ## Pressure -/

/-- Conditions on outgoing messages and their emission density
for the stronger pressure conclusion. -/
def EmitsAt (T : ℝ) (d : Hy Gain) (Z : Hy (Multi UnitID Density))
    (B : Hy (Multi UnitID WaveFn)) : Prop :=
  Ev (Payload.Repeats w.site r.side r.z Z) ∧
  ∀ q : HSlot UnitID, (venue w r).Live q →
    Ev (Pressure (w.site.inlet q.idx) T (w.site.seed d q.idx) (Z q.val) (B q.val))

open EAlg

/-- First harmonic in canonical coordinates. -/
def tone (s : Site) (c : Bool) (v : WaveFn) (y : V 4) : Ten ℂ :=
  cmul (s.mint.T c y) (firstHarmonic v (putAt c y))

/-- The exterior cross intensity gives the emission density with both
age cutoffs. Used only for pinned responses. -/
structure Radiates (s : Site) (c : Bool) (d : Gain) (Z : Multi UnitID Density)
    (v : Duo WaveFn) : Prop where
  support (b) (z : V 4 × ℝ) : z.1 ∈ s.exterior → v b z ≠ 0 →
    ∃ y i l, z.1 = putAt c y ∧ s.way.On c i l y ∧ s.way.Out c i l (y 0) ∧ s.way.size i l < 10
  lane (b y i l) : putAt c y ∈ s.exterior → s.way.On c i l y →
    s.way.Out c i l (y 0) → s.way.size i l < 10 → i.age (y 0) < 1.5 * s.H i →
    lorOK (s.mint.base c y) (grad (s.carrier ∘ putAt c) y) (tone s c (v b) y) ∧
    intensity (s.mint.base c y) (tone s c (s.lantern d) y) (tone s c (v b) y) =
        s.way.ζ i ^ 2 * Replay.veil (i.slot + s.wait i) (y 0) ^ 2 *
          s.way.flux c y * Z (i,b) (s.way.zoomLabel i l)

/-! ## Distinguished amplitude -/

def Circular (s : Site) (v : WaveFn) : Prop :=
  (∀ x ∈ s.exterior, ∀ θ, v (x, θ) = carrier 1 (firstHarmonic v x) θ) ∧
  ∀ c, ∀ y ∈ Way.field, putAt c y ∈ s.exterior →
    circular (s.mint.base c y) (grad (s.carrier ∘ putAt c) y) (tone s c v y)

/-- Properties of `lantern`, the extension of the local seeds. -/
structure Leading (d : Hy Gain) : Prop where
  wave : Wave w .run 1 (fun _ => w.site.lantern d)
  solve : Ev (∀ z : V 4 × ℝ, z.1 ∈ w.site.young → w.site.W (w.site.lantern d) z = 0)
  edge {T} : Range Way.L T → Ev (∀ i, w.site.has i →
    Set.EqOn (w.site.way.liftV i (w.site.lantern d)) (w.site.seed d i)
      (Prod.fst ⁻¹' (w.site.inlet i).overlap T))
  circular : Ev (Circular w.site (w.site.lantern d))
  lorenz : Ev (∀ x ∈ w.site.exterior, ∀ θ,
    lorenz (w.site.mint.g x) (Render.rj1 w.site.carrier x).2 *ᵥ w.site.lantern d (x, θ) = 0)

/-! ## Algorithms -/

structure Hand where
  phase : Duo PhaseFn → Multi UnitID PhaseFn → Multi UnitID PhaseFn → Duo PhaseFn
  read : Duo PhaseFn → Multi UnitID PhaseFn
  launch : Duo WaveFn → Duo WaveFn → Multi UnitID WaveFn
  drive : Duo WaveFn → Duo WaveFn → Multi UnitID WaveFn → Duo WaveFn
  serve : Multi UnitID WaveFn → Duo WaveFn

structure Wins (d : Hy Gain) (h : Hy Hand) : Prop where
  phase {T : ℝ} {e : Hy (Duo PhaseFn)} {ψb ψo : Hy (Multi UnitID PhaseFn)} :
    Range Way.L T → Slow w r e →
    (¬r.pin → Inbox w r T e .back ψb) → (r.pin → Ev ((ψb : Multi UnitID PhaseFn) = h.read e)) →
    Inbox w r T e .out ψo →
    PhaseReply w r T e ψb ψo (h.phase e ψb ψo)
  inbox {T : ℝ} {e : Hy (Duo PhaseFn)} :
    r.pin → Range Way.L T → Slow w r e →
    Inbox w r T e .back (h.read e)
  zero {e : Hy (Duo PhaseFn)} :
    r.pin → Slow w r e → Ev (∀ x ∈ w.site.exterior, ∀ b, e b x = 0) →
    Ev (h.read e = 0)
  pays {j : Job} {e₀ e₁ : Hy (Duo PhaseFn)} {u : Hy (Duo Fabric)} :
    r.pin → r = .reply j → Slow w r e₀ → Slow w r e₁ → Wide w r u →
    Ev (∀ x ∈ w.site.aperture, ∀ b, e₁ b x = e₀ b x + w.site.drift (u b) x) →
    Payload.Pays w j (h.read e₀) u (h.read e₁)
  launch {T : ℝ} {n : ℕ} {s brim : Hy (Duo WaveFn)} :
    Range Way.L T → Wave w r n s → Wave w r n brim →
    Driven w r T n s .back (h.launch s brim)
  drive {T : ℝ} {n : ℕ} {s brim : Hy (Duo WaveFn)} {B : Hy (Multi UnitID WaveFn)} :
    Range Way.L T → Wave w r n s → Wave w r n brim →
    Driven w r T n s .out B →
    WaveReply w r T n s brim (h.launch s brim + B) (h.drive s brim B)
  serve {T : ℝ} {n : ℕ} {B : Hy (Multi UnitID WaveFn)} :
    Range Way.L T → Send w r T n B →
    WaveReply w r T n 0 0 B (h.serve B)
  radiates {T : ℝ} {Z : Hy (Multi UnitID Density)} {B : Hy (Multi UnitID WaveFn)} :
    r.pin → Range Way.L T → Send w r T 1 B → EmitsAt w r T d Z B →
    Ev (Radiates w.site r.side d Z (h.serve B))

class API : Prop where
  leading {w : Theater} {d : Hy Gain} : w.Online → Limited d → Leading w d
  same {w a : Theater} {b : Bool} : w.Online → a.Online → w.Inherits a b →
    Ev (w.site.lantern (Gain.tip b) = a.site.lantern (Gain.tip b))
  player : ∃ mk : Site → Cue → ℂ → Hand,
    ∀ (w : Theater) (r : Ask) (d : Hy Gain), Proper w r d →
      Wins w r d (mk w.site r.cue r.z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
