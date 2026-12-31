module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ButterflyAPI

/-!
# The retained response

Part of axial reduction (ADS `dann`, see also F D8–10). Typically the retained
inputs are macroscopic secular data, the oscillating TT part of the secular
side lines, and a local pure oscillator profile. We use a stripped-down solve
to read off their response. During the precharge we also have to consider
a wall problem with *fewer* retained variables. Both share all the solve and
differentiation machinery, so our notation starts slightly more general.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Raw

variable [Request] [Design] [Forecast] [E.Size] [Zoom]

variable {m : Menu} (r : Rig (Fin (G.dim m)))
variable {σ : Type} [Finite σ]

/-- We only use bare oracle equations in the retained calculus. -/
def pour (t : Ret) (u : Packet m) : Output (Fin (G.dim m)) :=
  r.solve t .bare (u.spill r.oracle.venue)

/-- Squarefree coefficients about background `u`. -/
def mold (t : Ret) (u : Packet m) (v : σ → Packet m) (s : Finset σ) :
    Output (Fin (G.dim m)) :=
  (r.furnace t).response .bare (u.spill r.oracle.venue) (fun i => (v i).split) s

/-- Solve with all the macroscopic variables retained; re-solve from
scratch (including vacuum oscillations **and optics**). -/
def bake (u : Packet m) : Output (Fin (G.dim m)) :=
  pour r (.mac none) u

/-- Change in the Einstein density. In particular upon restricting this
to the retained variables one gets the retained pressure. -/
def stress (u : Packet m) : Packet m :=
  (bake r u).F - (bake r 0).F

/-- Variations of the density (order zero gives the density itself). -/
def jet (u : Packet m) (v : σ → Packet m) (s : Finset σ) : Packet m :=
  (mold r (.mac none) u v s).F

def force (u v : Packet m) : Packet m :=
  jet r u (fun _ : Unit => v) Finset.univ

/-- Projection of oscillating waves to retained metric variables. -/
def buzz (t : Ret) (y : Packet m) : Packet m :=
  fun a => (r.dock.buzz t).play (y a)

/-- Response of fresh waves with a new seed injected among them. First
take their full bare response with the *old* variables retained. Read
out the retained oscillations. This gives data we could have prescribed,
linearly, in a macroscopic solve with both old and fresh waves retained. -/
def primary (j : ℕ) (u v : Packet m) : Packet m :=
  buzz r (.mac none) (mold r (.mac (some j)) u (fun _ : Unit => v) Finset.univ).y

/-- Linearized density at nominal, without re-solve. -/
def libra (u : Packet m) : Packet m :=
  fun a => Raw.lin r.oracle.Λ (r.oracle.venue a) (u a)

def divNom (u : Packet m) :
    Air → Clock (Fin (G.dim m)) × K4 → Fin 4 → KC :=
  fun a => Raw.divergence (r.oracle.venue a) (u a)

/-- A transaction chip for testing at the pilot. For each input, we
supply either a raw seed (`wall`) or a retained wave (`mac`). -/
structure Sample (m : Menu) (σ : Type) where
  t : Ret
  seed : σ → Packet m

def Sample.grit (p : Sample m σ) (s : Finset σ) : Output (Fin (G.dim m)) :=
  mold r p.t 0 p.seed s

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
