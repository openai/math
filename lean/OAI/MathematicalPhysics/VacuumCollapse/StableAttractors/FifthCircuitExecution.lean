module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore

/-!
# Open-cut circuit semantics

Certain designated live sockets are open (value used at destination not
constrained to equal delivered value). Everyone reasons about *the
same* circuit, the full installed layout—even when operating with
just a subcircuit. Step equations at a gate are local, as are the
forward propagation arguments used to analyze subcircuits.

* `Exec`: coarse admissible run (step equations and loss bounds).
* `InputOK`: domain for deterministic evaluation of the whole
  circuit. We also need every feedback cut opened for this.
* `HasBank`, `HasSupply`: local plug prescriptions realized in a run.
* `Cert`: certificates to close the bank and DAC oscillator cuts.
* `Ep.fire`: evaluation (correctness: `Circuit.FireAPI`, `Circuit.Firing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Fifth
open scoped Est
open Ep (K RefTime)
variable [Epoch]

/-- One step (gate evolution through outgoing leg, taking a priced
trace input per input label and giving priced outputs for each socket).
The `a` argument should be in `g.links`. Price is the socket price at
receipt, possibly derated per circuit design. -/
def Gate.step [Cur] (g : Gate) (f : LF) (ep : ℤ)
    (x : Addr → HTrace) (a : Addr) : HTrace :=
  (g.sends a).priced (Ep.step f g ep (g.unprice x) a)

/-- Ordinary-frequency cap used throughout generic run estimates. -/
abbrev WorkCap := Ep.BeamCap

def FineCap (x : ℝ) := Ep.a ≤ x ∧ x ≤ 0.051

/-- Real (in powers), cost c, safe with **ordinary** cap parameter x,
i.e. Safe's trace-label cap is `x−a`. -/
@[estimate t] structure TraceOK (x c : ℝ) (t : ℋ HTrace) : Prop where
  safe : Ep.Safe (x - Ep.a) c t
  real : K.TrReal t

@[estimate t] def TapeOK (x c : ℝ) (t : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, TraceOK x c (t i)

def Socket.Open [Cur] (s : Socket) : Prop :=
  s.cut ∨ (s.zone = .bus ∧ (Ep.layout.recv s).1.zone = .send true)

def OpenSocket (s : ℋ Socket) : Prop :=
  Live s ∧ Ev s.Open

/-- A run matching everywhere except the designated open sockets:
oscillator cuts, memory cuts and drives. The distinction between physical
receipt and destination use is expressed as `give` and `take` even on
these sockets. -/
structure Exec (x : ℝ) (r : ℋ Run) : Prop where
  cap : WorkCap x
  good : Ep.LFGood x 1.004 r.lf
  take {s : ℋ Socket} : Live s → TapeOK x (-runBudget) (r.take s)
  give {s : ℋ Socket} : Live s → TapeOK x (-runBudget) (r.give s)
  eqn {g : ℋ Gate} (hg : OnBoard g) (i : ℋ ℤ) {a : ℋ Addr} (ha : Ev (a ∈ g.links)) :
    K.TrSimilar (r.output g i a) (g.step r.lf i (r.input g i) a)
  join {s : ℋ Socket} : Live s → Ev (¬ s.Open) →
    K.TSimilar (r.take s) (r.give s)

/-- Domain to fire: stricter tape bound than in `Exec` to leave room
for all the step losses. -/
structure InputOK (x : ℝ) (f : ℋ LF) (c : ℋ (Socket → Tape)) : Prop where
  cap : WorkCap x
  good : Ep.LFGood x 1.004 f
  ok {s : ℋ Socket} : OpenSocket s → TapeOK x (-cutBudget) (c s)

structure RunPlots (m : PlotKind) (r : ℋ (ℝ → Run)) : Prop where
  lf : Ep.lfView.Plot m (fun t => (r t).lf)
  take {s : ℋ Socket} : Live s → K.TPlots m (fun t => (r t).take s)
  give {s : ℋ Socket} : Live s → K.TPlots m (fun t => (r t).give s)

/-! ## Oscillator returns -/

/-- Working LF ball for the banks (`1.005`) or DACs (smaller). -/
def Zone.lfcost : Zone → ℝ
  | .bank => 1.005
  | _ => 0.01 * Ep.b

def Zone.wcap : Zone → ℝ → Prop
  | .bank => FineCap
  | _ => WorkCap

/-- LF in this zone's working ball at testing cap. -/
def Zone.Good (z : Zone) (f : ℋ LF) : Prop :=
  Ep.LFGood 0.051 z.lfcost f

/-- Semantic indistinguishability of LF inputs at a gate. Comparing epochs
`i` with `i+τ.epochs`, if admissible trace inputs agree through τ then outputs
agree through τ (all shifts measured at physical receipt cuts).
This is the only locality test required for the oscillator certificates.
In the working regime, LF agreement through τ on the step views suffices.
-/
def SyncStep (τ : RefTime) (g : ℋ Gate) (f f' : ℋ LF) : Prop :=
  ∀ i : ℋ ℤ, ∀ u v : ℋ (Addr → HTrace),
    (∀ a : ℋ Addr, Ev (a ∈ g.ins) →
      TraceOK 0.051 (-runBudget) (u a) ∧
      TraceOK 0.051 (-runBudget) (v a) ∧
      (τ.has (Ep.mark i) → K.TrSimilar (u a) (v a))) →
    ∀ a : ℋ Addr, Ev (a ∈ g.links) → τ.has (Ep.mark (i + g.shift a)) →
      K.TrSimilar (g.step f i u a) (g.step f' (i + τ.epochs) v a)

/-- LF agreement test across the whole scope. -/
def Zone.Agrees (z : Zone) (τ : RefTime) (f f' : ℋ LF) : Prop :=
  ∀ g : ℋ Gate, OnBoard g → Ev (g.zone.Sub z) → SyncStep τ g f f'

/-- A cut of zone z produced in the sublayout. -/
def CutOf (z : Zone) (l : ℋ Layout) (s : ℋ Socket) : Prop :=
  Ev (s ∈ l.gives ∧ s.cut ∧ s.zone = z)

def Plugged (z : Zone) (l : ℋ Layout) (w : ℋ Witness) (r : ℋ Run) : Prop :=
  ∀ s : ℋ Socket, CutOf z l s → K.TSimilar (r.take s) (w r.lf s)

/-- Lower supply cuts plugged. -/
structure PrePlug (z : Zone) (l : ℋ Layout) (w : ℋ Witness) (r : ℋ Run) : Prop where
  exec : Exec 0.051 r
  good : z.Good r.lf
  lower : z = .dac → Plugged .bank l w r

/-- Cuts in the given zone (and lower) of this sublayout plugged
with the oscillator witness input. -/
structure HasPlug (z : Zone) (l : ℋ Layout) (w : ℋ Witness) (r : ℋ Run) : Prop extends
    PrePlug z l w r where
  plugged : Plugged z l w r

abbrev HasBank := HasPlug .bank
abbrev HasSupply := HasPlug .dac

/-- Certifies the witness on cuts of one kind (`.bank` or `.dac`) of
one sublayout `l`.

* `ok`, `plots`: analytic prescription also respecting the lower caps.
* `sync`: causality and shift equivariance (all epochs for bank,
  whole batches for DAC), using only LF on steps in these zones.
* `closes`: any run using these plugs returns matching outputs
  on these cuts.
* `stable`: through any epoch, small mismatch implies close to the
  prescribed plugs. Only required globally near these plugs; the loss
  does not matter in the linear test.
-/
structure PlugCert (z : Zone) (l : ℋ Layout) (w : ℋ Witness) : Prop where
  ok {x : ℝ} {f : ℋ LF} (hx : z.wcap x) (hf : Ep.LFGood x z.lfcost f) :
    ∀ s : ℋ Socket, CutOf z l s → TapeOK x (-100) (w f s)

  plots {m : PlotKind} {f : ℋ (ℝ → LF)}
      (good : ∀ t : ℋ ℝ, K.PlotDom m t → z.Good (f t))
      (plots : Ep.lfView.Plot m f) :
    ∀ s : ℋ Socket, CutOf z l s → K.TPlots m (fun t => w (f t) s)

  sync {f f' : ℋ LF} (hf : z.Good f) (hf' : z.Good f')
      (τ : RefTime) (batch : z = .dac → τ.Batch) (h : z.Agrees τ f f') :
    ∀ s : ℋ Socket, CutOf z l s → τ.TSync (w f s) (w f' s)

  closes {r : ℋ Run} (hr : HasPlug z l w r) :
    ∀ s : ℋ Socket, CutOf z l s → K.TSimilar (r.take s) (r.give s)

  stable {r : ℋ Run} (hr : PrePlug z l w r)
      (near : ∀ s : ℋ Socket, CutOf z l s →
        K.TPays Ep.b (r.take s - w r.lf s))
      (n : ℋ ℤ) (d : ℝ) (hd : 2 * Ep.b ≤ d)
      (mismatch : ∀ s : ℋ Socket, CutOf z l s →
        K.TPaysThrough n d (r.take s - r.give s)) :
    ∀ s : ℋ Socket, CutOf z l s →
      K.TPaysThrough n (d - Ep.b) (r.take s - w r.lf s)

/-- Oscillator cut certificate for a sublayout. -/
structure Cert (l : ℋ Layout) (w : ℋ Witness) : Prop where
  bank : PlugCert .bank l w
  dac : PlugCert .dac l w

end Fifth

end
end

noncomputable section
namespace Ep
open Fifth
open scoped Classical

/-! ## Evaluation

Parallel updates from zero. Round count `depthMax+1`: one last update
even after all sockets are ready, as readiness does not require that the
delivered tape on an open cut is correct. -/

section
variable [Epoch] [Cur]

/-- Which tape is used at the socket. -/
def drawn (c out : Socket → Tape) (s : Socket) : Tape :=
  if s.Open then c s else out s

/-- Jacobi update of all outgoing tapes. -/
def jacobi (f : LF) (c out : Socket → Tape) (s : Socket) : Tape :=
  let g := (layout.send s).1
  let a := (layout.send s).2
  fun i =>
    let j := i - g.shift a
    g.step f j (fun q => drawn c out (g.consumes q) j) a

end

/-- Internal evaluation of delivered tapes. -/
public def firePaths [Epoch] [Cur] (f : LF) (c : Socket → Tape) : Socket → Tape :=
  (jacobi f c)^[depthMax+1] 0

/-- Internal evaluation of tapes used as input. -/
public def fireLoad [Epoch] [Cur] (f : LF) (c : Socket → Tape) : Socket → Tape :=
  drawn c (firePaths f c)

/-- Run the whole installed circuit on LF input `f` with open tape inputs
`c`. Output LF field definitionally the same as input. -/
@[expose] public def fire [Epoch] [Cur] (f : LF) (c : Socket → Tape) : Run where
  lf := f
  take := fireLoad f c
  give := firePaths f c

public theorem take_fire [Epoch] [Cur] (f : LF) (c : Socket → Tape) (s : Socket) (h : s.Open) :
    (fire f c).take s = c s := ite_eq_left h

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
