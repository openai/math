module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Box

/-!
# Scaffold for the diagonalization argument

The target is `dim_saving`, which derives `RailSaving k` from `Step k`.

Bundling an assignment and multiplier exponent as a **header**, we get
the worker aggregation model controlled by arbitrary coefficients ("score")
on headers and instructions. We'll take the score from the "side program",
a universal SIMD kernel; the program's tape could be distinct from the
worker tape, but agree in applications (diagonal).

After catalytic tag elimination we're summing over pairs of header and block
descriptor. Crucially we now put **even the side program** inside a
SIMD kernel we're going to compress. Only the header/descriptor pair and
its weight are exterior (and the tape and rail inputs).

That compression will give a *new score* that plays an approximation.
The score itself is independent of tape and has plenty of room: it can
itself be programmed via the side!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params

open scoped Classical
open Fintype (card)
open Filter

variable (p : Params)

abbrev Header := p.Assign × p.OutExp

abbrev Call := p.Header × p.Instr

abbrev Score := p.Call → ℚ

/-- Factor at one call. -/
def emit (w : p.Kernel) (t : p.Tape) (x : p.Rails) (q : p.Call) :=
  (2:ℚ) ^ q.1.2.val * p.agg w q.1.1 q.2 t x

/-- Worker aggregation controlled by a score. -/
def play (w : p.Kernel) (g : p.Score) (t : p.Tape) (x : p.Rails) :=
  ∑ q, g q * p.emit w t x q

/-! ## Universality on scores -/

def pubRows := powS p.n 1 1 (-1 - 4/5) (96/100 - p.a)

def pubSize := p.pubRows * p.H

abbrev PubRow := Fin p.pubRows → Bool

abbrev Public := p.Lanes → p.PubRow

/-- Side engine presenting a programmable score. -/
structure Front where
  pack : p.Header → p.Public
  wire : Wired pack
  cost : ℕ
  core : p.Tape → p.Public → p.Instr → ℚ
  size : cost * p.H ≤ p.D * p.h
  sim : Sim cost
    (fun z : p.Lanes → (p.TapeRows → Bool) × p.PubRow × (p.InstrRows → Bool) ↦
      core (fun l ↦ (z l).1) (fun l ↦ (z l).2.1) (fun l ↦ (z l).2.2))
  universal : ∀ g : p.Score, Easy p.M g →
    ∃ t, ∀ q, core t (pack q.1) q.2 = g q

def Front.score {p : Params} (f : p.Front) (t : p.Tape) : p.Score :=
  fun q ↦ f.core t (f.pack q.1) q.2

/-! ## Catalytic substitution -/

abbrev Inputs := Rail p.k p.RailSlot × p.PrivatePins

abbrev Blocks := Cataly.Blocks p p.Inputs

abbrev Descriptor (b : p.Blocks) := Cataly.Desc p b.I b.J b.O

abbrev Cue (b : p.Blocks) := p.Header × p.Descriptor b

def setupWorker (t : p.Tape) (x : p.Rails) (q : p.Call) (c : p.Cables)
    (u : p.Worker) : p.Inputs :=
  (p.railVal q.1.1 x u, p.privateVal t q.2 c u)

def chunk (b : p.Blocks) (d : p.Descriptor b) (z : p.Worker → p.Inputs) :=
  ∏ i, b.ker (d.opt i, fun j ↦ z (d.perm (i,j)))

def adjustExp (b : p.Blocks) (a : p.Cue b) :=
  a.1.2.val + a.2.exponent

/-- Compression target. The tape here is diagonal;
the instruction and cable contractions are now internal. -/
def body (b : p.Blocks) (f : p.Front) (a : p.Cue b) (t : p.Tape) (x : p.Rails) :=
  ∑ i, ∑ c, f.score t (a.1,i) * p.chunk b a.2 (p.setupWorker t x (a.1,i) c)

/-- "Play" after substitution. -/
def replay (b : p.Blocks) (f : p.Front) (t : p.Tape) (x : p.Rails) :=
  ∑ a : p.Cue b, b.desc a.2 * (2 ^ p.adjustExp b a * p.body b f a t x)

/-- One static SIMD kernel suffices to represent body as a function
of sockets, literals, and tape. -/
def StaticReady (b : p.Blocks) (f : p.Front) : Prop :=
  ∃ (cost : ℕ) (ker : (p.Lanes → p.Static → Bool) → ℚ)
    (lit : p.Cue b → p.Lits),
    cost * p.H ≤ p.S ∧ Sim cost ker ∧ Wired lit ∧
    ∀ a t x, ker (p.staticVal a.1.1 (lit a) t x) = p.body b f a t x

/-! ## Small growth conditions used across modules -/

def EventuallySized (P : Params → Prop) :=
  ∀ (k : ℕ) (a : ℚ) (s c : ℕ), 0 < k → 0 < a → a < 1/100000 → 0 < c →
    ∀ᶠ n in large, let p := Params.mk k a s c n
      p.SocketSizes → P p

structure Headroom : Prop where
  header : Box p.pubSize p.Header
  public_le : p.pubSize ≤ p.B
  calls : Thin (2*p.B) p.Call

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
