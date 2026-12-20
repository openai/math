module

public import OAI.NumberTheory.EllipticRank.LEX.Stitch
public import OAI.NumberTheory.EllipticRank.LEX.Support

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P : Ports} {Ω : Type}

def stamp (T : Test P Ω) (d : ℝ) : Test P Ω := T.retime (fun _ => d)
def dil (T : Test P Ω) (a : ℝ) : Test P Ω := T.retime (a * ·)

def solid (T : Test P Ω) : DeskTheory.Exact Ω :=
  T.reads.map (fun r => Read.exact r.depth r.fn)

end OAI.NumberTheory.RankCircuits.Flow.Test

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env

/-- Divergence filter for the first n scales of a Clock, last taken to ∞ first;
arbitrary remaining coordinates. -/
def fast : ℕ → Filter Clock
  | 0 => ⊤
  | n+1 => atTop.bind fun d => (fast n).map (Clock.cons d)

variable {E : Env}

/-- Raw price at common start u, in arena units. -/
def Chart.q (c : E.Chart) (v : E.Mode) (u : ℝ) (T : Test (E.port v) E.Ω) : ℝ :=
  c.ctx.Q v (fun _ => E.D * u) ((T.dil E.D).pull c.emb) / E.Z

def Spot.lead (w z : ℝ) : E.Spot → Exact E.Ω
  | .root r => .exact (-w) r.sym
  | .key a => .exact z a.res

def Spot.tax (w z : ℝ) : E.Spot → ℝ
  | .root r => w * r.e
  | .key a => (z + 2*w) * a.e

def Chart.lead (c : E.Chart) (w z : ℝ) : Exact E.Ω :=
  ∑ p ∈ c, p.lead w z

def Chart.tax (c : E.Chart) (w z : ℝ) : ℝ :=
  ∑ p ∈ c, p.tax w z

/-- Floor scale w and residual scale z. Raw test increment. -/
def Chart.inc (c : E.Chart) (v : E.Mode) (w z : ℝ) (T : Test (E.port v) E.Ω) : ℝ :=
  c.q v (-(2*w)) (widen (c.lead w z) + T) - c.tax w z

structure Row (E : Env) where
  taps : Exact E.Ω
  fee : ℝ

/-- Record of transactions so far: roots used, frozen rows, earnings. -/
structure Trace (E : Env) where
  roots : Finset E.Root
  rows : List E.Row
  earned : E.Place → ℝ

def tapsAt : List E.Row → Clock → Exact E.Ω
  | [], _ => 0
  | r :: l, κ => tapsAt l κ.rest + r.taps.dil κ.now

def feesAt : List E.Row → Clock → ℝ
  | [], _ => 0
  | r :: l, κ => feesAt l κ.rest + κ.now * r.fee

/-- Canonical all-root generator. -/
def rootsTest (s : Finset E.Root) (d : ℝ) : Exact E.Ω :=
  ∑ r ∈ s, Test.exact d r.sym

namespace Trace

def start (s : Finset E.Root) : E.Trace := ⟨s, [], 0⟩
def nil (E : Env) : E.Trace := start ∅

variable (τ : E.Trace)

open Classical in
def enlarge (s : Finset E.Root) : E.Trace :=
  { τ with roots := τ.roots ∪ s }

def w (κ : Clock) : ℝ := κ τ.rows.length
def z (κ : Clock) : ℝ := κ (τ.rows.length + 1)
def frozen (κ : Clock) : Exact E.Ω := tapsAt τ.rows κ
def fee (κ : Clock) : ℝ := τ.w κ * (∑ r ∈ τ.roots, r.e) + feesAt τ.rows κ
def credit : E.Mode → ℝ
  | none => 0
  | some v => τ.earned v

/-- Adjusted price, evaluated on a finite chart and at finite scales. -/
def bill (c : E.Chart) (v : E.Mode) (T : Test (E.port v) E.Ω) (κ : Clock) : ℝ :=
  c.inc v (τ.w κ) (τ.z κ) (widen (τ.frozen κ) + T) - τ.fee κ + τ.credit v

def far : Filter Clock := fast (τ.rows.length + 2)

/-- Limiting price predicate. -/
def Limit (v : E.Mode) (T : Test (E.port v) E.Ω) (p : ℝ) : Prop :=
  ∀ᶠ c in E.charts, Tendsto (τ.bill c v T) τ.far (𝓝 p)

/-- Arena price. -/
def q (v : E.Mode) (T : Test (E.port v) E.Ω) : ℝ :=
  Classical.epsilon (τ.Limit v T)

/-- Cold arena price. -/
abbrev p := τ.q none

def Supported : Prop := ∀ r ∈ τ.rows, Based τ.roots r.taps

/-- A valid test at mode v.

When all depths are set to zero, the mode price is zero even through
the Clock limit. Also, all its signals (including probe signals) there
as a package (solid and stamped at zero) have limiting cold price zero. -/
structure Valid (v : E.Mode) (T : Test (E.port v) E.Ω) : Prop where
  supported : τ.Supported
  based : Based τ.roots T
  base : τ.Limit v (T.stamp 0) 0
  solid : τ.Limit none (T.solid.stamp 0) 0

/-- A valid generator (foot). Depths ignored. -/
structure Good (X : Exact E.Ω) : Prop where
  supported : τ.Supported
  based : Based τ.roots X
  base (v) : τ.Limit v (widen (X.stamp 0)) 0

/-- Cold price probing one step ahead, with foot X. -/
def H {A : Type} (X : Exact E.Ω) (f : E.Ω → A) :=
  τ.p (X.stamp 0 + .exact 1 f)

/-- Warm gap on an exact test. -/
def gap (X : Exact E.Ω) (v : E.Place) :=
  τ.p X - τ.q (some v) (widen X)

/-- Earnings on an exact test, by the gap ray limit. -/
def gain (X : Exact E.Ω) (v : E.Place) :=
  limUnder atTop (fun s => τ.gap (X.dil s) v)

/-- Take one transaction, the exact test A + B.stamp 0, freezing A. -/
def step (A B : Exact E.Ω) : E.Trace :=
  let X := A + B.stamp 0
  ⟨τ.roots, ⟨A, τ.p X⟩ :: τ.rows, τ.earned + τ.gain X⟩

/-- Comparing two test prices amidst any other reads.
Robust to extending the trace. Useful for free reading implications.
No support restrictions. -/
def Discount (v : E.Mode) (X Y : Test (E.port v) E.Ω) (fee : ℝ) : Prop :=
  ∀ δ, fee < δ → ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T,
    τ.bill c v (X + T) κ ≤ τ.bill c v (Y + T) κ + δ

/-- X known from Y; depth-blind. -/
structure Knows (X Y : Exact E.Ω) : Prop where
  based {s : Set E.Root} : ↑τ.roots ⊆ s → Based s Y → Based s X
  free (d : ℝ) (v : E.Mode) :
    τ.Discount v (widen (X.stamp d + Y.stamp d)) (widen (Y.stamp d)) 0

/-- A live signal at foot X. -/
abbrev Live (X : Exact E.Ω) {A : Type} (f : E.Ω → A) :=
  τ.Knows (.exact 0 f) X

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
