module

public import OAI.NumberTheory.EllipticRank.LEX.Env

/-! Finite and certified support for LEX signals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

abbrev Chart (E : Env) := Finset E.Spot

/-- Ordinary dependence on spots, not closing under split arguments. -/
def Uses (s : Set E.Spot) {A : Type} (f : E.Ω → A) : Prop :=
  ∀ ⦃x y⦄, (∀ p ∈ s, p.sym x = p.sym y) → f x = f y

namespace Chart

def ctx (c : E.Chart) : Ctx E.flow :=
  .ofFamily fun p : c => p.val.bundle

def read (c : E.Chart) (ω : E.Ω) : c.ctx.Ω :=
  fun p => ω p

open Classical in
/-- Fill in default values outside the chart. -/
def emb (c : E.Chart) (x : c.ctx.Ω) : E.Ω :=
  fun p => if h : p ∈ c then x ⟨p, h⟩ else Classical.ofNonempty

end Chart

/-- Station entropy and height, in our units. -/
def rate (E : Env) {α} (d : Station E.C α) : ℝ := d.reel.e * (E.D / E.Z)
def ht (E : Env) {α} (d : Station E.C α) : ℝ := d.ready.ht / E.Z

def Root.e (r : E.Root) := E.rate r.st
def Root.ht (r : E.Root) := E.ht r.st
def Spot.e (p : E.Spot) := E.rate p.st
def Key.e (a : E.Key) := E.rate (E.pad a.kind)

/-- Certification of a split declaration.

Directly require the two price estimates, on every ordinary chart carrying the
argument and the key. Contexts for recovery include hot probes. Units here
are original (not normalized).
-/
structure Key.Legal (a : E.Key) : Prop where
  nonconst : ∃ x y, a.arg x ≠ a.arg y
  height : (E.pad a.kind).ready.ht = 0
  capacity (c : E.Chart) : Uses c a.arg → Spot.key a ∈ c →
    c.ctx.ent (a.res ∘ c.emb) ≤ (E.pad a.kind).reel.e
  recover (c : E.Chart) : Uses c a.arg → Spot.key a ∈ c →
    ∀ (v : E.Mode) (u d : ℝ) (T : Test (E.port v) c.ctx.Ω),
    c.ctx.Q v (fun _ => u)
      (T + .exact d (a.arg ∘ c.emb) + .exact d (a.res ∘ c.emb) + .exact d (a.pad ∘ c.emb))
      ≤ c.ctx.Q v (fun _ => u) (T + .exact d (a.arg ∘ c.emb) + .exact d (a.res ∘ c.emb))

/-- A chart of legal splits closed under their arguments. -/
def Chart.Sound (c : E.Chart) : Prop :=
  ∀ a, Spot.key a ∈ c → a.Legal ∧ Uses c a.arg

/-- Cofinal sound chart filter. -/
def charts (E : Env) : Filter E.Chart :=
  Filter.map Subtype.val (atTop (α := {c : E.Chart // c.Sound}))

def Chart.Within (c : E.Chart) (s : Set E.Root) : Prop :=
  ∀ r, Spot.root r ∈ c → r ∈ s

/-- A signal supported on roots s via some finitely many legal splits. -/
def On (s : Set E.Root) {A : Type} (f : E.Ω → A) : Prop :=
  ∃ c : E.Chart, c.Sound ∧ c.Within s ∧ Uses c f

def Based (s : Set E.Root) {P : Flow.Ports} (T : Test P E.Ω) : Prop :=
  ∀ r ∈ T, On s r.fn

def Scoped (s : Set E.Spot) {P : Flow.Ports} (T : Test P E.Ω) : Prop :=
  ∀ r ∈ T, Uses s r.fn

end Env
end OAI.NumberTheory.EllipticRank.LEX
