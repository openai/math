module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plans
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags

/-!
# Parking two readings

For reading a single donor at separated lags we could use quite
arbitrary separated lags via the direct measurement (see `Lags`).
To *compare* two transported readings (possibly with different
donors, coefficient displacements, or lags), we choose well-arranged
lags called landers.

Each reading gets its own lander. Both use the **same** helper lander:
turns at a split prime with room, at which the compared colors remain in
one common chamber, with fixed margins. Not the clearing prime (whose
size blows up).

At every lag, the system in which they meet uses a clearing donor still
larger (`Vista`). Trip comparison can be done through that system, but
the presence of the helper lander allows it to lift to long comparisons
and their costs to be controlled.

Applied to:

* one-packet recurrence at two donors,
* many displacements at one donor (trace relation),
* detection, with primary p and helper q to park its read.

In our constructions a single ultrafilter of lags is used after all
speeds of the incoming station. Thus the family of vistas is indexed
by lags, and all parking conditions independent of station speed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable (g : Config F) (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  (s : Stage g.d.N) (I : Type)

/-- Donor and lags for a measurement. -/
@[ext] structure Lander where
  d : Donor K
  k : I → s.Packet → ℤ

namespace Lander

variable {g K s I}
variable (x y : Lander g K s I)

/-- Turns of each high leg. -/
def turns (i : I) : g.d.High → ℤ := x.k i ∘ s.pack

def visit : LongVisit g K I := ⟨x.d, x.turns⟩

def lag (i : I) := g.d.highLag x.d.p (x.turns i)

def fold (i : I) := g.d.highFold (x.turns i)

/-- Motion used to specialize, packet by packet. -/
def motion (i : I) := x.d.frobs (x.k i)

/-- Launch from short palette to absolute. -/
def launch (i : I) := g.clock.shift (x.lag i)

/-- Visit at fixed lag. -/
def stop (i : I) : Visit g K := .high x.d (x.turns i)

structure OK (u : UFrame I) : Prop where
  visit : x.visit.OK u
  escapes : Lags.Escapes u x.k

/-- Well-placed relative to a helper.
`offset` means the primary launch is still primary-order-valid at the helper.
In fact the helper sees the original palette shifted by a packetwise constant;
we only need the condition legwise. -/
structure Meets (u : UFrame I) : Prop where
  primary : x.OK u
  helper : y.OK u
  split : g.SplitAt y.d
  distinct : x.d.p ≠ y.d.p
  offset : ∃ δ : g.d.High → ℝ, (∀ j, 0 ≤ δ j) ∧ Monotone δ ∧
    (∀ j, 1/2 + δ j ≤ y.d.P) ∧
    Tendsto (x.lag - y.lag) u.f (𝓝 (g.d.highOnly δ))

def remote (v : I → Vista g K) : LongPlan g K I :=
  ⟨fun i => (v i).r, [x.visit, y.visit]⟩

def host (v : I → Vista g K) (i : I) : AbsPlan g K :=
  ⟨v i, [x.stop i, y.stop i]⟩

structure Room (i : I) (a : Vista g K) : Prop where
  distinct : a.clear.p ≠ x.d.p
  room : ∀ j, 1/2 + x.lag i j ≤ a.B

/-- Parking the pair of visits. -/
structure Parks (u : UFrame I) (v : I → Vista g K) : Prop extends x.Meets y u where
  vista : ∀ᶠ i in u.f, (v i).OK
  left : ∀ᶠ i in u.f, x.Room i (v i)
  right : ∀ᶠ i in u.f, y.Room i (v i)
  ref : ∃ s, Tendsto (fun i => (v i).r - x.lag i) u.f (𝓝 s)

/-- Reindex the lags. -/
def map {J : Type} (f : J → I) : Lander g K s J :=
  ⟨x.d, x.k ∘ f⟩

/-- Subtract displacement powers (for specialization). -/
def minus (e : s.Packet → ℤ) : Lander g K s I :=
  ⟨x.d, fun i => x.k i - e⟩

end Lander

end OAI.NumberTheory.Langlands.ArithmeticShtukas
