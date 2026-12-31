module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pattern
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Circuit
public import OAI.NumberTheory.Langlands.Reel.Phase
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Calibrated channels

A circuit is available anywhere its primitives can be read. Hence the
same circuit can be used for all tests sharing the leg positions; there
is no need to weaken the circuit at slope changes in the relay arguments,
or to adjust the table in passing to flipped tests (flip the positions
instead).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter
open scoped Topology

variable {K I : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- Requested leg positions. A relation between word-phase readings and
limiting positions. -/
abbrev LegList (C : Reel K) (k : I → ℕ) :=
  (∀ i, C.A (k i)) → TimeGroup C.base.G → Prop

variable {C : Reel K} {D : Hub}

namespace LegList

def empty {k : I → ℕ} : LegList C k := fun _ _ => False

/-- Use this list on the forward theater if the input list concerns the
flipped theater. -/
def check {k : I → ℕ} (L : LegList C k) : LegList C k :=
  fun g z => L (fun i => (g i)⁻¹) z⁻¹

variable (U : UFrame I) (k : I → ℕ)

/-- At one relative position. -/
def atPos (w : ∀ i, TimeGroup (C.G (k i))) : LegList C k :=
  fun g z =>
    (fun i => C.record (k i) (w i)) = g ∧ C.paint z.2 = 1 ∧
    Tendsto (fun i => C.blur (k i) (w i)) U.f (𝓝 z)

/-- List of all the legs at a ray phase. -/
def around {p : Nat.Primes} (w : ∀ i, PhasePair (C.G (k i)) p) : LegList C k :=
  fun g z => ∃ n : ℤ, atPos U k (fun i => C.leg (k i) n (w i)) g z

end LegList

/-- Allow a circuit to play as an edge set. -/
abbrev Circuit.edges {κ : Type} {E : κ → Type} {W : I → Type}
    [∀ i, CommRing (W i)] {q : Filter I} (F : Circuit q W E) : EdgeSet E W :=
  fun S T A M => F S T A M

variable (P : Pattern C D) (U : UFrame I) (k : I → ℕ)

abbrev Pattern.Channels := Circuit U.f (fun i => D.W (k i)) P.shape

variable (pick : ∀ i, ℂ → D.W (k i)) (L : LegList C k)

/-- Circuit hearing all requests. -/
structure Tunes (F : P.Channels U k) : Prop where
  base : BaseTable P k U.f pick F.edges
  leg {g z} : L g z → LegTable P k F.edges g z

/-- Minimal circuit with prescribed primitives. -/
def Pattern.circuit : P.Channels U k :=
  Circuit.all (Tunes P U k pick L)

theorem Pattern.tunes : Tunes P U k pick L (P.circuit U k pick L) where
  base := {
    fixed a _ _ lt b _ h := h.base.fixed a lt b
    clear a _ _ lt b _ _ hlim _ h := h.base.clear a lt b hlim
    column r _ h := h.base.column r
  }
  leg mem := {
    scalar r j _ h := (h.leg mem).scalar r j
    op r j _ h := (h.leg mem).op r j
    row r j _ h := (h.leg mem).row r j
  }

end OAI.NumberTheory.Langlands.BlochKato.Cal
