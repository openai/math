module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Quote

/-!
A matrix gate in a component oscillator measurement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- An extra polynomial factor inserted at one vertical site. It may bring
its own external matrix ports and a small leg with it. -/
structure Gate (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  time : ℝ
  src : Bundle s
  dst : Bundle s
  I : Type
  [finite : Finite I]
  score : I → ℝ
  val : L → I → Block (Poly p Var) src dst

attribute [instance] Gate.finite

namespace Gate

variable (G : Gate s p L)

abbrev tag : Tag N := .single (0, G.time) G.score

/-- Simultaneous range of all polynomial entries at this scale. -/
def range (i : s.ι) : Set (Poly p Var) := {P | ∃ l t y x, P = G.val l t i y x}

structure Legal (M : Osc p L) : Prop where
  src : G.src.At G.time
  dst : G.dst.At G.time
  grade : G.src.grade = G.dst.grade
  here : ∀ᶠ i in s.U, ∀ l t y x, M.Here G.time l (G.val l t i y x)
  tame : Tame s G.range

def total (t : G.I) (i : s.ι) (y : G.dst.Row i) (x : G.src.Row i) : ℝ :=
  G.src.score i x + G.dst.score i y + G.score t

/-- The Gate bound at the default grades. -/
def Fits (f : Frame s) (M : Osc p L) (cost : ℝ) : Prop :=
  ∀ c > cost, ∀ᶠ i in s.U, ∀ l t y x,
    Gauss M.base (G.val l t i y x) ((G.total t i y x - c) * f.k i)

abbrev one (t : ℝ) : Gate s p L where
  time := t
  src := .one
  dst := .one
  I := Unit
  score _ := 0
  val _ _ _ _ _ := 1

end Gate

namespace Frame

variable {D : ProbeData.{1}}
variable (f : Frame s) (r : Reader s (QpBar p) N D) (M : Osc p L)

def entriesGate (c : Caps) (T : Stamp s p N L) (G : Gate s p L)
    (l : L) (t : T.tag.Val × G.I) (i : s.ι)
    (y : (f.Indices M.dom c.2 i × T.rack.dst.Row i) × G.dst.Row i)
    (x : (f.Indices M.dom c.1 i × T.rack.src.Row i) × G.src.Row i) : QpBar p :=
  f.kernel M c l i y.1.1 x.1.1 (T.tile l t.1 i y.1.2 x.1.2 * G.val l t.2 i y.2 x.2)

variable [Finite L]

/-- Measurement at fixed caps, optionally damped, with one gate. -/
def capGate (d : Penalty) (c : Caps) (T : Stamp s p N L) (G : Gate s p L) :
    Probe D L :=
  r.read (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst) (T.tag ⊗ₜₛ G.tag)
    (f.entriesGate M c T G)

/-- Measurement, optionally damped, with one gate. -/
def dampGate (d : Penalty) (T : Stamp s p N L) (G : Gate s p L) : Probe D L :=
  ⨆ c, f.capGate r M d c T G

abbrev quoteGate (T : Stamp s p N L) (G : Gate s p L) : Probe D L :=
  f.dampGate r M noPenalty T G

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
