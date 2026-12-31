module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Hall
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Channels
import Mathlib.Tactic.Linarith

/-!
# Signals and raw channels

There are two raw channel kinds. Green = C (vertical relative
reading convention), Red = D (opposite). `right=true` for D.

The palette offsets serve calibration, while our actual readings only
see the differences of exponents from the offset. A reading `signal`
is the *raw* reading on one of n columns. It is cleared at an axis
patch (not divided!). Colored reading is the twist multiple of it.

At a dot we have a canonical circuit of word and complex operations.
The local market concerns transfer of raw signals. We will only need
left actions, hence channels see n×n matrices lifted to square markers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Cal Matrix Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

/-- Raw signal on a single column. The relative high-pitch channel
of kind D uses the opposite frame. -/
def Seat.signal (s : Seat) (g : Gear B) {k : ℕ} (l : B.C.A k) :
    Reel.Read B.D n 1 k :=
  match s.patch with
  | .rel => if s.right B then B.Y.tilde B.τ k l else B.Y.O k l
  | .axis true p => (g.pair p k).ver l
  | .axis false p => (g.pair p k).hor l

def Seat.twist (s : Seat) (B : Movie K n 1) {k : ℕ} (l : B.C.A k) : (B.D.W k)ˣ :=
  B.F.omega k l ^ expo B s.color

def Seat.colored (s : Seat) (g : Gear B) {k : ℕ} (l : B.C.A k) :=
  (s.twist B l).val • s.signal g l

variable [NeZero n]

abbrev pattern (B : Movie K n 1) : Pattern B.C B.D where
  R := Unit
  J := Option Bool
  n := fun _ => n
  F := B.F
  τ := fun _ => B.τ
  j₀ := none
  e j := expo B j + (5 * (n+1 : ℤ) * B.d)

lemma valid_pattern (h : B.SW) : (pattern B).Valid B.d := by
  have hd := (Nat.zero_le _).trans_lt h.tint.budget
  have hn : 0 < n := NeZero.pos n
  refine ⟨h.film, fun _ => h.tint, hd, fun j => ?_, fun r j => ?_⟩
  · change _ < expo B j + _
    rcases j with _|(_|_) <;> simp only [expo] <;> nlinarith
  · change 4 * (n : ℤ) * B.d < expo B j + _
    rcases j with _|(_|_) <;> simp only [expo] <;> nlinarith

def stamp (B : Movie K n 1) (right : Bool) (color : Option Bool) :
    Stack (pattern B).shape (Sq n) :=
  if right then (pattern B).stamp (.d () color) 1
  else (pattern B).stamp (.c () color) 1

def Seat.stamp (s : Seat) (B : Movie K n 1) := SW.stamp B (s.right B) s.color

abbrev raw (B : Movie K n 1) (right : Bool) := stamp B right none

namespace Wave

variable (W : Wave B) {p : Nat.Primes}

abbrev word (z : W.Ω p) := B.D.W (W.k z.1)

abbrev Song (p : Nat.Primes) :=
  ∀ z : W.Ω p, Reel.Read B.D n 1 (W.k z.1)

abbrev Op (p : Nat.Primes) :=
  ∀ z : W.Ω p, Matrix (Fin n) (Fin n) (W.word z)

def circuit (w : W.Dot p) : Circuit w.f W.word (pattern B).shape :=
  (pattern B).circuit w.u (fun z => W.k z.1) (fun z => W.pick z.1)
    (LegList.around w.u (fun z => W.k z.1) Sigma.snd)

/-- Patch the seat's raw signal into song at this beam. -/
def song (s : Seat) (g : Gear B) (b : Beam) : W.Song p :=
  fun z => s.signal g (W.label b z.1 z.2)

end Wave

abbrev Box (n : ℕ) := Matrix (Sq n) (Sq n) ℂ

variable {W : Wave B} {p : Nat.Primes}

/-- Channel from raw kind x to raw kind y. Physical left action paired
with complex action on the square. -/
def Channel (w : W.Dot p) (x y : Bool) (A : W.Op p) (M : Box n) : Prop :=
  W.circuit w (raw B x) (raw B y) (fun z => opPin (A z)) M

/-- What signals are heard, kind by kind at a vertex.
A partial graph, not a total function. -/
structure Audio (w : W.Dot p) (m : Type) where
  plays : Bool → W.Song p → Matrix (Sq n) m ℂ → Prop
  congr {x f A g C} : plays x f A → (∀ᶠ z in w.f, f z = g z) → A = C → plays x g C
  unique {x f A C} : plays x f A → plays x f C → A = C
  sub {x f A g C} : plays x f A → plays x g C → plays x (f - g) (A - C)
  add {x f A g C} : plays x f A → plays x g C → plays x (f + g) (A + C)
  mul {x f A y C M} : Channel w x y C M → plays x f A →
    plays y (fun z => C z * f z) (M * A)

instance {w : W.Dot p} {m : Type} : CoeFun (Audio w m) (fun _ =>
    Bool → W.Song p → Matrix (Sq n) m ℂ → Prop) :=
  ⟨Audio.plays⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
