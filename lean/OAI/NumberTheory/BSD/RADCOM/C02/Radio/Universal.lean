module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Query
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C02.Tone
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Input
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Printer

/-!
# Universal signal palette

Once the printers are fixed, we are ready to fill in the signal signature on our
base register scheme. We'll use **all rays verified for mixed comparison**:
a family of rays (one per outer world/sample) tracing points represented by
right tanks of aligned pairs, with common exact displacement law. The left
tanks must come from one eligible path in our grammar, and prices against
the origin must match the exponential moments exactly.

Then `meter` and `room` are respectively the base scheme with extra legs for
separation and the base scheme proper. The physical interpretation of all signals
is part of their definition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT

open C02 Stamp Print Enlarge
open OAI.NumberTheory.HeckeWeil G AR T
open MeasureTheory

variable {P τ : Type} {ν : P → ℝ}
  {R : Rhythm ν} {w : ℕ → P → World Coord} {D : Decor τ}

/-- Family of printers. -/
abbrev Band (R : Rhythm ν) (w : ℕ → P → World Coord) (D : Decor τ) :=
  ∀ a : R.Beat, Printer (w a.i a.v).setup D

namespace Band

variable (U : Band R w D) (G : Grammar w)

abbrev web (a : R.Beat) := restriction (U a).W

abbrev base (a : R.Beat) := Mark.base (U.web a)

abbrev Song (A : frame) := ∀ a, ℝ → U.base a A


/-- The exactness property on the left partner, at one world. -/
structure Note {K : Type} [Field K] [CharZero K] {S : Setup K Coord}
    (F : Printer S D) (A : Rows Coord) (x : F.X A) (z : Mark.base F.W A) : Prop where
  align : ∃ y, (F.bare A).Align x y ∧ F.point y = z
  exact (J : ℝ) (hJ : 0 < J) :
    (F.bare A).R x (F.X A).o J = ∫ s, Real.exp (s / J) ∂(displ z 0)

/-- An eligible left route sponsoring the physical signal. -/
structure Surf {A : frame} (fee : ℝ) (z : U.Song A) (x : Route w A) : Prop where
  tone : Tone z
  ok : G.OK A fee x
  near (i v) {t} : 0 < t → Near (w i v).setup.u (x i v t)
  live (i v) {t} : 0 < t → Live (w i v).setup.u (x i v t)
  note (a : R.Beat) {t} (ht : 0 < t) :
    Note (U a) (input A) ((U a).deck (input A) (x a.i a.v t)) (z a t)

/-- Verified signal with declared fee. -/
structure Wave (A : frame) where
  fee : ℝ
  song : U.Song A
  surf : ∃ x : Route w A, U.Surf G fee song x

/-- Universal palette. -/
abbrev signals : Signals frame := ⟨U.Wave G, Wave.fee⟩


abbrev meter (a : R.Beat) : Meter (U.signals G) τ :=
  { W := U.web a
    play := fun x => x.song a }

abbrev room (a : R.Beat) : Room (U.signals G) :=
  (U.meter G a).room

variable {U G} {A : frame}

lemma Wave.tone (z : U.Wave G A) : Tone z.song :=
  let ⟨_, h⟩ := z.surf
  h.tone

lemma Surf.valid {z : U.Song A} {x : Route w A} {c} (h : U.Surf G c z x) :
    x.Valid where
  caged i v _ ht := ⟨1, h.near i v ht _ one_pos⟩
  live := h.live

lemma clear [DisplAPI.{1}] (U : Band R w D) (G : Grammar w) : Clear (U.room G) where
  zero a _ x := x.tone.zero a
  ray a _ x := x.tone.ray a
  speed x := x.tone.sound.speed
  len_eq a b _ x := x.tone.sound.len_eq a b
  tails x := x.tone.sound.tails

end Band
end OAI.NumberTheory.BSD.RADCOM.CT
