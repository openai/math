module

public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic

/-!
# Desk: widths, poles and pages

A vertex page is a rectangular pulse chamber, at width exactly
the price of a puncture stamp. A file starts at a zero-width
balance, subtracting a pin (the header) on one finite stamp place;
after that we use the same dyadic schedule at every vertex.
A spare place off the stamp is used for realizing stamp
jets on pulses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
structure Desk where
  b : ℕ → ℝ
  S : Finset (Place ℚ)
  v : ℕ →₀ Pole K

abbrev window (S : Finset (Place ℚ)) : Finset (Place ℚ) :=
  S.erase (.infinite default)

def firstPlace (S : Finset (Place ℚ)) : Place ℚ :=
  if h : (window S).Nonempty then h.choose else .infinite default

def sparePlace (S : Finset (Place ℚ)) : Place ℚ :=
  (Infinite.exists_notMem_finset S).choose

def banner (S : Finset (Place ℚ)) (t : ℝ) : Pole K :=
  Pole.pin K (∑ w ∈ S, t • Pin.base w)

def dy (k : ℕ) : ℕ := 2 ^ k

def days (k : ℕ) : ℝ := (dy k : ℝ)^10

namespace Desk

variable (d : Desk K)

def width (x : ℕ) : ℝ := d.b x + Pole.width (d.v x)

structure Valid : Prop where
  warm (x) : 0 < d.width x
  openWindow : (window d.S).Nonempty

def header (x : ℕ) : Pole K :=
  Pole.pin K (d.width x • Pin.base (firstPlace d.S))

/-- The pin pole used to widen to a critical rectangle, away from stamp. -/
def outlay (u : Pole K) : Pole K :=
  Pole.pin K (Pole.width u • Pin.base (sparePlace d.S))

def zero (x : ℕ) : ℕ →₀ Pole K :=
  d.v - Finsupp.single x (d.header x)

/-- Page for increment u beyond header. -/
def pad (x : ℕ) (u : Pole K) : ℕ →₀ Pole K :=
  d.zero x + Finsupp.single x (d.outlay u)

/-- Increment from header to dyadic page k. -/
def run (k : ℕ) : Pole K := banner d.S (days k)

/-- Increment from header to a finite shave, for sufficiently large t. -/
def flush (x : ℕ) (t : ℝ) : Pole K :=
  banner (window d.S) t - d.header x

def page (x : ℕ) (k : ℕ) : ℕ →₀ Pole K := d.pad x (d.run k)

def shave (x : ℕ) (t : ℝ) : ℕ →₀ Pole K := d.pad x (d.flush x t)

/-- Acceptable increment. -/
def Nice (u : Pole K) : Prop :=
  0 ≤ u ∧ ∃ r : ℝ, u ≤ banner d.S r

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
