module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.CoreSun

/-!
# Passenger split geometry: vocabulary

`trim`: pole on the header place, of given width.
`crown`: pole at infinity.
`spur`: complementary box after trimming a prefix.
`seat`: spectator-y unit-width prefix of sun(x,h).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def trim (d : Desk K) (t : ℝ) : Pole K :=
  Pole.pin K (t • Pin.base (firstPlace d.S))

variable (K) in
def crown (t : ℝ) : Pole K :=
  Pole.pin K (t • Pin.H)

def spur (v : ℕ →₀ Pole K) (x : ℕ) (t : ℝ) : ℕ →₀ Pole K :=
  v - Finsupp.single x (crown K t)

def seat (d : Desk K) (x y : ℕ) (h : ℝ) : ℕ →₀ Pole K :=
  d.sun x h - Finsupp.single y (trim d (d.width y - 1))

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
