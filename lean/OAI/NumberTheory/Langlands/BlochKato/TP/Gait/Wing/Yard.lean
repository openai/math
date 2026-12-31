module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Label

/-! Finite testing corners.

Deflection test uses two pulses (at pages) and Bank–Wharf ambiguity,
tested in Yard. The rectangle up from the negative bill by two
increments:

* stamps on both axes to reach Bank,
* auxiliary places on both to reach Wharf.

Span input `r` makes Bank large enough for any Comb room. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (d : Desk K) (x y : ℕ) (l : Label K) (k : ℕ)


def port : ℕ →₀ Pole K :=
  Finsupp.single x (d.outlay (d.run k))

def lag : ℕ →₀ Pole K :=
  let a := port d x k
  let b := port d y (l.next k)
  (a + a) + (b + b)

def wharf : ℕ →₀ Pole K :=
  d.zero x - Finsupp.single x (d.run k) + lag d x y l k

def bank (r : ℝ) : ℕ →₀ Pole K :=
  let t : Pole K := banner d.S ((dy k : ℝ)^10 + r)
  d.v + Finsupp.single x t + Finsupp.single y t

def yard (r : ℝ) : ℕ →₀ Pole K :=
  bank d x y k r + lag d x y l k

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
