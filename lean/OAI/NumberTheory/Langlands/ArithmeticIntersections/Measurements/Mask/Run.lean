module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Flight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
Mask implementation. A run is specified by oscillator names and the core prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}

def Tape.ink (t : Tape I L (QpBar p)) (i : I) : Signal p L := fun l => MvPolynomial.C (t.y i l)

def Config.scroll {s : Scale} (r : Config I J W) (a : Apt N) :
    Set (Offer s p N L) :=
  ⋃ w, slate (a.site (r.w w)) id

def Config.index (r : Config I J W) (a : Apt N) (c : LocalScene p N)
    (L : Type) [Finite L] : State c.D.data L :=
  ⨆ w, c.D.record (a.site (r.w w)) id

/-- Mask realization. Core kit uses only record stock and cut oscillators.
We allow any core satisfying the given conditions; in particular needn't
specify auxiliary level/base data in advance. -/
structure Run [Fintype I] [Fintype J] [Fintype W] [Finite L]
    (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N)
    (c : LocalScene p N) (m n : ℕ) where
  hr : r.Valid
  ht : t.Valid r.h
  long : r.Long n
  wire : Wire I J ↪ Var
  core : Kit c.s p N L
  good : core.Good
  dom (o) : o ∈ core.osc.dom ↔ ∃ i s, wire (i,s,none) = o
  fly (i s) : (r.flight n i s).Installed core (wire (i,s,none)) (t.ink i)
  stock : core.stock = r.scroll a
  cost : bill c core .one = (r.index a c L).val.shift (r.fuel n c.frame.m)


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
