module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Run

/-! Hyper corners of the deflection test. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : Batch}

variable (K I) in
structure Trip where
  d : Desk K
  x : ℕ
  y : ℕ
  l : ℕ → Label K
  k : ℕ → ℕ
  r : HB I

namespace Trip

variable (t : Trip K I)

structure Road : Prop where
  valid : t.d.Valid
  ne : t.x ≠ t.y
  drive : Drive t.l t.k

structure Run : Prop extends t.Road where
  radius : 0 ≤ t.r

abbrev ky := following t.l t.k
abbrev S := t.d.S
abbrev p := pace I t.k
abbrev q := pace I t.ky
abbrev base := t.d.base I
abbrev E := path I t.l
abbrev cut : HD I K := seam t.x t.y t.E
abbrev fare : HD I K := fee I t.S t.x t.k
abbrev stamp (i : ℕ) (h : HB I) : HD I K := mark i (HP.stamp t.S h)

abbrev ix := t.d.start I t.x
abbrev iy := t.d.start I t.y
abbrev bx := t.d.bill I t.x t.k
abbrev by' := t.d.bill I t.y t.ky
abbrev a := t.d.Page I t.x t.k
abbrev b := t.d.Page I t.y t.ky
abbrev ax := t.d.spend t.x (t.d.stripe I t.k)
abbrev ay := t.d.spend t.y (t.d.stripe I t.ky)

def sun := t.p^10 + t.r

def g := t.base + t.stamp t.x t.sun + t.stamp t.y t.sun

def lag := (t.ax + t.ax) + (t.ay + t.ay)

def w := t.bx + t.lag

def v := t.g + t.lag

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
