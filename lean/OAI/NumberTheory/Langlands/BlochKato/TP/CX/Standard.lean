module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gamma
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.PopMatrix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderPalette

/-!
# The standard catalyst rack
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point}

variable {U P X : Hull E I K} {D ι : Type}

/-- Generators by all pencil seams. Orientation: movement from y to x,
fixed fee paid at x. -/
abbrev standard (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (d : Dock U P X) (rp : Roll P.F (D × ι)) (rx : Roll X.F (D × ι)) (x y : ℕ) :
    Rack ι ((D × ι) × D) d where
  r := mark x (HP.stamp S HB.cubeFee)
  allowed := Pencil π p.P
  cut := seam x y
  gmP A := Rotor.gCount (rp.move x y A _)
  gmX A := Rotor.gCount (rx.move x y A _)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
