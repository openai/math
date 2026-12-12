module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BandLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Width
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
One block, one band. LuteScore, Rack, ModeEstimates width (*Arithmetic estimates*) shorthand.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Groups OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped Alphabet

structure TensorBand where
  I : FI
  R : Region

namespace TensorBand

variable (L : TensorBand)

abbrev n := L.I.α
abbrev X := L.n × Bool → Word L.R
abbrev rack := duetRack L.n L.R
abbrev cut := L.rack.partition
abbrev rank := Nat.card (AllReal (fun _ : Unit => L.n))

variable (l : ℕ → ℕ) (i d : ℕ)
abbrev row := rowReg l L.X i
abbrev area := L.row l i × L.row l i
abbrev strip := L.area l i × Fin d
abbrev box := L.area l i × Bool × Fin d

abbrev span := pageLen Nat.succ

variable (k η : ℝ) (b : ℕ)

abbrev tone := ModeEstimates.count k η b Nat.succ

abbrev tab : Reg ℕ :=
  let r := rowReg (span b) L.X
  (r.prod r).prod (ModeEstimates.modes k η b Nat.succ)

end TensorBand
end OAI.AlgebraicGeometry.ZilberPink.Transport
