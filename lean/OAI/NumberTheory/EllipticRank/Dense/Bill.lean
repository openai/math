module
public import OAI.NumberTheory.RankCircuits.Rectangle.Plates
public import OAI.NumberTheory.RankCircuits.HX.SumHom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA HX
set_option synthInstance.maxSize 4096

variable {plain : Bool} (z : Plates plain)
  {I : NSA.Obj.{0}} [z.G.Small I]

/-- The residual mapping the section inputs to a slot. -/
def emitCols (s : Slot) (x y : ℝˢ) (c : I → z.branch) :
    ((Πₕ _ : I, z.V x) ×ₕ z.V y) ⟶ₕ z.X s :=
  (-(Hom.copi (fun i => (z.br s (c i)).comp (z.ev s x)))).copair (z.ev s y)

/-- Mask over a target slot cut. -/
def maskCols (s : Slot) (x y : ℝˢ) (c : I → z.branch)
    (U : (z.X s).Sub) : ((Πₕ _ : I, z.V x) ×ₕ z.V y).Sub :=
  (z.emitCols s x y c).preimage U

/-- Height of mask. -/
def bill (s : Slot) (x y : ℝˢ) (c : I → z.branch) (U : (z.X s).Sub) : z.G.R :=
  z.height (z.maskCols s x y c U).zone

@[legal] theorem legal_emitCols : Legal (@emitCols _ z) := by unfold emitCols; legal

@[legal] theorem legal_maskCols : Legal (@maskCols _ z) := by unfold maskCols; legal

@[legal] theorem legal_bill : Legal (@bill _ z) := by unfold bill; legal

end OAI.NumberTheory.RankCircuits.Square.Plates
