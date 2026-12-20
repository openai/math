module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Time
public import OAI.NumberTheory.HeckeWeil.EN.Frame

/-!
# Tape recode

Send a tape register to a rack with N copies. We also allow other counts,
for the proof with fractionally many copies.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.HeckeWeil G Ent

variable {M : Tape.WeightPlan}

/-- Tape labels at tape indices. -/
abbrev labels (A : Reg M.scale) : Rows ℕ where
  carrier := A
  fin _ := Fintype.ofFinite _

/-- Repeat the labels. -/
abbrev copies (d : ℕ → ℕ) (A : Rows ℕ) : Rows ℕ where
  carrier i := Fin (d i) → A i

abbrev repeatRecode (M : Tape.WeightPlan) (d : ℕ → ℕ) :
    Recode (Ent.frame M.scale) frame where
  obj A := rackReg (copies d (labels A))
  map g y := Equiv.piCongrRight (fun _ => g.down y.n)
  zip _ _ _ := Equiv.arrowProdEquivProdArrow _ _ _ |>.symm
  start y := Equiv.ofUnique Unit (Fin (d y.n) → Unit)
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := rfl
  zip_swap _ _ := rfl
  zip_assoc _ _ _ := rfl
  zip_unitor _ := rfl

/-- The frame assignment used for all output tape symbols. -/
abbrev tapeRecode (M : Tape.WeightPlan) := repeatRecode M N

end OAI.NumberTheory.BSD.RADCOM.CT
