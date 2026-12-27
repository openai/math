module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Unary

/-! Two distinct pencil slots and their joint program. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open P2 P3.Jets

structure Twin where
  s : PencilSlot
  t : PencilSlot
  hs : s.P.Fit
  ht : t.P.Fit
  ne : s ≠ t

namespace Twin
variable (D : Twin)

@[instance_reducible] def program : Program Bool where
  s := Bool.rec D.s D.t
  inj := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (D.ne h).elim
    · exact (D.ne h.symm).elim
    · rfl
  fit := by rintro (_|_); exact D.hs; exact D.ht

abbrev cols (n : ℕ) := Axes D.s.P D.s.a D.t.P D.t.a n.factorial

def addr (n : ℕ) : Canvas.Box D.program.P D.program.a n ≃ D.cols n where
  toFun x := ⟨x false, x true⟩
  invFun y := Bool.rec y.1 y.2
  left_inv _ := funext (Bool.rec rfl rfl)
  right_inv _ := rfl

end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
