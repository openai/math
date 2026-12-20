module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Q

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy

variable {B : Blocks} {v : Dims B} (O : Orchard v)

def euler : Euler v := ∑ a, O.w a • (O.g a).Q (O.g a)

lemma euler_apply (X Y : Form v) :
    O.euler X Y = ∑ a, O.w a * (O.g a).Q (O.g a) X Y := by
  simp only [euler, sum_apply, smul_apply, smul_eq_mul]

lemma euler_symm : Euler.IsSymm O.euler := by
  intro X Y
  rw [euler_apply, euler_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg _ ((O.g a).Q_symm (O.g a) X Y)

end OAI.NumberTheory.BSD.RADCOM.Orchard
