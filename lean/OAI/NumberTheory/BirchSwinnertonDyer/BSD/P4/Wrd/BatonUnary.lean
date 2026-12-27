module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baton
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary

/-! `UnaryCtrl` accessor -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

lemma unaryCtrl_baton {I : Type} {u : I → ℝ} {x y : I → Wrd Unit}
    {f : ∀ i, Matrix (y i).ι (x i).ι ℤ} :
    UnaryCtrl u x y f ↔ Baton u x y f := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
