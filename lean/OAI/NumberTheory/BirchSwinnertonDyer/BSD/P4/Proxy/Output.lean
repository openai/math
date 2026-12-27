module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Trade

/-! Supply of cheap proxies. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy
open P2 _root_.CategoryTheory CategoryTheory

public theorem vouch_output (R : Realization) [R.World]
    {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
    (h : Coeff.Vouch i j) (s : Matrix.Splitting i.matrix j.matrix) :
    Nonempty (Output R s) := by
  exact make_output R h s

public theorem have_output (R : Realization) [R.World]
    {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
    (h : Coeff.Stamp i j) (s : Matrix.Splitting i.matrix j.matrix) :
    Nonempty (Output R s) :=
  vouch_output R h.vouch s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy
