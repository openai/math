module

public import OAI.NumberTheory.BSD.C13.Layout.Paste
public import OAI.NumberTheory.BSD.C07.Pair.Plus.View

/-!
# All-axis view on the vertical system
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13
open C07

variable (X : Case) (d : ℕ)

def vView : View (Fin d) (yScope X d) := View.all (yEquiv X d)

theorem vView_valid : (vView X d).Valid .E :=
  View.valid_all _ (y_uniform X d)

theorem vView_e (j : yScope X d) : (vView X d).e j = yEquiv X d j := rfl

theorem vView_e_y (i : Fin d) : (vView X d).e ⟨y X i, y_mem X i⟩ = i := yEquiv_y X i

theorem vView_fill (a : yScope X d → ℚ) :
    (vView X d).fill a = fun i => a ⟨y X i, y_mem X i⟩ :=
  View.fill_all _ _

end OAI.NumberTheory.BSD.C13
