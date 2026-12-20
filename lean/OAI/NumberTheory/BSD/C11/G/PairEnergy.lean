module
public import OAI.NumberTheory.BSD.C11.G.Pair
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Area

/-! # Energy adds across a pair -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G.Pair
open HeckeWeil.AR ShaFiniteness Stage Obj MeasureTheory

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut} (h : Pair D E F)
include h

private lemma area :
    (fun t => F.call t + F.put (-t)) =
    (fun t => (D.call t + D.put (-t)) + (E.call t + E.put (-t))) := by
  funext
  rw [h.call, h.put, add_add_add_comm]

lemma finite (d : D.Finite) (e : E.Finite) : F.Finite := by
  rw [Degree.finite_iff_area, h.area]
  exact d.integrable_area.add e.integrable_area

lemma energy (d : D.Finite) (e : E.Finite) : F.energy = D.energy + E.energy := by
  rw [(h.finite d e).energy_area, h.area, d.energy_area, e.energy_area]
  exact integral_add d.integrable_area e.integrable_area

end OAI.NumberTheory.BSD.C11.G.Pair
