module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.ExtendRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectBridge.GaugeShadow

/-!
# Rectangle restriction in slice gauges

Faithful after any left exact realizations.
Full for refinable operations after slice gauge changes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2.Realization
open Log P3

variable (R : Realization) [R.World] {I : Type} [Finite I] (B : AxBlock ℝ I)

variable {D : Type*} [Category* D] [Abelian D]

theorem rect_faithful (B' : AxBlock ℝ I)
    (L : Obj (RawOver (R.palette B.s)) ⥤ D)
    (L' : Obj (RawOver (R.palette B'.s)) ⥤ D)
    [PreservesFiniteLimits L] [PreservesFiniteLimits L'] :
    RectFaithful (P2.Γ (R.frame.mat B) ⋙ L) (P2.Γ (R.frame.mat B') ⋙ L') := by
  intro J u v; exact RectBridge.rect_faithful R B B' L L'

theorem rect_full_gauge (U : R.sat.C) (m : ℕ) :
    RectFull (P2.Γ (R.frame.mat B) ⋙ Obj.change (RawOver.forget _ ⋙ R.gauge U m))
      (P2.Γ (R.frame.mat B) ⋙ Obj.change (RawOver.forget _ ⋙ R.gauge U m)) := by
  intro J u v; exact RectBridge.rect_full_gauge R B U m

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
