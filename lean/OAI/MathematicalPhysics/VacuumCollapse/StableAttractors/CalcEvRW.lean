module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerBall

/-!
# Rewriting eventually equal sequences

`evrw [h]`, `derive_ev Foo`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped EvRW

derive_ev Scale.Bd, Scale.Lo, Scale.Mag, Scale.Modt, Scale.Negl

@[ev_congr]
theorem Gauge.ev_dom {E : ℋ (Type*)} [∀ [Cur], Norm E]
    (G : Gauge) (x x' : ℋ E) (y y' : ℋ ℝ)
    (hx : Ev (x = x')) (hy : Ev (y = y')) :
    G.Dom x y ↔ G.Dom x' y' := by
  cases G <;> evrw [hx, hy] <;> rfl

@[ev_congr]
theorem PowerBall.ev_bd {K : Scale} {A : ℋ (Type*)}
    [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
    (B : PowerBall K A) (a : ℝ) (x x' : ℋ A) (hx : Ev (x = x')) :
    B.Bd a x ↔ B.Bd a x' :=
  ⟨fun h => h.congr hx, fun h => h.congr (by evt [hx]; exact hx.symm)⟩

derive_ev PowerBall.Modt, PowerBall.Negl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
