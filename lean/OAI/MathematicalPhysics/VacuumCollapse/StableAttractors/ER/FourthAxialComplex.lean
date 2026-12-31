module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import Mathlib.Analysis.Complex.Basic

/-!
# Complexified constraint and gauge readings
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

noncomputable section

@[expose] public section

/-- First-order local constraint operator in frozen gauge.
Only the displayed arguments of the inputs are used by `Inp.linC`. -/
def Raw.linCT {R : Type*} [CommRing R] [Algebra ℚ R]
    (g u : Ten R) (p : Four (Ten R)) (a : Aux R)
    (h : Ten R) (dh : Four (Ten R)) : Four R :=
  (Inp.mk g p 0 (Data.mk a 0 0 0)).linC u (Inp.mk h dh 0 0)

theorem Frozen.linC_eq_linCT (s : Frozen) (g h : TenF) (x : X 4) :
    s.linC g h x = Raw.linCT (g x) (invTen (g x)) (grad4 g x) (s.a x)
      (h x) (grad4 h x) := rfl

def Frozen.linCℂ (s : Frozen) (g : TenF) (h : X 4 → Ten ℂ) (x : X 4) : Four ℂ :=
  Raw.linCT (fun i => g x i) (fun i => invTen (g x) i)
    (fun k i => grad4 g x k i) (fun i => s.a x i)
    (h x) (grad4 h x)

def Frozen.Jℂ (s : Frozen) (g : TenF) (v : X 4 → Four ℂ) (x : X 4) : Ten ℂ :=
  Raw.J (fun i => g x i) (fun k i => grad4 g x k i)
    (fun i => s.a x (.z i)) (v x) (grad4 v x)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
