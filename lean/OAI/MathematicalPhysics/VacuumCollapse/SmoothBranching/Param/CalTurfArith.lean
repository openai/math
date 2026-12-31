module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Parameter arithmetic in Turf

Import this for `Turf.Valid` and `upar`. See Ultra/UPar.lean (end of file)
for tactic documentation; here are some examples of use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param

set_option autoImplicit false
open scoped Ultra.UPar
open Ultra Param

example (θ : Turf) (h : θ.Valid) : θ.α < (θ.M : ℝ)⁻¹ := by upar at h.tower

example (θ : Turf) (h : θ.Valid) (n : ℕ) (hn : n ≤ θ.B * θ.L) :
    n < θ.S / 3 := by upar at h.tower [hn]

example : Ev (turf.M < turf.B ∧ turf.α < turf.Splan) := by upar

public lemma std_turf : Std 2500 turf := by upar

example : Ev (σF < 0.76*δ ∧ σF > 0.74*δ) := by upar
example : Ev (σE < 1.31*δ ∧ σE > 1.29*δ) := by upar

example (x y z : Hy ℝ) (hx : Ev (x < y * α + w)) (hy : Ev (y ≤ z)) (hz : Ev (1 ≤ z)) :
    Ev (x ≤ eta * z) := by upar [hx, hy, hz]

example : Ev ((giant 30 / M) * M = giant 30) := by upar

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param
