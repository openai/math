module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDomainAux

-- internal

/-!
# Point values of classical trace representatives
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CylReg

set_option autoImplicit false

noncomputable section

open Set

variable {ι : Type} [Fintype ι] {D : Set (X 3)} {t u r : ℝ} {h : X 4 → ι → ℝ}
  {x : State ι}

theorem trace_point_out (hh : CylReg 2 .out D t u h) (hd : CylDomain D) (htu : t < u)
    (hr : r ∈ Icc t u) (hx : (Y ι).Has 5 x)
    (he : cylTrace .out D h r = Boundary.out.cut D x) {z : X 3} (hz : z ∈ D) :
    x.value z = (fun i => (h (X.cons r z) i : ℂ), fun i => (pd 0 h (X.cons r z) i : ℂ)) := /-impl-/ by
  exact hh.point hd htu hr hx (by simp) he hz

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CylReg
