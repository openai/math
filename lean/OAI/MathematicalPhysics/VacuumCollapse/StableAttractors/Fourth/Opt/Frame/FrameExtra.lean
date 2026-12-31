module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.FrameAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.FrameAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.Make.Host

-- internal

/-! Supplement to FrameAPI: a host-only estimate for Milieu
(needs just host mildness at point and base conditions, not full ribbon bounds). -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame

set_option autoImplicit false

public section

variable {P : ℋ Pack} {x : ℋ (X 4)}

theorem mild_frame (hb : Ev (Base P)) (hx : Ev (x ∈ P.dom)) (h : Mild ordinary P x)
    (i j : Fin 4) :
    ordinary.Dom ((deck P).host.fr i x j) (unit P j x) := /-impl-/ by
  have a : Make.Point ordinary P x := ⟨hb, hx, h⟩
  have b := (a.calm.rows i j).val.mul_right (unit P j x)
  simp only [one_mul] at b
  exact b

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame
