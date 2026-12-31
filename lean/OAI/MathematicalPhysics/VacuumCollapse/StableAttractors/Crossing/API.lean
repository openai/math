module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Definitions
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab.Asymptotic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Recurrence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Readback -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab.Vanishing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI

-- internal

/-!
# Crossing the radial threshold

Main estimate `crossing`, at a fixed trial. Compare [V]. See module `Lab` for the three main steps behind the assembly below.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

open Wave Wave.HF ER Render

/-- Radial crossing (V G2.1–4): under pulse annihilation, gain
one derivative on the two adjoint components at the seam
(here in shifted orders). -/
theorem crossing {c : Source.Config} [c.Ready] {T : Trial c}
    (ht : T.Good) (hr : T.frozen.Red T.metric T.L T.v.κ c.r)
    {y : Bool → ℝ → V 3 IdS} (hy : ∀ e, Sol T e (y e))
    {f h : V 3 IdS}
    (hf : FromSigns T.L y 1 (dispSym T.wave) f)
    (hh : FromSigns T.L y 0 (velSym T.wave) h)
    (htest : Flux T f h) :
    (H 3 IdS).Has (-1) f ∧ (H 3 IdS).Has 0 h := /-impl-/ by
  obtain ⟨south, ns, _⟩ := ht.opt.ns
  obtain ⟨C, A, hA⟩ := hr.toOptic.split (wave_like ht) true
  let m : Lab := ⟨c, inferInstance, T, ht, hr, A, ⟨C, hA⟩, south, ns⟩
  obtain ⟨w, w', trace, reads⟩ := m.trace hy hf hh
  obtain ⟨W, obs, reads⟩ := m.recurrence trace reads
  exact m.regular reads (m.vanishing obs reads htest)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
