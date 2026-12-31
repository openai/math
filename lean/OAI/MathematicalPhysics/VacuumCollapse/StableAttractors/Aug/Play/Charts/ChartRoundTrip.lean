module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull

-- internal

/-!
# Round trips for tensors between aligned and lab coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts

set_option autoImplicit false

open ER

variable {c : Source.Config} {p : Play c} {k : ℕ∞}

public lemma pull_psi_phi (h : p.Charts k) (hk : 1 ≤ k) (f : TenF) :
    pullTen p.psi (pullTen p.phi f) = f := /-impl-/ by
  funext x
  rw [← pullTen_comp ((h.phi_reg _).diff hk) ((h.psi_reg _).diff hk),
    show p.phi ∘ p.psi = id from funext h.phi_psi, pullTen_id]

public lemma pull_phi_psi (h : p.Charts k) (hk : 1 ≤ k) (f : TenF) :
    pullTen p.phi (pullTen p.psi f) = f := /-impl-/ by
  funext x
  rw [← pullTen_comp ((h.psi_reg _).diff hk) ((h.phi_reg _).diff hk),
    show p.psi ∘ p.phi = id from funext h.psi_phi, pullTen_id]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts
