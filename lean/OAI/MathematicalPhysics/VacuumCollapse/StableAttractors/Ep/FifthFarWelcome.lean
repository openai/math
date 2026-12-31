module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Visit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneInterfaceSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym

/-! # Receive interface data on a visiting track -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped EvRW

open Kit

derive_ev Sill.Interface

variable [Epoch] {p : ℋ Port} {i j : ℋ ℤ} {g : ℋ Addr}

/-- At either end, the interface uses local slot and coordinates
(duct width units for its last argument). -/
theorem interface_visit [GateInterfaces] (v : Ev (Visits p i (.gate g) j)) :
    Sill.Interface (sillAt g j)
      (optic.label (board.localPort g p)) (optic.chirp (board.localPort g p))
      (duct p i) (fun y => toLocal p (.gate g) (H.val⁻¹ • y)) := by
  rcases visit_gate v with ⟨e, t⟩ | ⟨n, w, e, t⟩
  · have T : Ev ((fun y => toLocal p (.gate g) (H.val⁻¹ • y)) = id) := by
      evt [e]; funext; simp [toLocal, Port.birth, e, smul_inv_smul₀ H.pos.ne']
    evrw [T, e, t]
    simpa [Board.localPort] using GateInterfaces.launch i (v.mono fun h => h.1.1)
  · have h : Ev (board.localPort g p = board.dst p) := by
      evt [n]; simp only [Board.localPort, ite_eq_right n]
    have T : Ev ((fun y => toLocal p (.gate g) (H.val⁻¹ • y)) = (optic.tx p).go) := by
      evt [n]; funext; simp [toLocal, Port.birth, n, smul_inv_smul₀ H.pos.ne']
    evrw [h, T, e, t]
    exact GateInterfaces.receive i w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
