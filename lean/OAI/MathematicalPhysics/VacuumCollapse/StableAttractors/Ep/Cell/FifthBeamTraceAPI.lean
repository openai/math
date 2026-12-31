module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSailing

-- internal

/-!
# Reading cell traces

Read and carry to nearby virtual reference cut using leading propagation.
Here both traces can be read on all slots; at a new slot even with no
incoming trace the value at the starting cut is negligible by support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open Fifth

variable [Epoch] [BeamOK] {c : ℋ Cell} {e b : ℝ} {z z' : ℋ Entry} {m : PlotKind} {τ : RefTime}

theorem give_plots (hc : Ev c.Ok) {u : ℋ (ℝ → Entry)} (h : EntryPlots (view c) m u) :
    FedPlots c.slots m (fun t => c.give (u t)) := /-impl-/ by
  intro i hi
  have ha := has_outCut (slot_has hc hi)
  simp only [give_grab]
  exact ha.plots h

theorem give_real (hc : Ev c.Ok) (h : EntryReal (view c) z) :
    FedReal c.slots (c.give z) := /-impl-/ by
  intro i hi
  have ha := has_outCut (slot_has hc hi)
  simp only [give_grab]
  exact ha.isReal ha.samples h

theorem give_sync (hc : Ev c.Ok) (h : EntrySync (view c) τ z z')
    (ht : τ.has (mark c.outEp)) :
    FedEq c.slots (c.give z) ((c.shift τ.epochs).give z') := /-impl-/ by
  intro i hi
  simp only [give_grab]
  exact out_sync (slot_has hc hi) h ht

theorem give_safe (hc : Ev c.Ok) (he : BeamCap e)
    (hz : (view c).Env carrier e b z) :
    Fed c.slots e (-b-0.001) (c.give z) := /-impl-/ by
  intro i hi
  have ha := has_outCut (slot_has hc hi)
  simp only [give_grab]
  exact ha.safe ha.samples (z_cap he) hz

/-- At a new slot there is no incoming charge. -/
theorem take_new (hc : Ev c.Ok) (hz : (view c).Env carrier e b z)
    {i : ℋ Addr} (hi : Ev (i ∈ c.slots \ c.inputs)) :
    K.TrVanish (c.take z i) := /-impl-/ by
  have hs : Ev (i ∈ c.slots) := by evt [hi]; exact (Finset.mem_sdiff.mp hi).1
  have hp := slot_has hc hs
  simp only [take_grab]
  refine grab_new hp (has_inCut hp).samples hz fun h => ?_
  have hf : Ev False := by
    evt [hc, hs, h, hi, cellNet]
    rw [hc.slot hs] at h
    exact (Finset.mem_sdiff.mp hi).2 h
  exact hf.exists.choose_spec

theorem give_next (hc : Ev c.Ok) (he : Ev (¬ c.Exits)) {i : ℋ Addr}
    (hi : Ev (i ∈ c.slots)) :
    Ev (∀ u, c.give u i = (c.next i).take u (c.nextSlot i)) := /-impl-/ by
  evt [hc, he, hi, cellNet]
  intro u
  rw [give_grab, take_grab, (hc.forward he hi).cut]

omit [BeamOK]

theorem take_linear [Cur] (c : Cell) : IsLinearMap ℂ c.take := /-impl-/ by
  constructor
  · intro u v; funext i
    simp only [Pi.add_apply, take_grab, (grab_linear _).map_add]
  · intro s u; funext i
    simp only [Pi.smul_apply, take_grab, (grab_linear _).map_smul]

theorem give_linear [Cur] (c : Cell) : IsLinearMap ℂ c.give := /-impl-/ by
  constructor
  · intro u v; funext i
    simp only [Pi.add_apply, give_grab, (grab_linear _).map_add]
  · intro s u; funext i
    simp only [Pi.smul_apply, give_grab, (grab_linear _).map_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
