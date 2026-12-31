module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

-- internal

/-!
# Access to the sensor

Its view is contained in the interaction cell. Also a Lipschitz bound.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price

open Fifth
variable [Epoch]

theorem detView_sub_cell [BeamOK] [DetectorRecords] (i : ℋ ℤ) (P : ℋ Probe) :
    (detView i P).Sub (Cell.view (Cell.int (.gate (detAddr P)) i)) := /-impl-/ by
  let r : ℋ Bus.Beat := (detReset P false).beat 0
  let c : ℋ Cell := Cell.int (.gate (detAddr P)) i
  let p : ℋ Port := c.port r.out
  have hb : Ev (c.Has p) := by
    have h := (DetectorRecords.valid P false).detector
    evt [cellNet, h.onBoard, h.link, DetectorRecords.addr P false] with hn hg hl he
    have hc : c = Cell.gate r.gate i := by
      change Cell.int (.gate _) _ = _
      rw [← he]; rfl
    change c.Has (c.port _)
    rw [hc]
    apply (Cell.gate_ok hg _).has
    rw [Cell.slots_gate hg]
    exact Finset.mem_union_right _ (Finset.mem_filter.mp hl).1
  intro x hx
  have e [Cur] : c.loc = detCenter i P := event_gate _ _
  have hy : K.Bd (-0.85*qbar) (x-c.loc) := by simp only [e]; exact hx
  have : Ladder := inferInstance
  exact ⟨⟨p, hb, Cell.contact_near (.all rfl) hb (by price) hy⟩, .refl⟩

theorem detView_sub [BeamOK] [DetectorRecords] (i : ℋ ℤ) (P : ℋ Probe) :
    (detView i P).Sub lfView := /-impl-/
  (detView_sub_cell i P).trans (Cell.view_sub _)

open ER

theorem SensorLaw.lip {i : ℋ ℤ} {P : ℋ Probe} {j : ℋ Bool} (h : SensorLaw i P j)
    {f g : ℋ TenF} {d : ℝ}
    (hf : (detView i P).Cap 0.051 f) (hg : (detView i P).Cap 0.051 g)
    (hd : (detView i P).Bd d (f-g)) :
    K.Bd (d + qbar*s + 20000) (sensor i P j f - sensor i P j g) := /-impl-/ by
  have hx : (detView i P).Cap 0.051 (f-g) := hf.sub hg
  apply ((h.add hx hg _).add (h.bd hx hd)).congr
  evt []
  rw [sub_add_cancel]
  abel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
