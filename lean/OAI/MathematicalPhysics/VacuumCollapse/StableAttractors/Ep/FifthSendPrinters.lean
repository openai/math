module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendInstalled
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPass
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinalKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Check
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- end internal

/-!
# Printing beams on the installed layout

The printers are precisely the final gates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

open Fifth
open scoped Accelerate

namespace WireStation

variable [Epoch]

lemma finals : Ev (∀ i ∈ fibres, finalGate i ∈ layout) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hi =>
    Installed.single (Installed.right (block hi))

variable [Designed] [FinalKit]

lemma prints : Ev (∀ p b, board.Prints p b ↔ ∃ i ∈ fibres, p = i.port ∧ b = i.sender) := by
  refine Ev.forall_iff.mpr fun p => Ev.forall_iff.mpr fun b => Ev.iff_iff.mpr ⟨?_, ?_⟩
  · intro hp
    let g : ℋ Gate := layout.get p.gate
    have hg : OnBoard g := get_onBoard (hp.mono fun h => h.1.1)
    have he : Ev (g.port p.label = p) := hp.mono fun h => Layout.port_get h.1.1
    have h : Ev (g.Prints p.label b) := by
      evt [hg, design_ok.wired, hp, he] with m w hp he
      exact (w.prints m).mp (by rwa [he])
    have hz : Ev (g.zone = .send b) := by
      evt [hg.discipline, h] with d h
      exact d.prints _ _ h
    obtain ⟨i, hi, hs, (e | ⟨_, _, _, _, e⟩)⟩ := FinalKit.sender_cases hg hz
    · evt [e, hi, hs, h, he] with e hi hs h he
      refine ⟨i, hi, ?_, hs.symm⟩
      rw [e, Wire.prints_iff] at h
      rw [e, h.1] at he
      exact he.symm
    · evt [h, e] with h e
      obtain ⟨_, h⟩ := h
      rw [e, Relay.Hop.emits] at h
      cases h
  · intro h
    evt [h, finals, design_ok.wired] with h f w
    obtain ⟨i, hi, r, s⟩ := h
    rw [r, s]
    exact (w.prints (a := []) (f i hi)).mpr ((Wire.prints_iff ..).mpr ⟨rfl, rfl⟩)

lemma kits : Printers where
  final_mem := finals
  prints_iff := prints
  print_label := by
    evt [finals, prints, design_ok.wired] with f p w
    rintro _ ⟨_, h⟩
    obtain ⟨i, hi, rfl, _⟩ := (p _ _).mp h
    exact (w.label (a := []) (f i hi)).trans (Wire.out i)
  print_room := by
    evt [finals, prints, design_ok.wired, Wire.bias_small] with f p w hs
    rintro _ ⟨_, h⟩
    obtain ⟨i, hi, rfl, _⟩ := (p _ _).mp h
    rintro ⟨k, a⟩ hq e
    change (finalGate i).addr = k at e
    subst k
    have ha := (w.hasPort (a := a) (f i hi)).mp hq
    have el : optic.label ⟨_, a⟩ = _ := w.label (a := a) (f i hi)
    rw [el]
    have m := (Wire.margin i hs ha).2
    exact ⟨m.1, fun hn => m.2 (by rintro rfl; exact hn rfl)⟩

end WireStation

-- end internal

/-- Identification and geometry of printing beams. -/
public theorem printers : Usually Printers := /-impl-/ by
  generic e =>
    have : Assembled := demand% assembled
    have : FinalKit := demand% finalKit
    exact WireStation.kits

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
