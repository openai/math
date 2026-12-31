module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Extraction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.Corners
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Small
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Shrink
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor
import OAI.NumberTheory.Langlands.CutCylinderMap

/-!
# High-support geometry
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem gainTheory [Zoom] [ZoomGeometry] : GainTheory := by
  let := arrowTheory
  constructor
  intro G ι _ _ _ _ _ _ _ _ _ S A _ h
  exact {
    toScene := h
    toCorners := h.corners
    toProbeLaws := h.probeLaws
    chart := Chart.exists_width G ι
    size_val D := D.size h.mds
    ev_disjoint D f := by
      filter_upwards [Abundance.ev_notMem (D.countable h)] with i hi
      have on : D.Onto i := Classical.byContradiction hi
      exact on.disjoint_slot h.mds f
    invariant_inf := by
      -- As Invariant.inf in Slots.DivisorValue; avoiding imports
      intro e W K u v
      change A.Invariant e (fun P => W P ⊓ K P)
      exact {
        has hp := (u.has hp).inf (v.has hp)
        smul hp g := by rw [Cut.smul_inf,u.smul hp,v.smul hp]
        image hp hq a := by rw [a.iso.image_inf (u.has hp),u.image hp hq a,v.image hp hq a]
      }
    carrier_hi := by
      intro e W _ Q hq he
      refine ⟨Ivl.has_hi _, ?_⟩
      intro P F d _ hp hf
      have t : A.Prism P Q F := ⟨h.toSeams, Chart.apart_iff.mpr d, hq, hf, by rwa [hp,hf]⟩
      rw [Slots.Carried, Ivl.cyl_hi, ← Ivl.map_hi, Ivl.map_tensor]
      exact (t.hom.rel.has_image _).2
    carrier_mono hc l := ⟨hc.has, fun dne d e f =>
      (Cut.image_mono_right (Ivl.ampSub_mono _ _ (l _ e))).trans (hc.carried dne d e f)⟩
    sample_trace hw f _ hp := h.sample_trace hw f hp
    corner_trace hw _ _ hk f _ hp := h.corner_trace hw hk f hp
    micro := h.micro
    shrink hv hw hh _ hq he _ hk hc _ hl := h.shrink hv hw hh hq he hk hc hl
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
