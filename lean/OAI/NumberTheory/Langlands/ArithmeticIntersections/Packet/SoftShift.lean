module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.PP.CutsBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRekey
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutGraph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Soft on axis shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut

theorem Cut.tensor_axis_singleton {S : PP Mat} (X : Cut S) (k : Key) :
    X ⊗ᵤ axis {k} = X.rekey ⟨fun l => l + k, fun _ _ e => add_right_cancel e⟩ := by
  let p : Key ↪ Key := ⟨fun l => l + k, fun _ _ e => add_right_cancel e⟩
  have e := rekey_tensor_of (Function.Embedding.refl Key) p p X.in_keys
    (in_unit (S := S)) fun _ _ _ _ => add_assoc ..
  have r : rekey (Function.Embedding.refl Key) X = X := by
    obtain ⟨_, _, _, rfl⟩ := X.exists_place; rw [rekey_place]; rfl
  rw [tensor_unit, r, ← axis_singleton_zero, rekey_axis] at e
  have e' : p 0 = k := zero_add k
  simpa only [Finset.map_singleton, e'] using e.symm

namespace Space.Gauge

variable {S : Space} (h : S.Gauge) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem soft_place {m : Mat} (e f : Frame m) (p : S.pred m) :
    h.soft a b (place e p) = h.soft a b (place f p) := by
  have k (e f : Frame m) : h.soft a b (place e p) ≤ h.soft a b (place f p) := by
    simpa [image_graph] using
      h.soft_image_le ha hb (h.flat_graph f e (aid _)) (place f p)
  exact le_antisymm (k e f) (k f e)

theorem soft_rekey (f : Key ↪ Key) (X : Cut S) :
    h.soft a b (X.rekey f) = h.soft a b X := by
  obtain ⟨_, _, _, rfl⟩ := X.exists_place
  rw [rekey_place]
  exact h.soft_place ha hb ..

theorem soft_tensor_axis_singleton (X : Cut S) (k : Key) :
    h.soft a b (X ⊗ᵤ axis {k}) = h.soft a b X := by
  rw [tensor_axis_singleton, h.soft_rekey ha hb]

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
