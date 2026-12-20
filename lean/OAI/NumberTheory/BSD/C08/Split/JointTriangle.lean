module
public import OAI.NumberTheory.BSD.C06.Split.Edges
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Slot.Pair

public section

namespace OAI.NumberTheory.BSD.Label
open ShaFiniteness Stage

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]
variable {K : Type*} [Group K] [MeasurableSpace K]
variable [MeasurableMul₂ K] [StandardBorelSpace K]
variable {X Y Z A : C.Obj}

theorem Triangle.in_slot
    {u : Label (X ⊗ₒ Y).Cut K} {v : Label (Y ⊗ₒ Z).Cut K} {w : Label (X ⊗ₒ Z).Cut K}
    (h : Triangle u v w) (p : Slot ((X ⊗ₒ Y) ⊗ₒ Z) A) :
    MulRel ((p.comp (Slot.edge12 ..)).label u)
      ((p.comp (Slot.edge23 ..)).label v)
      ((p.comp (Slot.edge13 ..)).label w) := by
  rw [p.comp_label, p.comp_label, p.comp_label,
    Slot.edge12_label, Slot.edge23_label, Slot.edge13_label]
  exact h.mulRel.slot p

theorem IsCocycle.joint {z : Label (X ⊗ₒ X).Cut K}
    (h : z.IsCocycle) {ι : Type*} (s : ι → Slot X A) (hs : Slot.Joint s)
    (i j k) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    MulRel ((hs.pair i j hij).label z) ((hs.pair j k hjk).label z)
      ((hs.pair i k hik).label z) := by
  have a := hs (hs.supported_pair i j hij) (Slot.supported_singleton s k) (by simp [hik.symm,hjk.symm])
  let p := (hs.pair i j hij).pair (s k) a
  have h₁ : p.comp (Slot.edge12 ..) = hs.pair i j hij := Slot.pair_comp_left ..
  have h₂ : p.comp (Slot.edge23 ..) = hs.pair j k hjk := by
    apply Slot.ext_lr <;> simp [p]
  have h₃ : p.comp (Slot.edge13 ..) = hs.pair i k hik := by
    apply Slot.ext_lr <;> simp [p]
  simpa only [h₁,h₂,h₃] using h.triangle.in_slot p

end OAI.NumberTheory.BSD.Label
