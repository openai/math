module

public import OAI.NumberTheory.Langlands.PMeter.PartialBasic
public import OAI.NumberTheory.Langlands.Meter.Basic

/-!
# Partial meters with full carrier
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

def _root_.OAI.NumberTheory.Langlands.Meter.toPMeter (m : Meter α S) : PMeter α S := { m with }

def full (m : PMeter α S) (h : m.carrier = ⊤) : Meter α S := { m with cell_univ := h }

@[simp] theorem toPMeter_full (m : PMeter α S) (h : m.carrier = ⊤) :
    (m.full h).toPMeter = m := rfl

@[simp] theorem cell_full (m : PMeter α S) (h : m.carrier = ⊤) :
    (m.full h).cell = m.cell := rfl

@[simp] theorem measure_full (m : PMeter α S) (h : m.carrier = ⊤) :
    (m.full h).measure = m.measure := rfl

@[simp] theorem law_full (m : PMeter α S) (h : m.carrier = ⊤) :
    (m.full h).law = m.law := rfl

@[simp] theorem splits_full (m : PMeter α S) (h : m.carrier = ⊤) (x : α) :
    (m.full h).Splits x ↔ m.Splits x := Iff.rfl

end OAI.NumberTheory.Langlands.PMeter

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable (m : Meter α S) (n : Meter α T)

@[simp] theorem cell_toPMeter : m.toPMeter.cell = m.cell := rfl

@[simp] theorem carrier_toPMeter : m.toPMeter.carrier = ⊤ := m.cell_univ

@[simp] theorem measure_toPMeter : m.toPMeter.measure = m.measure := rfl

@[simp] theorem law_toPMeter : m.toPMeter.law = m.law := rfl

@[simp] theorem splits_toPMeter (x : α) : m.toPMeter.Splits x ↔ m.Splits x := Iff.rfl

@[simp] theorem commute_toPMeter : m.toPMeter.Commute n.toPMeter ↔ m.Commute n := by
  simp [PMeter.Commute, Commute]

theorem toPMeter_injective : Function.Injective (toPMeter (α := α) (S := S)) := by
  intro a b h
  exact ext fun s _ => congrFun (congrArg PMeter.cell h) s

theorem toPMeter_map (f : S → T) (hf : Measurable f) :
    (m.map f hf).toPMeter = m.toPMeter.map f hf := rfl

@[simp] theorem joint_toPMeter : m.toPMeter.Joint n.toPMeter ↔ m.Joint n := by
  constructor
  · rintro ⟨p, hp, hq⟩
    have hc : p.carrier = ⊤ := by rw [← PMeter.carrier_fst, hp, carrier_toPMeter]
    exact ⟨p.full hc, toPMeter_injective hp, toPMeter_injective hq⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨p.toPMeter, rfl, rfl⟩

end OAI.NumberTheory.Langlands.Meter
