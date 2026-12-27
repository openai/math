module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Nontrivial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Choice.GaugeChoice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ForestValid

/-!
# Ribbons as Wide systems

Wide system of the ribbon wire. In particular
* bands and high sections are dressed slot cells, with validity for valid ribbons;
* thresholds are exactly the ribbon's `ceil` and `floor`.

Here the gauge choices (made for strict estimates) are implementation details.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2 SharedCat Log

variable (r : Ribbon) (C : Context)

/-- Band gauges (using a critical adjustment away from the band). -/
noncomputable def basisB (v k l) :
    Gauge (((r.wireData C).cellB v k l).raw C (r.axes C)) := by
  exact Choice.band r C v k l

/-- Section gauges (by detection). Relevant in high degree. -/
noncomputable def basisE (a) :
    Gauge (((r.wireData C).cellE a).raw C (r.axes C)) := by
  exact Choice.sectionGauge r C a

/-- Ribbon wire. -/
@[expose, instance_reducible]
noncomputable def wire : TreeWire C :=
  ⟨r.wireData C, r.basisE C, r.basisB C⟩

/-- Ribbon Wide system. -/
@[expose, instance_reducible]
noncomputable def wide : Wide (Place ℚ) (Raw C.R.A) :=
  (r.wire C).wide

theorem Valid.wire {r : Ribbon} {C : Context} (hr : r.Valid C) : (r.wire C).Valid := by
  exact Choice.valid _ _ hr hr.wireData

theorem isSplit : (r.wide C).IsSplit :=
  (r.wire C).isSplit

@[simp] lemma wire_data : (r.wire C).toTreeWireData = r.wireData C := rfl

@[simp] lemma wide_ceil : (r.wide C).ceil = r.ceil C := rfl
@[simp] lemma wide_floor : (r.wide C).floor = r.floor C := rfl

lemma wide_high (a) : (r.wide C).High a ↔ r.ceil C ≤ Wide.deg a := Iff.rfl
lemma wide_low (a) : (r.wide C).Low a ↔ Wide.deg a ≤ r.floor C := Iff.rfl

lemma wide_E (a) : (r.wide C).E a = ((r.wire C).dressE a).raw := rfl
lemma wide_B (v k l) : ((r.wide C).band v).B k l = ((r.wire C).dressB v k l).raw := rfl

variable {r C}

lemma Valid.dressE (hr : r.Valid C) {a} (ha : (r.wide C).High a) :
    ((r.wire C).dressE a).Valid :=
  hr.wire.validE ha

lemma Valid.dressB (hr : r.Valid C) (v k l) :
    ((r.wire C).dressB v k l).Valid :=
  hr.wire.validB v k l

lemma Valid.over_E (hr : r.Valid C) {a} (ha : (r.wide C).High a) :
    ((r.wide C).E a).over (C.inBlock (r.axes C)) :=
  (hr.dressE ha).over

lemma Valid.over_B (hr : r.Valid C) (v k l) :
    (((r.wide C).band v).B k l).over (C.inBlock (r.axes C)) :=
  (hr.dressB v k l).over

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
