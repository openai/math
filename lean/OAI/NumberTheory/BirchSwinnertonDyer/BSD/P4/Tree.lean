module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TreeWireFill


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log

namespace TreeWireData

/-- Valid geometry. Test in singleton windows. -/
structure Valid (X : TreeWireData) (C : Context) : Prop where
  block : C.Block X.support
  fits : X.cell.Fits C.R.ref X.support
  root : X.root ∈ X.support
  high : ∀ a, X.High a → (X.cellE a).Good C X.support
  low : ∀ a, X.Low a → (X.cellE a).Dark C X.support
  band : ∀ v k l, (X.cellB v k l).Good C X.support

end TreeWireData

/-- Tree-wire data in context with chosen gauges. -/
@[ext] structure TreeWire (C : Context) extends TreeWireData where
  basisE : ∀ a, Gauge ((toTreeWireData.cellE a).raw C support)
  basisB : ∀ v k l, Gauge ((toTreeWireData.cellB v k l).raw C support)

namespace TreeWire

variable {C : Context} (X : TreeWire C)

/-- Validity of geometry and gauges. -/
structure Valid : Prop where
  data : X.toTreeWireData.Valid C
  basisE : ∀ a, X.High a → (X.basisE a).Over (C.inBlock X.support)
  basisB : ∀ v k l, (X.basisB v k l).Over (C.inBlock X.support)


/-! For totality we mask out the gauges (replace by zero) in junk cases.
This way the actual projectives of the Wide system are definitionally equal
to the dressed cells' raw projectives. -/

/-- Section cell for the Wide system. -/
@[instance_reducible] def dressE (a : Wide.Pole (Place ℚ)) : Dress C :=
  ⟨_, _, (X.basisE a).mask X.Valid⟩

/-- Band cell for the Wide system. -/
@[instance_reducible] def dressB (v : Place ℚ) (k l : ℝ) : Dress C :=
  ⟨_, _, (X.basisB v k l).mask X.Valid⟩

@[instance_reducible] def shape : Wide.Shape (Place ℚ) (Raw C.R.A) where
  ceil := X.ceil
  floor := X.floor
  E a := (X.dressE a).raw
  B v k l := (X.dressB v k l).raw

@[simp] lemma dressE_cell (a) : (X.dressE a).cell = X.cellE a := rfl
@[simp] lemma dressE_support (a) : (X.dressE a).support = X.support := rfl
@[simp] lemma dressB_cell (v k l) : (X.dressB v k l).cell = X.cellB v k l := rfl
@[simp] lemma dressB_support (v k l) : (X.dressB v k l).support = X.support := rfl

namespace Valid

variable {X}

lemma block (h : X.Valid) : C.Block X.support := h.data.block

lemma basis_E (h : X.Valid) (a) : (X.dressE a).basis = X.basisE a := Gauge.mask_eq _ h

lemma basis_B (h : X.Valid) (v k l) : (X.dressB v k l).basis = X.basisB v k l :=
  Gauge.mask_eq _ h


lemma validE (h : X.Valid) {a} (ha : X.High a) : (X.dressE a).Valid := by
  refine ⟨h.data.high a ha, ?_⟩
  rw [h.basis_E]
  exact h.basisE a ha

lemma validB (h : X.Valid) (v k l) : (X.dressB v k l).Valid := by
  refine ⟨h.data.band v k l, ?_⟩
  rw [h.basis_B]
  exact h.basisB v k l

end Valid

lemma laws_of_not_valid (h : ¬X.Valid) (x : X.shape.Ops) : Wide.Shape.Laws x :=
  Wide.Shape.laws_zero x (fun a => (X.basisE a).mask_isZero h)
    (fun v k l => (X.basisB v k l).mask_isZero h)

end TreeWire

namespace TreeWireData

variable (X : TreeWireData)

/-- Default gauges. -/
@[instance_reducible] def wire (C : Context) : TreeWire C :=
  ⟨X, fun _ => Gauge.id _, fun _ _ _ => Gauge.id _⟩

@[simp] lemma wire_data (C) : (X.wire C).toTreeWireData = X := rfl

lemma Valid.valid {X : TreeWireData} {C : Context} (h : X.Valid C) :
    (X.wire C).Valid :=
  ⟨h, fun a ha => Gauge.over_id (h.high a ha).over, fun v k l => Gauge.over_id (h.band v k l).over⟩

@[simp] lemma valid_wire_iff (C) : (X.wire C).Valid ↔ X.Valid C :=
  ⟨fun h => h.data, Valid.valid⟩

end TreeWireData
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
