module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack.PackKey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutIvl
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

/-!
# Chart objects and slots in untyped arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : PP Mat}

/-- Repeat a predicate in a finite set of coordinate axes. -/
def copies (K : Finset Key) (X : S.pred Mat.one) : Cut S :=
  K.sup fun k => place (.single k) X

theorem copies_le (K : Finset Key) (X : S.pred Mat.one) :
    copies K X ≤ axis K := by
  apply Finset.sup_le
  intro k hk
  exact le_axis.mpr ((place_in ..).mono (by simpa))

theorem copies_bot (K : Finset Key) : copies K ⊥ = (⊥ : Cut S) := by
  refine bot_unique (Finset.sup_le ?_)
  intro k _
  exact (place_bot _).le

theorem copies_sup (K : Finset Key) (X Y : S.pred Mat.one) :
    copies K (X ⊔ Y) = copies K X ⊔ copies K Y := by
  simp only [copies, place_sup]
  rw [← Finset.sup_sup]; rfl

end Cut

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

variable {S : PP Mat} (A : Slots G ι S) (P : Chart G ι) (p : Pack) (f : MP G ι)

/-- The slot in a parent packet. -/
def atPack : Cut S := Cut.copies p.keys (A.core p f)

theorem atPack_le : A.atPack p f ≤ Cut.axis p.keys := Cut.copies_le ..

/-- The chart object: parent packet modulo cut slot. -/
def obj : Ivl S := ⟨A.atPack P.pack P.base, Cut.axis P.pack.keys, A.atPack_le ..⟩

/-- The residual slot as subobject preimage. -/
def slot : Cut S := (A.obj (P.cut f)).lo

/-- Quotient map from a chart to its cut by a slot. -/
def proj : Cut S := (A.obj (P.cut f)).ident

theorem slot_le : A.slot P f ≤ (A.obj P).hi := A.atPack_le ..

theorem obj_lo : (A.obj P).lo = A.atPack P.pack P.base := rfl
theorem obj_hi : (A.obj P).hi = Cut.axis P.pack.keys := rfl
@[simp] theorem lo_cut : (A.obj (P.cut f)).lo = A.slot P f := rfl
@[simp] theorem hi_cut : (A.obj (P.cut f)).hi = (A.obj P).hi := rfl

theorem slot_eq : A.slot P f = A.atPack P.pack (P.base + f) := rfl
@[simp] theorem slot_zero : A.slot P 0 = (A.obj P).lo := by rw [slot, P.cut_zero]

theorem slot_cut (g : MP G ι) :
    A.slot (P.cut f) g = A.slot P (f + g) := by rw [slot, P.cut_cut]; rfl

theorem slot_chart : A.slot p.chart f = A.atPack p f := by
  simp only [slot_eq, Pack.pack_chart, Pack.base_chart, zero_add]

@[simp] theorem bare_obj : (A.obj P).Bare :=
  (Cut.le_axis.mp le_rfl).mono fun _ hk => P.pack.snd_of_mem_keys hk

@[simp] theorem bare_slot : (A.slot P f).Bare := Cut.In.of_le (A.bare_obj P) (A.slot_le ..)

/-- One coordinate's version of the chart object. -/
def unitObj : Ivl S :=
  ⟨Cut.place (.single 0) (A.core P.pack P.base), Cut.unit, Cut.place_le_place.mpr le_top⟩

/-- One coordinate's version of the slot. -/
def unitSlot : Cut S := (A.unitObj (P.cut f)).lo

end Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

/-- Covariance of slot data under wire permutations. -/
def Slots.Mobile {R : Type} [CommRing R] [LinearOrder R] {S : MobilePP R} (A : Slots G ι S) :
    Prop :=
  ∀ (g : Sym) (p : Pack) (f : MP G ι), g • A.core p f = A.core (g • p) f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
