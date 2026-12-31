module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Chart supports and mobile slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

namespace Chart

variable {α : Type*} [MulAction Sym α] {x : α}
variable {P Q : Chart G ι}

lemma supported (P : Chart G ι) : Supported P :=
  ⟨_, Local.singleton _, P.supports⟩

lemma apart_right : Apart x P ↔ Apart x P.wire :=
  ⟨fun h => h.map wire (fun _ => rfl), fun h =>
    (apart_singleton.mpr h).of_support (Local.singleton _) P.supports⟩

lemma apart_left : Apart P x ↔ Apart P.wire x := by rw [apart_comm, apart_right, apart_comm]

@[simp] lemma apart_iff : Apart P Q ↔ P.wire ≠ Q.wire := by
  rw [apart_right, apart_left, apart_wire_wire]

lemma cut_apart (f) : Apart (P.cut f) x ↔ Apart P x := by
  rw [apart_left, wire_cut, ← apart_left]

end Chart

lemma Local.exists_fresh_chart {s} (h : Local s) (P : Chart G ι) :
    ∃ g : Sym, (g • P).wire ∉ s := by
  obtain ⟨g,hg⟩ := (Local.singleton P.wire).relocate h
  exact ⟨g, Set.disjoint_left.mp hg (by simp)⟩

lemma Local.exists_width {s} (h : Local s) (G ι : Type)
    [TopologicalSpace G] [MeasurableSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [BorelSpace G] [Nonempty ι] (r : ℝ) :
    ∃ P : Chart G ι, P.width = r ∧ P.wire ∉ s := by
  obtain ⟨P,hP⟩ := Chart.exists_width G ι r
  obtain ⟨g,hg⟩ := h.exists_fresh_chart P
  exact ⟨g • P, hP, hg⟩

lemma Pack.rename_key (p : Pack) (g : Sym) (i) :
    Key.rename g (p.key i) = (g • p).key i := by
  classical
  refine Prod.ext (Finsupp.ext fun w => ?_) rfl
  simp [Finsupp.single_apply, ← smul_eq_iff_eq_inv_smul]

lemma Pack.rename_keys (p : Pack) (g : Sym) :
    p.keys.map (Key.rename g).toEquiv.toEmbedding = (g • p).keys := by
  ext k
  simp only [Finset.mem_map, mem_keys, smul_width]
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    exact ⟨i,h,(p.rename_key ..).symm⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,p.rename_key ..⟩

variable {R : Type} [CommRing R] [LinearOrder R] {S : MobilePP R}

namespace Cut

private def perm (g : Sym) : Cut S ≃o Cut S where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    refine fun {x y} => ⟨fun h => ?_, fun h => smul_mono g h⟩
    change g • x ≤ g • y at h
    simpa using smul_mono g⁻¹ h

lemma smul_copies (g : Sym) (K) (p : S.pred Mat.one) :
    g • copies K p = copies (K.map (Key.rename g).toEquiv.toEmbedding) (g • p) := by
  unfold copies
  rw [Finset.sup_map]
  refine (map_finset_sup (perm g) ..).trans (Finset.sup_congr rfl fun k _ => ?_)
  exact smul_place ..

private lemma axis_eq (K) : (axis K : Cut S) = copies K ⊤ := by
  classical
  rw [← sup_axis_singleton]
  simp only [copies, axis_singleton]

lemma smul_axis_pack (p : Pack) (g : Sym) :
    g • (axis p.keys : Cut S) = axis (g • p).keys := by
  have : g • (⊤ : S.pred Mat.one) = ⊤ := (S.rename g).app_top
  rw [axis_eq, smul_copies, this, Pack.rename_keys, ← axis_eq]

end Cut


namespace Slots.Mobile

variable {A : Slots G ι S} (h : A.Mobile) (g : Sym) (P : Chart G ι)
include h

lemma smul_atPack (p : Pack) (f) : g • A.atPack p f = A.atPack (g • p) f := by
  rw [atPack, Cut.smul_copies, h, Pack.rename_keys]; rfl

lemma smul_obj : g • A.obj P = A.obj (g • P) :=
  Ivl.ext (h.smul_atPack ..) (Cut.smul_axis_pack ..)

lemma smul_slot (f) : g • A.slot P f = A.slot (g • P) f :=
  h.smul_atPack ..

lemma smul_unitObj : g • A.unitObj P = A.unitObj (g • P) := by
  have e : g • Frame.single 0 = Frame.single 0 := by ext <;> simp
  apply Ivl.ext
  · change g • Cut.place _ _ = _
    rw [Cut.smul_place, e, h]; rfl
  · change g • Cut.place _ (⊤ : S.pred Mat.one) = _
    have : g • (⊤ : S.pred Mat.one) = ⊤ := (S.rename g).app_top
    rw [Cut.smul_place, e, this]; rfl

lemma smul_unitSlot (f) : g • A.unitSlot P f = A.unitSlot (g • P) f :=
  congrArg Ivl.lo (h.smul_unitObj ..)

lemma supports_obj : Supports {P.wire} (A.obj P) := by
  intro g hg
  rw [h.smul_obj,P.supports g hg]

lemma supports_slot (f) : Supports {P.wire} (A.slot P f) := by
  intro g hg
  rw [h.smul_slot,P.supports g hg]

variable {P}
variable {α : Type*} [MulAction Sym α] {x : α}

lemma apart_obj (hx : Apart x P) : Apart x (A.obj P) :=
  hx.map A.obj fun _ => (h.smul_obj ..).symm

lemma apart_slot (hx : Apart x P) (f) : Apart x (A.slot P f) :=
  hx.map (fun p => A.slot p f) fun _ => (h.smul_slot ..).symm

end Slots.Mobile

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
