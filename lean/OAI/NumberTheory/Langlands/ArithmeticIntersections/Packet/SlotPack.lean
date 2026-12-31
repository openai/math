module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Whole-packet slots

Joins and complements; supports for pack and normalized slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ : Type}

/-! ## Generic interpolation with bottom -/

namespace Interpolates

variable {S : RankPP Mat} {x : MP G ι → Cut S} {w c : ℝ}
    (h : Interpolates x w c) (b : x 0 = ⊥)
include h b

theorem finset_sup (s : Finset κ) (f : κ → MP G ι) :
    x (s.sup f) = s.sup (fun i => x (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact b
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, h.sup, ih]

/-- Pairwise slot disjointness below saturation. -/
theorem disjoint {f g : MP G ι} (m : f.mass + g.mass ≤ w)
    (d : (f ⊔ g).mass = f.mass + g.mass) :
    Disjoint (x f) (x g) := by
  have z : (f ⊓ g).mass = 0 := by linarith [MP.mass_sup_add_mass_inf f g]
  rw [disjoint_iff, ← h.inf (d.le.trans m), h.zero z, b]

theorem compl {U : Cut S} (full : ∀ f, w ≤ f.mass → x f = U)
    {f g} (m : g.mass = max (w - f.mass) 0)
    (d : (f ⊔ g).mass = f.mass + g.mass) :
    Disjoint (x f) (x g) ∧ x f ⊔ x g = U := by
  refine ⟨?_, (h.sup ..).symm.trans (full _ ?_)⟩
  · rcases max_choice (w - f.mass) 0 with p|p
    · exact h.disjoint b (by linarith) d
    · rw [h.zero (m.trans p), b]
      exact disjoint_bot_right
  · linarith [le_max_left (w - f.mass) 0]

end Interpolates

namespace Slots

namespace MDS

section
variable {S : RankPP Mat} {A : Slots G ι S} (h : A.MDS) (p : Pack)
include h

theorem atPack_zero : A.atPack p 0 = ⊥ := by
  rw [atPack, UnitMDS.zero h, Cut.copies_bot]

theorem atPack_sup (f g) :
    A.atPack p (f ⊔ g) = A.atPack p f ⊔ A.atPack p g :=
  (h.atPack_interp p).sup ..

theorem atPack_finset_sup (s : Finset κ) (f) :
    A.atPack p (s.sup f) = s.sup (fun i => A.atPack p (f i)) :=
  (h.atPack_interp p).finset_sup (h.atPack_zero p) ..

theorem obj_chart :
    A.obj p.chart = (Cut.axis p.keys).ivl :=
  Ivl.ext (h.atPack_zero p) rfl

theorem unitObj_chart : A.unitObj p.chart = Ivl.unit := by
  refine Ivl.ext ?_ rfl
  change Cut.place _ (A.core p 0) = ⊥
  rw [UnitMDS.zero h, Cut.place_bot]

theorem unitSlot_chart_zero : A.unitSlot p.chart 0 = ⊥ := by
  rw [A.unitSlot_zero, h.unitObj_chart]; rfl

theorem unitSlot_chart_interp :
    Interpolates (A.unitSlot p.chart) p.size p.size := by
  simpa using h.unitSlot_interp p.chart

end

variable {S : UnitPP ℝ} {A : Slots G ι S} (h : A.MDS) (p : Pack)
include h

theorem atPack_full {f} :
    A.atPack p f = Cut.axis p.keys ↔ p.size ≤ f.mass := by
  rw [← A.slot_chart, ← Chart.width_chart (G:=G) (ι:=ι)]
  exact h.slot_full _

theorem unitSlot_chart_full {f} :
    A.unitSlot p.chart f = Cut.unit ↔ p.size ≤ f.mass := by
  rw [← Chart.width_chart (G:=G) (ι:=ι)]
  exact h.unitSlot_full _

theorem atPack_compl {f g}
    (m : g.mass = max (p.size - f.mass) 0) (d : (f ⊔ g).mass = f.mass + g.mass) :
    Disjoint (A.atPack p f) (A.atPack p g) ∧ A.atPack p f ⊔ A.atPack p g = Cut.axis p.keys :=
  (h.atPack_interp p).compl (h.atPack_zero p) (fun _ => (h.atPack_full p).mpr) m d

theorem unitSlot_compl (P : Chart G ι) {g}
    (m : g.mass = max P.width 0) (d : (P.base ⊔ g).mass = P.base.mass + g.mass) :
    Disjoint (A.unitObj P).lo (A.unitSlot P.pack.chart g) ∧
      (A.unitObj P).lo ⊔ A.unitSlot P.pack.chart g = Cut.unit := by
  have e : A.unitSlot P.pack.chart P.base = (A.unitObj P).lo := by
    change Cut.place _ (A.core P.pack (0 + P.base)) = _
    rw [zero_add]; rfl
  rw [← e]
  exact (h.unitSlot_chart_interp _).compl (h.unitSlot_chart_zero _)
    (fun _ => (h.unitSlot_chart_full _).mpr) m d

end MDS

end Slots

section

variable {R : Type} [CommRing R] [LinearOrder R] {S : MobilePP R}
    {α : Type*} [MulAction Sym α] {x : α}

namespace Pack
variable (p : Pack)

theorem key_zone (i) : p.key i ∈ Key.zone {p.wire} := by
  intro w hw
  change w ∈ (p.key i).1.support at hw
  rw [p.fst_key] at hw
  simpa using Finsupp.support_single_subset hw

theorem keys_zone : ↑p.keys ⊆ Key.zone {p.wire} := by
  intro k hk
  obtain ⟨i, -, rfl⟩ := p.mem_keys.mp hk
  exact p.key_zone _

theorem supports_axis :
    Supports {p.wire} (Cut.axis p.keys : Cut S) := by
  intro g hg
  rw [Cut.smul_axis_pack, p.supports g hg]

theorem apart_axis (e : Apart x p.wire) :
    Apart x (Cut.axis p.keys : Cut S) :=
  (apart_singleton.mpr e).of_support (Local.singleton _) p.supports_axis

end Pack

namespace Slots.Mobile

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
variable {A : Slots G ι S} (h : A.Mobile) (p : Pack) (P : Chart G ι)
include h

theorem supports_atPack (f) : Supports {p.wire} (A.atPack p f) :=
  p.supports.map (fun p => A.atPack p f) fun _ => (h.smul_atPack ..).symm

theorem apart_atPack (e : Apart x p.wire) (f) : Apart x (A.atPack p f) :=
  (apart_singleton.mpr e).of_support (Local.singleton _) (h.supports_atPack p f)

theorem supports_unitObj : Supports {P.wire} (A.unitObj P) :=
  P.supports.map _ fun _ => (h.smul_unitObj ..).symm

theorem supports_unitSlot (f) : Supports {P.wire} (A.unitSlot P f) :=
  P.supports.map (fun P => A.unitSlot P f) fun _ => (h.smul_unitSlot ..).symm

end Slots.Mobile
end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
