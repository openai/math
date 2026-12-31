module

public import OAI.NumberTheory.Langlands.PacketSplit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.CutGauge

/-!
# Choosing complementary pieces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut

variable {Z : Type*} [MulAction Sym Z] {z : Z}

theorem Apart.axis_keys {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A} {X : Cut S}
    (a : Apart z X) : Apart z (axis X.keys : Cut S) :=
  a.map (fun X => axis X.keys) fun g => by simp [Cut.keys_smul, Cut.smul_axis]

namespace Space.Gauge

variable {S : Space} (h : S.Gauge) {I : Ivl S} {X : Cut S}

theorem smul_split (x : h.Split X) (g : Sym) : h.Split (g • X) := by
  obtain ⟨K, Y, y, e, d⟩ := x.compl
  refine ⟨(h.flat_smul g X).mpr x.flat, _, g • Y, (h.flat_smul g Y).mpr y,
    by rw [← Cut.smul_sup, e, Cut.smul_axis], ?_⟩
  rw [disjoint_iff, ← Cut.smul_inf, d.eq_bot, Cut.smul_bot]

theorem smul_splitI (i : h.SplitI I) (g : Sym) : h.SplitI (g • I) :=
  ⟨h.smul_split i.1 g, h.smul_split i.2 g⟩

theorem exists_compl_apart (i : h.SplitI I) (a : Apart z I) :
    ∃ Y, h.Split Y ∧ I.lo ⊔ Y = I.hi ∧ Disjoint I.lo Y ∧ Apart z Y := by
  obtain ⟨Y, y, e, d⟩ := i.exists_compl
  obtain ⟨g, b, eq⟩ := Y.supported.relocate_fix a
  refine ⟨g • Y, h.smul_split y g, ?_, ?_, b.symm⟩
  · rw [← eq]; simp only [Ivl.smul_lo, Ivl.smul_hi, ← Cut.smul_sup, e]
  · rw [← eq, Ivl.smul_lo, disjoint_iff, ← Cut.smul_inf, d.eq_bot, Cut.smul_bot]

theorem exists_axis_compl_apart (x : h.Split X) (a : Apart z X) :
    ∃ Y, h.Split Y ∧ X ⊔ Y = axis X.keys ∧ Disjoint X Y ∧ Apart z Y := by
  let I : Ivl S := ⟨X, axis X.keys, Cut.le_axis.mpr X.in_keys⟩
  exact h.exists_compl_apart (I := I) ⟨x, h.split_axis _⟩ (Ivl.apart_iff.mpr ⟨a, a.axis_keys⟩)

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
