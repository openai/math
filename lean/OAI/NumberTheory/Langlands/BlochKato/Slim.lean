module

public import OAI.NumberTheory.Langlands.BlochKato.AtomLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CopiesRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS

/-!
# Compressed evaluation on a parent packet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open Square
variable {S U : Space} {J : Type} [LinearOrder J]
  (e : S.NomEmb U) (i : Bool) (T : Stage G J U) (k : J) (p : Pack)

/-- Compressed predicate of one stitch. -/
def Stitch.slim (l : Stitch G (S.pred Mat.one)ᵒᵈ) : U.pred Mat.one :=
  ⨆ j, T.slot p (.single k (turn i (l.f j)).toProfile) ⊓ e (OrderDual.ofDual (l.frame.other j))

/-- Compressed predicate (parent packet). -/
def Stitches.slim (l : Stitches G (S.pred Mat.one)ᵒᵈ) : U.pred Mat.one :=
  ⨆ j, (l.pin j).slim e i T k p

private lemma sup_copies {I : Type} [Fintype I] (f : I → U.pred Mat.one) :
    Finset.univ.sup (fun j => Cut.copies p.keys (f j)) = Cut.copies p.keys (⨆ j, f j) := by
  rw [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset I) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cut.copies_bot]
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, ih, Cut.copies_sup]


lemma Stitch.slot_slim (l : Stitch G (S.pred Mat.one)ᵒᵈ) :
    (l.lane (atomUp e) i).eval ⊥ (fun f => T.slots.slot p.chart (.single k f.toProfile)) =
      Cut.copies p.keys (l.slim e i T k p) := by
  simp only [Motif.Lane.eval, lane, Slots.slot_chart, Slots.atPack,T.core_slots,atomUp,
    bot_sup_eq,Cut.copies_tensor_place_zero]
  exact sup_copies ..

lemma Stitches.slot_slim (l : Stitches G (S.pred Mat.one)ᵒᵈ) :
    (l.motif (atomUp e) i).slot T.slots k p.chart =
      Cut.copies p.keys (l.slim e i T k p) := by
  have h : (T.slots.obj p.chart).lo = ⊥ := by
    simp [Slots.obj_lo, Slots.atPack,T.core_slots,T.mds.zero,Cut.copies_bot]
  rw [Motif.slot,h,Motif.eval,bot_sup_eq]
  simp only [motif,Stitch.slot_slim]
  exact sup_copies ..

end OAI.NumberTheory.Langlands.BlochKato
