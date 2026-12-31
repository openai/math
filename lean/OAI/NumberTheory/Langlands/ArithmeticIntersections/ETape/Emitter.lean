module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Slot scalar of emitter tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open GaloisReciprocity.Fwd
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
  {t : ETape P L} {u w : ℝ}

/-- Tape at one width, with generic evaluation ranges as slots. -/
@[instance_reducible]
def slotScalar (t : ETape P L) (w : ℝ) : SlotScalar R L where
  base := t.T w
  width := w
  mult := t.mult
  slot B := (t.evG B w).range

@[simp] lemma slotScalar_slot (t : ETape P L) (w : ℝ) (B) :
    (t.slotScalar w).slot B = (t.evG B w).range := rfl

@[simp] lemma slotScalar_width (t : ETape P L) (w : ℝ) : (t.slotScalar w).width = w := rfl
@[simp] lemma slotScalar_mult (t : ETape P L) (w : ℝ) : (t.slotScalar w).mult = t.mult := rfl

lemma Laws.slotScalar_mono (h : t.Laws) (hw : 0 ≤ w) :
    Monotone (t.slotScalar w).slot := by
  intro B C le
  simp only [slotScalar_slot, evG]
  rw [← h.res_ev le hw, Arith.Bundle.map_seq _ (t.S C w)]
  exact Mor.range_seq_le ..

lemma Laws.slotScalar_projects (h : t.Laws) (p : Nat.Primes) (hu : 0 ≤ u) (hw : u ≤ w) :
    (t.slotScalar w).Projects (t.slotScalar u) (t.radTG p u w) where
  width_le := hw
  mult_eq := rfl
  integral := ⟨_, rfl⟩
  push {B} _ := by
    have hi : (t.radSG p B u w).IsIso :=
      (t.S B w).iso.inv_isIso.seq ((h.sharp p B hw).generic.seq (t.S B u).iso.hom_isIso)
    change (t.radTG p u w).push (t.evG B w).range = (t.evG B u).range
    rw [← Mor.range_seq]
    unfold radTG evG
    rw [Arith.Bundle.map_seq_map, h.ev_radT p B hu hw, Arith.Bundle.map_seq _ (t.S B u)]
    exact hi.epic.range_seq _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
