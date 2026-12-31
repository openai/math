module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
## Elementary properties of invariant cut families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

namespace CutFam

variable {B C : Box L} {c d : t.CutFam B}

variable (ht : t.Laws)
include ht

lemma Invariant.pull (hc : c.Invariant) (p) {u w} (h : u ≤ w) :
    (t.radSG p B u w).pull (c u) = c w := by
  rw [← hc p h, (ht.radSG_iso p B h).monic.pull_push]

lemma Invariant.le (hc : c.Invariant) (hd : d.Invariant) {w} (h : c w ≤ d w) : c ≤ d := by
  intro u
  rcases le_total u w with k|k
  · rw [← hc default k, ← hd default k]
    exact Mor.push_mono _ h
  rw [← hc.pull ht default k, ← hd.pull ht default k]
  exact Mor.pull_mono _ h

lemma Invariant.eq (hc : c.Invariant) (hd : d.Invariant) {w} (h : c w = d w) : c = d :=
  le_antisymm (hc.le ht hd h.le) (hd.le ht hc h.ge)

lemma Invariant.rational (hc : c.Invariant) {w} (h : (t.S B w).Rational (c w)) :
    c.Rational := by
  intro u
  rcases le_total u w with k|k
  · rw [← hc default k]
    exact h.push _ _
  rw [← hc.pull ht default k]
  exact h.pull _ _

lemma Invariant.rank (hc : c.Invariant) (u w) :
    R.rank (c u).obj = R.rank (c w).obj := by
  wlog h : u ≤ w generalizing u w
  · exact (this _ _ (le_of_not_ge h)).symm
  rw [← hc default h]
  exact (len R.G).sb_push_monic (ht.radSG_iso _ _ h).monic _

lemma invariant_top : Invariant (⊤ : t.CutFam B) := by
  intro p u w h
  rw [Pi.top_apply, Mor.push_top, (ht.radSG_iso p B h).epic.range]
  rfl

lemma Invariant.inf (hc : c.Invariant) (hd : d.Invariant) : Invariant (c ⊓ d) := by
  intro p u w h
  rw [Pi.inf_apply, (ht.radSG_iso p B h).monic.push_inf, hc p h, hd p h]
  rfl

omit ht

lemma invariant_bot : Invariant (⊥ : t.CutFam B) :=
  fun _ _ _ _ => Mor.push_bot _

lemma Invariant.sup (hc : c.Invariant) (hd : d.Invariant) : Invariant (c ⊔ d) := by
  intro p u w h
  rw [Pi.sup_apply, Mor.push_sup, hc p h, hd p h]
  rfl

lemma rational_bot : Rational (⊥ : t.CutFam B) :=
  fun _ => Bundle.rational_bot _

lemma rational_top : Rational (⊤ : t.CutFam B) :=
  fun _ => Bundle.rational_top _

lemma Rational.inf (hc : c.Rational) (hd : d.Rational) : Rational (c ⊓ d) :=
  fun _ => (hc _).inf (hd _)

lemma Rational.sup (hc : c.Rational) (hd : d.Rational) : Rational (c ⊔ d) :=
  fun _ => (hc _).sup (hd _)

/-- View in a larger slot. -/
def extend (c : t.CutFam B) (C : Box L) : t.CutFam C :=
  fun w => (t.resG C B w).push (c w)

/-- Intersect with a smaller slot. -/
def restrict (c : t.CutFam B) (C : Box L) : t.CutFam C :=
  fun w => (t.resG B C w).pull (c w)

lemma Rational.extend (hc : c.Rational) (C : Box L) : (c.extend C).Rational :=
  fun _ => (hc _).push _ _

lemma Rational.restrict (hc : c.Rational) (C : Box L) : (c.restrict C).Rational :=
  fun _ => (hc _).pull _ _

include ht

lemma Invariant.extend (hc : c.Invariant) (h : B ≤ C) : (c.extend C).Invariant := by
  intro p u w huw
  rw [CutFam.extend, ← Mor.seq_push, ht.res_radSG p h huw, Mor.seq_push, hc p huw]
  rfl

lemma Invariant.restrict (hc : c.Invariant) (h : C ≤ B) : (c.restrict C).Invariant := by
  intro p u w huw
  unfold CutFam.restrict
  rw [← hc.pull ht p huw, ← Mor.seq_pull, ht.res_radSG p h huw, Mor.seq_pull,
    (ht.radSG_iso p C huw).epic.push_pull]

end CutFam
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
