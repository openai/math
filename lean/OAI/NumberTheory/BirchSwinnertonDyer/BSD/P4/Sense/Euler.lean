module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.QuoteCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Entropy Euler formula on a sensor

* `eyeStats x` abbreviates the `SlotStat` (with normalized length).
* `eye_quoted hn x`: for `hn : S.n ≠ 0`. RR Euler length formula
  after pin and leg cuts, also attaching edges. For induced graph
  acyclic. In particular for the empty list on acyclic twists.
* `Pruning ps s c`: mask of cuts, remaining axes s, normalization
  factor c (product of pin and seam masses and leg charges).
* `len_sections_of_concentrated`, `len_slot_of_concentrated`:
  length agrees with Euler length.
* With no remaining axes, concentration automatic.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Fintype I] [LinearOrder I] (S : Sense R p I)

open scoped ENNReal

variable (x : Wrd I)

abbrev eyeStats := S.stats S.eye x

theorem eye_quoted_ite : S.Quoted S.eye (if S.n = 0 then 0 else 1) x := by
  have : S.eye.ok.IsClosedUnderExtensions :=
    inferInstanceAs S.len.finite.IsClosedUnderExtensions
  refine S.quoted S.eye ?_ ?_ x
  · rw [eye_ok, len_unit]; split <;> simp
  · rw [eye_len, len_unit]; split <;> simp



theorem eye_quoted (hn : S.n ≠ 0) (x : Wrd I) : S.Quoted S.eye 1 x := by
  simpa only [ite_eq_right hn] using S.eye_quoted_ite x

theorem len_sections_finite (D) : S.len ((Γ (S.X x)).obj D) ≠ ∞ :=
  (S.eye_quoted_ite x).works.ok D

theorem len_sections_of_concentrated {D} (h : Concentrated (S.X x) D) :
    (S.len ((Γ (S.X x)).obj D)).toReal = (S.eyeStats x).euler [] D :=
  S.eye.len_of_concentrated h

theorem len_sections_rr (hn : S.n ≠ 0) {D : STw p I} (h : Concentrated (S.X x) D)
    (hd : D.twist.graph.IsAcyclic) :
    (S.len ((Γ (S.X x)).obj D)).toReal =
      Fintype.card x.ι * (meanMatrix x D).det / R.b ^ Fintype.card I := by
  rw [S.len_sections_of_concentrated x h]
  refine ((S.eye_quoted hn x).rr_nil hd).trans ?_
  ring

variable {ps : List (Cut (STw p I))} {s : Finset I} {c : ℝ}

theorem Pruning.regular (h : Pruning ps s c) : QSlot.Regular (S.X x) ps :=
  (S.isPMat x).toIsSheaf.regular ((S.flex x).clean h.forest)


theorem Pruning.concentrated (h : Pruning ps ∅ c) (D) :
    Concentrated (QSlot (S.X x) ps) D := by
  rw [concentrated_iff, ← ((h.regular S x).slot_rel.app D).isLE]
  simpa only [Nat.card_eq_fintype_card, ← h.length, Finset.card_empty, add_zero, sub_self]
    using (S.flex x).forest_le h.forest D

theorem len_slot_finite (hr : QSlot.Regular (S.X x) ps) (D) :
    S.len ((Γ (QSlot (S.X x) ps)).obj D) ≠ ∞ :=
  (S.eye_quoted_ite x).works.ok_slot hr D

theorem len_slot_of_concentrated (hr : QSlot.Regular (S.X x) ps)
    {D} (h : Concentrated (QSlot (S.X x) ps) D) :
    (S.len ((Γ (QSlot (S.X x) ps)).obj D)).toReal = (S.eyeStats x).euler ps D :=
  S.eye.len_slot_of_concentrated hr h

theorem len_slot_full (hn : S.n ≠ 0) (h : Pruning ps ∅ c) (D) :
    (S.len ((Γ (QSlot (S.X x) ps)).obj D)).toReal =
      Fintype.card x.ι * c / R.b ^ Fintype.card I := by
  rw [S.len_slot_of_concentrated x (h.regular S x) (h.concentrated S x D)]
  refine ((S.eye_quoted hn x).rr_empty h D).trans ?_
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
