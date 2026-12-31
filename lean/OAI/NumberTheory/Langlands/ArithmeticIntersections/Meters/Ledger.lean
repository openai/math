module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Panel.FloorPacking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slots
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Numbering repetitions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Selection Filter Drawer

namespace Ledger

variable (I : Type) [Finite I]

/-- Number repetitions consecutively by slot (copies component), then a
common inner ordering of bits and remaining coordinates. -/
def number (t : PosReal) (n : ℕ) :
    Slot t n × I ≃ Fin (Slot.copies t n * Nat.card (Slot.Bits n × I)) :=
  (Equiv.prodAssoc ..).trans <|
    ((Equiv.refl _).prodCongr (Finite.equivFin _)).trans finProdFinEquiv

variable {n : ℕ} (d : Slice)

private lemma value (t : PosReal) (x : Slot t n) (i : I) :
    (number I t n (x,i)).val =
    (Finite.equivFin _ (x.2,i)).val + Nat.card (Slot.Bits n × I) * x.1.val := rfl

lemma left (ok : d.OK n) (x) (i) :
    (number I _ n (Slot.concat d ok (.inl x), i)).val =
      (number I d.lhs n (x,i)).val := by
  obtain ⟨⟨k,h⟩,j⟩ := x
  have e : (Slot.concat d ok (.inl (⟨k,h⟩,j))).2 = j := rfl
  have v : (Slot.concat d ok (.inl (⟨k,h⟩,j))).1.val = k := rfl
  rw [value,value,e,v]

lemma right (ok : d.OK n) (x) (i) :
    (number I _ n (Slot.concat d ok (.inr x), i)).val =
      Slot.copies d.lhs n * Nat.card (Slot.Bits n × I) + (number I d.rhs n (x,i)).val := by
  obtain ⟨⟨k,h⟩,j⟩ := x
  have e : (Slot.concat d ok (.inr (⟨k,h⟩,j))).2 = j := rfl
  have v : (Slot.concat d ok (.inr (⟨k,h⟩,j))).1.val = Slot.copies d.lhs n + k := rfl
  rw [value,value,e,v,mul_add,add_left_comm,mul_comm _ (Slot.copies _ _)]

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

def Fits (C : Spool) (w : PosReal) : Prop :=
  ∀ᶠ s in haze.f, Nat.card (C.index s) = repetitions w s

lemma fits_coil (h : CoherentCounts repetitions)
    (u : ℝ) (hu : 0 ≤ u) (w : PosReal)
    (hw : ((spool u).prod I).rate = w.val) :
    Fits ((spool u).prod I) w := by
  change (spool u).rate * Nat.card I = _ at hw
  rw [spool_rate hu,mul_comm] at hw
  have hp := hw.symm ▸ w.2
  have count := h u (pos_of_mul_pos_right hp (by positivity)) (Nat.card I)
    (by exact_mod_cast pos_of_mul_pos_left hp hu)
  rw [hw] at count
  refine count.mono fun s hs => ?_
  change Nat.card ((spool u).index s × I) = _
  rw [Nat.card_prod,Nat.card_congr (spoolIndex hu s),Nat.card_fin,hs,mul_comm]

def log (C : Spool) (w : PosReal) (fit : Fits C w)
    (t : PosReal) (A : ℕ → Type) [∀ s, Finite (A s)]
    (e : ∀ s, C.index s ≃ Slot t n × A s) :
    Recut C.index (spool w).index :=
  ⟨_, fit, fun s hs =>
    ((e s).trans (number _ _ _)).trans <|
      (finCongr (by
        rw [Nat.card_congr ((e s).trans (number _ _ _)), Nat.card_fin] at hs
        exact hs)).trans (spoolIndex w.2.le s).symm⟩

def blank (I : Type) [Finite I] :
    Recut (Spool.empty.prod I).index Spool.empty.index :=
  ⟨fun _ => True, Eventually.of_forall fun _ => trivial, fun _ _ =>
    (Equiv.equivOfIsEmpty (Empty × I) Empty)⟩

end Ledger
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
