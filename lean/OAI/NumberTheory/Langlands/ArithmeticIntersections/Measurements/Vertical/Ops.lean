module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Abode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Permit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed

/-!
# Residence operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

variable [Finite L] [∀ n, Finite (Ls n)] [Finite M] [Process] [Helpers]

lemma resident_record (c : LocalScene p N) (x : Book N) (f : L → M) :
    Resident c (c.D.record x f) :=
  resident_of_exact (Kit.good_empty.add Kit.legal_slate)
    (printed_empty.add program_slate)
    (by rw [bill_add_slate Kit.good_empty Stamp.legal_one,bill_empty_one,mul_one])
    (through_record Kit.control_add_slate)

namespace World

variable {D : Stage p N κ} {w : World D} {x : Book N} {f : L → M} {u : Set L}

lemma allows_bit :
    w.Allows (fun n => (D.c n).D.record x (bitOf (κ n ⁻¹' u))) ↔ w.Holds x u := by
  constructor
  · intro h ε he
    filter_upwards [h ε he,w.good] with n hn hg using (through_bit_iff hg).mp hn
  · intro h ε he
    filter_upwards [h ε he,w.good] with n hn hg using (through_bit_iff hg).mpr hn

lemma allows_record :
    w.Allows (fun n => (D.c n).D.record x (f ∘ κ n)) ↔ ∀ B, w.Holds x (f ⁻¹' B) := by
  simp_rw [← allows_bit]
  rw [← allows_iSup]
  have : (fun n => (D.c n).D.record x (f ∘ κ n)) =
      ⨆ B : Set M, (fun n => (D.c n).D.record x (bitOf (κ n ⁻¹' f ⁻¹' B))) :=
    funext fun n => by rw [iSup_apply]; exact Scene.record_bits ..
  rw [this]
end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
