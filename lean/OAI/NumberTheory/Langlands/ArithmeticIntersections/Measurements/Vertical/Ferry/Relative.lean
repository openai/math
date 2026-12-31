module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Carries.Basics

/-!
# Distance from transaction over anchor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {S : Sale o c.s p N L}

variable [Process] [Helpers]

/-- Closeness after buying over a record. Suppose sale S already
includes that record (more generally, controls the value there)
and x too knows the record. Comparing S against x as transactions
*after the record* is equivalent to comparing S against x
standalone.

Operationally this covers the following convention. S consists
of the record followed by some transaction over that record.
When appended over the record, the record in S is redundant
(even on the nose in stock) so this compares the transaction itself.
-/
lemma relative_iff {w : Book N} {v : L → M} {x : State c.D.data L} (d : ℝ)
    (hS : (S.kit c.frame).Control w v)
    (hx : c.D.record w v ≤ x) :
    let A := Sale.record (o := o) (s := c.s) (p := p) w v
    (Compares c A (landed c S) x.val d ↔ landed c S ≤ x.val.shift d) ∧
    (Compares c A x.val (landed c S) d ↔ x.val ≤ (landed c S).shift d) := by
  intro A
  have hA : landed c A = (c.D.record w v).val := by
    have h := Carries.record (c := c) (o := o) w v
    exact le_antisymm (by simpa using h.upper) (by simpa using h.lower)
  have hs : landed c A * landed c S = landed c S := by
    rw [hA, landed, Probe.mul_shift, bill_record_mul (S.kit_good _) (S.legal _) hS]
  have hx' : landed c A * x.val = x.val := by
    rw [hA, ← State.val_sup, sup_eq_right.mpr hx]
  constructor <;> exact ⟨fun h => by simpa only [hs,hx'] using h.standalone, Compares.of_le⟩

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
