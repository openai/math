module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ledger
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport

/-!
# Pricing a prefix and final request
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L : Type} [Finite L]

def tolerance (m : ℕ) : ℝ := 1 / (m+1 : ℝ)

/-- Kit with prefix witnesses and some chosen live signal. -/
structure Ticket (c : LocalScene p N) (t : ℝ) (f : L → M) (m : ℕ) where
  kit : Kit c.s p N L
  offset : ℝ
  signal : Signal p L
  bounded : Bounded c 1 (ledger c t f) kit offset (offset + tolerance m)
  live : kit.Live t signal

namespace Ticket

variable {c : LocalScene p N} {t : ℝ} {f : L → M} {m : ℕ}
variable (z : Ticket c t f m)

def finalKit (b : ℝ) : Kit c.s p N L :=
  z.kit.add (full c.frame (0,t) z.signal b)

def price (b : ℝ) : Probe c.D.data L :=
  (bill c (z.finalKit b) .one).shift (-z.offset : ℝ)

lemma good : z.kit.Good := z.bounded.target

lemma good_final (b) : (z.finalKit b).Good :=
  z.good.add z.live.isOpen.legal_full

variable [Process] [Helpers]

lemma record_le_price [Finite M] (b) : (c.D.record (0,t) f).val ≤ z.price b := by
  have h := (z.bounded.local_bounds Stamp.legal_one).1
  rw [total_one_bg,total_one_bg,bill_ledger] at h
  rw [price,EReal.coe_neg,← Probe.shift_le_iff]
  exact h.trans bill_add

lemma one_le_price [Finite M] (b) : 1 ≤ z.price b :=
  (c.D.record (0,t) f).one_le.trans (z.record_le_price b)

variable {P : Probe c.D.data L} {b r : ℝ}

lemma spend_final [Finite M] (hp : P * z.price b ≤ P.shift r) :
    Spend c P Kit.empty (z.finalKit b) r := by
  refine ⟨z.offset,Bounded.empty_iff.mpr ⟨z.good_final b,?_,?_⟩⟩
  · have h : P ≤ P * z.price b := by simpa using mul_le_mul_right (z.one_le_price b) P
    rwa [price,Probe.mul_shift,EReal.coe_neg, ← Probe.shift_le_iff] at h
  · rw [price,Probe.mul_shift,Probe.shift_le_iff,Probe.shift_shift] at hp
    simpa [total,add_comm] using hp

/-- Can merge in a prefix independently. -/
structure Fits (H : Kit c.s p N L) : Prop where
  good : H.Good
  sub : (ledger c t f).Sub H
  disjoint : Disjoint H.osc.dom z.kit.osc.dom

namespace Fits
variable {z} {H : Kit c.s p N L}

section
omit [Process] [Helpers]
lemma apart (h : z.Fits H) : (ledger c t f).Apart H z.kit :=
  Kit.empty_apart.mpr h.disjoint

lemma in_union (h : z.Fits H) : z.kit.Sub (H.union z.kit) :=
  (h.apart.compat h.sub z.bounded.sub).sub_union_right

lemma bounded (h : z.Fits H) : Bounded c P H (H.union z.kit) z.offset (z.offset + tolerance m) := by
  simpa using (z.bounded.union h.good h.sub h.apart).mul_bg P


end

lemma upper (h : z.Fits H)
    (hq : Charge c P (H.union z.kit) (full c.frame (0,t) z.signal b) r) :
    total c P H .one * z.price b ≤ (total c P H .one).shift (tolerance m + r : ℝ) := by
  have k := (h.bounded.trans hq.bounded).local_bounds Stamp.legal_one
  rw [price,Probe.mul_shift,
    ← total_union_one h.good (z.good_final b) h.disjoint Stamp.legal_one,
    finalKit,Kit.union_add,Probe.shift_le_iff,Probe.shift_shift]
  simpa [add_comm,add_left_comm,add_assoc] using k.2

end Fits
end Ticket

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
