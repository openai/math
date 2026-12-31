module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.CaptureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord

/-!
# Transporting prefixes and ledger kits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {L' M V : Type}
variable {c : LocalScene p N} {t : ℝ} {f : L → M} {n : ℕ}

lemma good_ledger : (ledger c t f).Good := Kit.good_empty.add Kit.legal_slate

lemma record_ledger (B : Set M) :
    Offer.record (0,t) (f ⁻¹' B) ∈ (ledger c t f).stock :=
  .inr (Set.mem_range_self B)

@[simp] lemma pull_ledger (g : L' → L) : (ledger c t f).pull g = ledger c t (f ∘ g) := by
  simp [ledger,Kit.pull_add,pull_slate]

@[simp] lemma shift_ledger (r) : (ledger c t f).shift r = ledger c (t+r) f := by
  simp [ledger,Kit.shift_add_stock,shift_slate]; rfl

@[simp] lemma rename_ledger (e) : (ledger c t f).rename e = ledger c t f := by
  simp [ledger,Kit.rename_add,slate, ← Set.range_comp,Function.comp_def]

variable [Finite L] [∀ n, Finite (Ls n)] [Finite L']

namespace Capture.Valid
variable {z : Capture c L V}

lemma good (h : z.Valid t f n) : z.K.Good := h.bounded.target

lemma sub (h : z.Valid t f n) : (ledger c t f).Sub z.K := h.bounded.sub

lemma pull (h : z.Valid t f n) (g : L' → L) : (z.pull g).Valid t (f ∘ g) n :=
  ⟨by simpa using! h.bounded.pull g, fun j => (h.live j).pull g⟩

variable [Process] [Helpers]

lemma shift (h : z.Valid t f n) (r) : (z.shift r).Valid (t+r) f n :=
  ⟨by simpa using! h.bounded.vertical r, fun j => (h.live j).shift r⟩

lemma rename (h : z.Valid t f n) (e) : (z.rename e).Valid t f n :=
  ⟨by simpa using! h.bounded.rename e, fun j => (h.live j).rename h.good e⟩

lemma place (h : z.Valid 0 id n) (t) (g : L' → L) (e) : (z.place t g e).Valid t g n := by
  simpa using! ((h.shift t).pull g).rename e

end Capture.Valid

variable [Process] [Helpers]

lemma bill_ledger [Finite M] : bill c (ledger c t f) .one = (c.D.record (0,t) f).val := by
  rw [ledger, bill_add_slate Kit.good_empty Stamp.legal_one, bill_empty_one,mul_one]

namespace World

variable {D : Stage p N κ} {w : World D}

def Ledger (w : World D) (t : ℝ) (f : L → M) : Prop :=
  ∀ᶠ n in D.U, (ledger (D.c n) t (f ∘ κ n)).Sub (w.k n)

omit [Process] [Helpers] in
lemma Ledger.stock (h : w.Ledger t f) (B : Set M) :
    ∀ᶠ n in D.U, Offer.record (0,t) (κ n ⁻¹' f ⁻¹' B) ∈ (w.k n).stock :=
  h.mono fun _ hs => hs.stock (record_ledger B)

omit [Process] [Helpers] in
lemma Ledger.holds (h : w.Ledger t f) (B : Set M) : w.Holds (0,t) (f ⁻¹' B) :=
  holds_of_stock (h.stock B)

lemma Ledger.val (h : w.Ledger t f) (B : Set M) : w.Val t (Raw.bit κ (f ⁻¹' B)) 0 :=
  ⟨live_bit (h.stock B),(h.holds B).read⟩

lemma Ledger.means [Nontrivial N] [RawLaw] [Assembly.Theorem]
    (h : w.Ledger t f) (B : Set M) :
    w.Means t (Raw.bit κ (f ⁻¹' B)) (D.model.bit w t (f ⁻¹' B)) :=
  .bit (h.holds B) (h.val B).1

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
