module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Cost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate

/-!
# Basic transactions and the gap bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L]
variable {c : LocalScene p N} {S : Sale o c.s p N L}
variable {x : State c.D.data L} {d e : ℝ}

namespace Carries

lemma mono (h : Carries c S x d) (hle : d ≤ e) : Carries c S x e where
  upper := h.upper.trans (Probe.shift_mono le_rfl (by exact_mod_cast hle))
  lower := h.lower.trans (Probe.shift_mono le_rfl (by exact_mod_cast hle))
  absorbs := Compares.mono h.absorbs hle

private lemma of_through {z} (h : Through c 1 (S.kit c.frame) z d) :
    Absorbs c S z d := by
  intro M _ g H hg hs _ U hu
  have h' := h g hg hs ((Sale.extra_pin hg hs).pair hu).legal
  simpa only [Probe.pull_one, mul_one, total_one_bg] using h'

lemma single {P : Page c.s p N L} (hp : P.Good) {r}
    (h : Abode c x d (P.kit c.frame) r) :
    Carries c (.single (o := o) P hp r) x d :=
  ⟨h.upper, h.lower, of_through h.through⟩

variable [Process] [Helpers]

lemma empty : Carries c (Sale.empty (o := o)) (⊥ : State c.D.data L) 0 := by
  have h : landed c (Sale.empty (o := o) (L := L)) = 1 := by
    rw [landed, Sale.kit_empty]
    simp [Sale.empty, Sale.single, bill_empty_one]
  exact ⟨by simp [h], by simp [h], Compares.of_le (by simp)⟩

lemma record (w : Book N) [Finite M] (v : L → M) :
    Carries c (.record (o := o) w v) (c.D.record w v) 0 := by
  have h : landed c (.record (o := o) w v) = (c.D.record w v).val := by
    rw [landed, Sale.kit_record]
    change (bill c _ .one).shift (0:ℝ) = _
    rw [bill_add_slate Kit.good_empty Stamp.legal_one, bill_empty_one]
    simp
  refine ⟨by simp [h], by simp [h], of_through (through_record ?_)⟩
  rw [Sale.kit_record]
  exact Kit.control_add_slate

variable {z : Probe c.D.data L}

omit [Process] [Helpers] in
lemma absorbs_of (h : Carries c S x d) (k : z ≤ x.val.shift e) :
    Absorbs c S z (e+d) :=
  (Compares.of_le k).trans h.absorbs

lemma le_of_absorbs (h : Carries c S x d) (k : Absorbs c S z e) :
    z ≤ x.val.shift (d+e+d:ℝ) := by
  have lo : z ≤ (landed c S * z).shift d := by
    rw [← Probe.shift_mul]
    exact (one_mul z).symm.le.trans (mul_le_mul' (x.one_le.trans h.lower) le_rfl)
  rw [EReal.coe_add, EReal.coe_add]
  exact Probe.le_shift_trans (Probe.le_shift_trans lo k.standalone) h.upper

end Carries

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
