module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Index

/-!
# Variable slots and saturation

Over a scale of size Λ we use Λ variables in the shape
`(bound, tag, index)`. For b < Λ let old variables mean triples with
all coordinates < b. We have a fresh slot above them at any chosen
tag, consisting of triples (b, tag, i) with i < b.

A saturated assignment x has this property: if y shares the x-diagram
(in the terminology of `Profile`, `Shares x y`), then the diagram
of old variables under y and any b additional tokens there is
shared in turn by x on the old variables and some fresh slot.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

theorem idx_small {κ : Cardinal.{0}} (i : Idx κ) : #(Iio i) < κ := by
  simpa [Idx] using mk_Iio_lt i

namespace Scale

abbrev Var (s : Scale) := s.I × s.I × s.I

variable {s : Scale}

def level (v : s.Var) := max v.1 (max v.2.1 v.2.2)

abbrev Old (b : s.I) := {v : s.Var // level v < b}

abbrev Slot (b : s.I) := Old b ⊕ Iio b

def place {b : s.I} (tag : s.I) : Slot b → s.Var
  | .inl v => v.1
  | .inr i => (b, tag, i.1)

def fill {b : s.I} {α : Type} (x : s.Var → α) (z : Iio b → α) : Slot b → α
  | .inl v => x v.1
  | .inr i => z i

theorem mk_var_le (s : Scale) : #(Var s) ≤ s.val := by
  simp only [Var, mk_prod, lift_id, I, mk_idx, mul_eq_self s.inf, le_refl]

theorem mk_slot_lt (b : s.I) : #(Slot b) < s.val := by
  have h : #(Iio b) < s.val := idx_small b
  rw [Slot, mk_sum, lift_id, lift_id]
  refine add_lt_of_lt s.inf ?_ h
  let proj : Iio b × Iio b × Iio b → Old b :=
    fun ⟨i, j, k⟩ => ⟨(i, j, k), max_lt i.2 (max_lt j.2 k.2)⟩
  have hp : Surjective proj := by
    rintro ⟨⟨i, j, k⟩, hv⟩
    change max i (max j k) < b at hv
    rw [max_lt_iff, max_lt_iff] at hv
    exact ⟨(⟨i, hv.1⟩, ⟨j, hv.2.1⟩, ⟨k, hv.2.2⟩), rfl⟩
  refine (mk_le_of_surjective hp).trans_lt ?_
  simp only [mk_prod, lift_id]
  exact mul_lt_of_lt s.inf h (mul_lt_of_lt s.inf h h)

end Scale

namespace Theory

open Scale

variable {T : Theory} {s : Scale}

/-- Diagram saturation (with prescribed slots). -/
def Saturated {A : T.Model} (x : s.Var → T.Tok A) : Prop :=
  ∀ ⦃B : T.Model⦄ (y : s.Var → T.Tok B), Shares x y →
    ∀ (b : s.I) (z : Iio b → T.Tok B),
      ∃ tag, Shares (fill y z) (x ∘ place tag)

theorem mk_auxVar : #AuxVar = 𝔠 := mk_out _

theorem SmallSignature.mk_fact_le (hs : SmallSignature T) : #T.Fact ≤ 𝔠 := by
  have hc := aleph0_lt_continuum.{0}.le
  rw [Fact, mk_sigma]
  refine (sum_le_sum _ (fun _ => 𝔠) ?_).trans ?_
  · intro n
    simp only [mk_prod, mk_arrow, mk_fin, lift_id, mk_auxVar, power_natCast]
    exact mul_le_of_le hc (hs n) (power_nat_le hc)
  · rw [sum_const, lift_id, lift_id, mk_nat]
    exact mul_le_of_le hc hc le_rfl

theorem SmallSignature.mk_code_lt (hs : SmallSignature T) (b : s.I) :
    #(Code T (Slot b)) < s.val := by
  simp only [Code, mk_set, mk_prod, lift_id, mk_auxVar]
  apply s.strong.isStrongPrelimit
  exact mul_lt_of_lt s.inf
    (s.strong.isStrongPrelimit (hs.mk_fact_le.trans_lt s.continuum_lt))
    (s.strong.isStrongPrelimit (mul_lt_of_lt s.inf s.continuum_lt (mk_slot_lt b)))

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
