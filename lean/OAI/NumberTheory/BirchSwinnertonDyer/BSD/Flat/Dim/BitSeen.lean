module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Fake

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

/-- Fill the first w bits arbitrarily. -/
lemma fill_testBit (w : ℕ) (r : ℕ → Bool) :
    ∃ a : ℕ, a < 2^w ∧ ∀ i, i < w → a.testBit i = r i := by
  induction w generalizing r with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ w ih =>
    obtain ⟨a,ha,h⟩ := ih (fun i => r (i+1))
    refine ⟨Nat.bit (r 0) a, Nat.bit_lt_two_pow_succ_iff.mpr ha, ?_⟩
    rintro (_|i) hi
    · exact Nat.testBit_bit_zero ..
    · rw [Nat.testBit_bit_succ]; exact h i (Nat.lt_of_succ_lt_succ hi)

namespace Fake

variable {Ω : Type} {w : ℕ}

lemma sees_nat_iff (f : Fake Ω) (x : Ω → ℕ) (a : ℕ) : f.Sees x a ↔
    ∀ i, f (fun ω => (x ω).testBit i) = a.testBit i := by
  constructor
  · exact fun h i => h _ ⟨i,rfl⟩
  · rintro h _ ⟨i,rfl⟩; exact h i

lemma Sees.testBit {f : Fake Ω} {x : Ω → ℕ} {a : ℕ} (h : f.Sees x a) (i : ℕ) :
    f (fun ω => (x ω).testBit i) = a.testBit i :=
  (sees_nat_iff ..).mp h i

lemma sees_nat_exists (f : Fake Ω) {x : Ω → ℕ} (hx : ∀ ω, x ω < 2^w) :
    ∃ a, a < 2^w ∧ f.Sees x a := by
  obtain ⟨a, ha, h⟩ := fill_testBit w (fun i => f (fun ω => (x ω).testBit i))
  refine ⟨a,ha,(sees_nat_iff ..).mpr fun i => ?_⟩
  rcases Nat.lt_or_ge i w with hi|hi
  · exact (h i hi).symm
  · have hzero (b : ℕ) (hb : b < 2^w) : b.testBit i = false :=
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hi))
    rw [hzero a ha, show (fun ω => (x ω).testBit i) = _ from funext (fun ω => hzero _ (hx ω)),
      bit_const]

lemma Sees.lt_two_pow {f : Fake Ω} {x : Ω → ℕ} {a : ℕ} (h : f.Sees x a)
    (hx : ∀ ω, x ω < 2^w) : a < 2^w := by
  obtain ⟨b,hb,hb'⟩ := f.sees_nat_exists hx
  rw [h.unique hb']
  exact hb

lemma sees_comap_iff {α β : Type} [View β] (e : α → β) (he : Function.Injective e)
    (f : Fake Ω) (x : Ω → α) (a : α) :
    letI : View α := View.comap e he
    f.Sees x a ↔ f.Sees (fun ω => e (x ω)) (e a) := by
  let : View α := View.comap e he
  constructor
  · intro h s hs; exact h _ ⟨s,hs,rfl⟩
  · rintro h _ ⟨s,hs,rfl⟩; exact h _ hs

lemma sees_bitVec_iff (f : Fake Ω) (x : Ω → BitVec w) (a : BitVec w) :
    f.Sees x a ↔ f.Sees (fun ω => (x ω).toNat) a.toNat :=
  sees_comap_iff BitVec.toNat (fun _ _ => BitVec.eq_of_toNat_eq) ..

lemma sees_bitVec_exists (f : Fake Ω) (x : Ω → BitVec w) : ∃ a, f.Sees x a := by
  obtain ⟨a, ha, h⟩ := f.sees_nat_exists (x := fun ω => (x ω).toNat) fun ω => (x ω).isLt
  exact ⟨⟨⟨a,ha⟩⟩,(sees_bitVec_iff ..).mpr h⟩

end Fake
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
