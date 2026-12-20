module
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# p-adic precision bounds
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

variable {p : ℕ} [Fact p.Prime]

def Prec (n : ℤ) (x : ℚ_[p]) : Prop := x ≠ 0 → n ≤ x.valuation

namespace Prec

variable {m n : ℤ} {x y : ℚ_[p]}

lemma zero : Prec n (0 : ℚ_[p]) := fun h => (h rfl).elim

lemma self (x : ℚ_[p]) : Prec x.valuation x := fun _ => le_rfl

lemma weaken (h : Prec n x) (le : m ≤ n) : Prec m x := fun hx => le.trans (h hx)

lemma add (h : Prec n x) (k : Prec n y) : Prec n (x + y) := by
  by_cases hx : x = 0
  · rwa [hx,zero_add]
  by_cases hy : y = 0
  · rwa [hy,add_zero]
  exact fun hxy => (le_min (h hx) (k hy)).trans (Padic.le_valuation_add hxy)

lemma val_neg (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  have e := congrArg Padic.valuation (neg_sq x)
  rw [Padic.valuation_pow, Padic.valuation_pow] at e
  omega

lemma neg (h : Prec n x) : Prec n (-x) := by
  intro hx
  rw [val_neg]; exact h (neg_ne_zero.mp hx)

lemma sub (h : Prec n x) (k : Prec n y) : Prec n (x-y) :=
  sub_eq_add_neg x y ▸ h.add k.neg

lemma one : Prec 0 (1 : ℚ_[p]) := fun _ => Padic.valuation_one.ge

lemma nat (a : ℕ) : Prec 0 (a : ℚ_[p]) :=
  fun _ => by rw [Padic.valuation_natCast]; omega

lemma prime : Prec 1 (p : ℚ_[p]) := fun _ => Padic.valuation_p.ge

lemma integer (a : ℤ_[p]) : Prec 0 (a : ℚ_[p]) :=
  fun _ => by rw [PadicInt.valuation_coe]; omega

lemma mul (h : Prec n x) (k : Prec m y) : Prec (n+m) (x*y) := by
  intro hxy
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  rw [Padic.valuation_mul hx hy]
  exact add_le_add (h hx) (k hy)

lemma pow (h : Prec n x) (a : ℕ) : Prec (a*n) (x^a) := by
  induction a with
  | zero => simpa using (one (p:=p))
  | succ a ih => rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,pow_succ]; exact ih.mul h

lemma cancel (h : Prec n (x*y)) (hy : y ≠ 0) (le : m + y.valuation ≤ n) : Prec m x := by
  intro hx
  rw [← add_le_add_iff_right y.valuation, ← Padic.valuation_mul hx hy]
  exact le.trans (h (mul_ne_zero hx hy))

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℚ_[p]} (h : ∀ i ∈ s, Prec n (f i)) :
    Prec n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma unchanged (h : Prec n (x-y)) (hy : y ≠ 0) (lt : y.valuation < n) :
    x ≠ 0 ∧ x.valuation = y.valuation := by
  have low : Prec y.valuation x :=
    sub_add_cancel x y ▸ (h.weaken lt.le).add (self y)
  have high : ¬Prec (y.valuation+1) x := by
    intro k
    have : Prec (y.valuation+1) y := by simpa using k.sub (h.weaken lt)
    have := this hy; omega
  unfold Prec at high; push Not at high
  exact ⟨high.1, by have := low high.1; omega⟩

lemma coe_dvd (x : ℤ_[p]) (n : ℕ) : Prec (n:ℤ) (x : ℚ_[p]) ↔ (p : ℤ_[p])^n ∣ x := by
  by_cases e : x = 0
  · simp [e,zero]
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x e,Prec,
    PadicInt.valuation_coe, Int.ofNat_le]
  simp [e]

end Prec
end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
