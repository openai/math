module

public import Mathlib.Data.Nat.Prime.Defs
public import OAI.GroupTheory.Langlands.Fredholm
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Index ratio of a difference operator

If `1 + S + ... + S^(p-1) = 0` for p prime then `p` and `(S-1)^(p-1)`
divide one another. Consequently the corresponding endos have the
same range and kernel.
-/

noncomputable section

namespace OAI.GroupTheory.Langlands.Fredholm

open Function Subgroup

section Ring

open Finset

variable {R : Type*} [Ring R] {p : ℕ}

open Polynomial in
private theorem expand (d : R) (h : ∑ i ∈ range p, (d + 1) ^ i = 0) :
    ∑ i ∈ range p, (p.choose (i + 1) : R) * d ^ i = 0 := by
  have he := congrArg (aeval d) (geom_sum_X_comp_X_add_one_eq_sum (R := ℤ) p)
  simp only [aeval_comp, map_add, map_one, aeval_X, map_sum, map_mul, map_pow,
    map_natCast, h] at he
  exact he.symm

private theorem middle (hp : Nat.Prime p) (d : R) (h : ∑ i ∈ range p, (d + 1) ^ i = 0) :
    d * (p : R) ∣ (p : R) + d ^ (p - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
  replace h := expand d h
  rw [sum_range_succ, sum_range_succ', Nat.choose_self, Nat.cast_one, one_mul,
    Nat.choose_one_right, pow_zero, mul_one, add_assoc] at h
  rw [Nat.add_sub_cancel, ← neg_eq_of_add_eq_zero_right h, dvd_neg]
  apply dvd_sum
  intro i hi
  have hp' : n + 1 + 1 ∣ (n + 1 + 1).choose (i + 1 + 1) :=
    hp.dvd_choose_self (by omega) (by have := mem_range.mp hi; omega)
  rw [pow_succ', ← mul_assoc, Nat.cast_commute _ d |>.eq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (Nat.cast_dvd_cast hp')) _

private theorem left (hp : Nat.Prime p) (d : R) (h : ∑ i ∈ range p, (d + 1) ^ i = 0) :
    (p : R) ∣ d ^ (p - 1) ∧ d ^ (p - 1) ∣ (p : R) := by
  have hd := middle hp d h
  constructor
  · have he : (p : R) ∣ d * (p : R) := ⟨d, (Nat.cast_commute p d).symm⟩
    simpa using dvd_sub (he.trans hd) (dvd_refl (p : R))
  · suffices ∀ n ≤ p - 1, d ^ n ∣ (p : R) from this _ le_rfl
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have he : d ^ (n + 1) ∣ d * (p : R) := by
        rw [pow_succ']
        exact mul_dvd_mul_left _ (ih (by omega))
      simpa using dvd_sub (he.trans hd) (pow_dvd_pow d hn)

private def Factors {M : Type*} [Monoid M] (a b : M) : Prop :=
  b ∣ a ∧ ∃ c, a = c * b

open MulOpposite in
private theorem both (hp : Nat.Prime p) (s : R) (h : ∑ i ∈ range p, s ^ i = 0) :
    Factors ((s - 1) ^ (p - 1)) (p : R) ∧ Factors (p : R) ((s - 1) ^ (p - 1)) := by
  let d := s - 1
  have h' : ∑ i ∈ range p, (d + 1) ^ i = 0 := by simpa [d]
  have h'' : ∑ i ∈ range p, (op d + 1) ^ i = 0 := by
    simpa using congrArg op h'
  obtain ⟨h₁, h₂⟩ := left hp d h'
  obtain ⟨⟨x, hx⟩, y, hy⟩ := left hp _ h''
  refine ⟨⟨h₁, x.unop, ?_⟩, h₂, y.unop, ?_⟩
  · simpa using congrArg unop hx
  · simpa using congrArg unop hy

end Ring

private theorem Factors.map {M N : Type*} [Monoid M] [Monoid N]
    {a b : M} (h : Factors a b) (f : M →* N) :
    Factors (f a) (f b) := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  exact ⟨⟨_, (congrArg f hx).trans (map_mul f b x)⟩,
    _, (congrArg f hy).trans (map_mul f y b)⟩

variable {A : Type*} [CommGroup A] {p : ℕ}

private theorem range_sub {f g : Monoid.End A}
    (h : Factors f g) : f.range ≤ g.range := by
  obtain ⟨x, rfl⟩ := h.1
  rintro _ ⟨a, rfl⟩
  exact ⟨x a, rfl⟩

private theorem ker_sub {f g : Monoid.End A}
    (h : Factors f g) : g.ker ≤ f.ker := by
  obtain ⟨x, rfl⟩ := h.2
  intro a ha
  change g a = 1 at ha
  change x (g a) = 1
  rw [ha, map_one]

private theorem ratio_eq {f g : Monoid.End A}
    (h : Factors f g) (h' : Factors g f) : ratio f = ratio g := by
  erw [ratio, ratio, (range_sub h).antisymm (range_sub h'), (ker_sub h').antisymm (ker_sub h)]

private def μ : AddMonoid.End (Additive A) →* Monoid.End A where
  toFun := MonoidHom.toAdditive.symm
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem μ_sum (u : ℕ → AddMonoid.End (Additive A)) (n : ℕ) (a : A) :
    μ (∑ i ∈ Finset.range n, u i) a = ∏ i ∈ Finset.range n, μ (u i) a := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Finset.prod_range_zero]; rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih]; rfl

public theorem ratio_diff (hp : Nat.Prime p) (s d : Monoid.End A)
    (hd : ∀ a, d a = s a / a)
    (hs : ∀ a, ∏ i ∈ Finset.range p, (s ^ i) a = 1) :
    ratio d ^ (p - 1) = powQ p A := by
  let t : AddMonoid.End (Additive A) := MonoidHom.toAdditive s
  have ht : ∑ i ∈ Finset.range p, t ^ i = 0 := by
    ext a
    change μ (∑ i ∈ Finset.range p, t ^ i) a.toMul = 1
    rw [μ_sum]
    simp only [map_pow]
    exact hs _
  obtain ⟨h, h'⟩ := both hp t ht
  have he := ratio_eq (h.map μ) (h'.map μ)
  have hm : μ (t - 1) = d := MonoidHom.ext fun a => (hd a).symm
  have hn : μ (p : AddMonoid.End (Additive A)) = (powMonoidHom p : Monoid.End A) :=
    MonoidHom.ext fun a => congrArg Additive.toMul (AddMonoid.End.natCast_apply p (Additive.ofMul a))
  rw [map_pow, hm, hn, ratio_pow] at he
  exact he

end OAI.GroupTheory.Langlands.Fredholm
