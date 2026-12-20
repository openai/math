module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Zorn

set_option autoImplicit false

@[expose] public section
namespace OAI.NumberTheory.BSD.C11

/-- Abstracting the direct-sum monoid of isomorphism classes with a
short exact sequence relation, and designating one class `o` (e.g.
the trivial line). -/
structure QuoteMarket (M : Type*) [AddCommMonoid M] where
  o : M
  ses : M → M → M → Prop
  split (X Z) : ses X (X + Z) Z
  sum {X Y Z X' Y' Z'} : ses X Y Z → ses X' Y' Z' → ses (X + X') (Y + Y') (Z + Z')

namespace QuoteMarket

variable {M : Type*} [AddCommMonoid M] (m : QuoteMarket M)
variable {X Y Z : M} {x y z : ℝ}

/-- A feasible quote relation. Write q X x if x is a quote on X. -/
structure Feasible (q : M → ℝ → Prop) : Prop where
  step {X Y Z : M} {x z : ℝ} : m.ses X Y Z → q X x → q Z z → q Y (x + z)
  zero : q 0 0
  nonneg (n : ℕ) {t} : q (n • m.o) t → 0 ≤ t

/-- A maximal feasible relation. -/
structure Prices where
  q : M → ℝ → Prop
  feasible : m.Feasible q
  max {r} : m.Feasible r → q ≤ r → r ≤ q

lemma ses_copies (n : ℕ) (h : m.ses X Y Z) : m.ses (n • X) (n • Y) (n • Z) := by
  induction n with
  | zero => simpa using m.split 0 0
  | succ _ ih => simpa only [succ_nsmul] using m.sum ih h

variable {m}

theorem Feasible.extend {q} (h : m.Feasible q) : ∃ p : m.Prices, q ≤ p.q := by
  suffices ∃ r, q ≤ r ∧ Maximal m.Feasible r by
    obtain ⟨r, hle, hr, hm⟩ := this
    exact ⟨⟨r, hr, @hm⟩, hle⟩
  refine zorn_le_nonempty₀ {r | m.Feasible r} ?_ q h
  intro c hc hs r hr
  refine ⟨fun X x => ∃ f ∈ c, f X x, ?_, fun f hf X x hfx => ⟨f, hf, hfx⟩⟩
  change m.Feasible _
  change ∀ ⦃f⦄, f ∈ c → m.Feasible f at hc
  refine ⟨?_, ⟨r, hr, (hc hr).zero⟩, ?_⟩
  · rintro X Y Z x z seq ⟨f, hf, hfx⟩ ⟨g, hg, hgz⟩
    rcases hs.total hf hg with le|le
    · exact ⟨g, hg, (hc hg).step seq (le _ _ hfx) hgz⟩
    · exact ⟨f, hf, (hc hf).step seq hfx (le _ _ hgz)⟩
  · rintro n t ⟨f, hf, hft⟩
    exact (hc hf).nonneg n hft

namespace Prices
variable (p : m.Prices)

theorem step : m.ses X Y Z → p.q X x → p.q Z z → p.q Y (x + z) := p.feasible.step

theorem split : p.q X x → p.q Y y → p.q (X + Y) (x + y) := p.step (m.split ..)

theorem copies (n : ℕ) (h : p.q X x) : p.q (n • X) (n * x) := by
  induction n with
  | zero => simpa using p.feasible.zero
  | succ _ ih => simpa [succ_nsmul, add_mul] using p.split ih h

theorem of_copies {n : ℕ} (hn : 0 < n) (h : p.q (n • X) (n * x)) : p.q X x := by
  let r : M → ℝ → Prop := fun X x => p.q (n • X) (n * x)
  have le : p.q ≤ r := fun _ _ => p.copies n
  refine p.max ⟨?_, le _ _ p.feasible.zero, ?_⟩ le X x h
  · intro A B C a c seq ha hc
    dsimp only [r]
    rw [mul_add]
    exact p.step (m.ses_copies n seq) ha hc
  · intro k t ht
    dsimp only [r] at ht
    rw [← mul_nsmul] at ht
    exact nonneg_of_mul_nonneg_right (p.feasible.nonneg _ ht) (Nat.cast_pos.mpr hn)

/-- Lower bound on all quotes. -/
def Lower (X : M) (x : ℝ) : Prop := ∀ ⦃t⦄, p.q X t → x ≤ t

/-- The least quote, as a relation. -/
structure Price (X : M) (x : ℝ) : Prop where
  offer : p.q X x
  lower : p.Lower X x

lemma lower_zero : p.Lower 0 0 := by
  intro t ht
  exact p.feasible.nonneg 0 (by simpa using ht)

lemma lower_o : p.Lower m.o 0 := by
  intro t ht
  exact p.feasible.nonneg 1 (by simpa only [one_nsmul] using ht)

private theorem cancel_many (hc : ∀ k n : ℕ, p.Lower (k • m.o + n • X) (n * x))
    (n : ℕ) (h : p.q (Y + n • X) (y + n * x)) : p.q Y y := by
  let r : M → ℝ → Prop := fun B b => ∃ n : ℕ, p.q (B + n • X) (b + n * x)
  have le : p.q ≤ r := fun _ _ hb => ⟨0, by simpa⟩
  refine p.max ⟨?_, le _ _ p.feasible.zero, ?_⟩ le Y y ⟨n, h⟩
  · rintro A B C a c seq ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i+j, ?_⟩
    rw [add_nsmul, Nat.cast_add, add_mul, add_add_add_comm a c]
    exact p.step (m.sum seq (m.split ..)) hi hj
  · rintro k t ⟨i, hi⟩
    simpa using hc k i hi

theorem cancel_o (n : ℕ) (h : p.q (Y + n • m.o) y) : p.q Y y := by
  refine p.cancel_many (X := m.o) (x := 0) ?_ n (by simpa)
  intro k i
  rw [← add_nsmul, mul_zero]
  intro t ht
  exact p.feasible.nonneg _ ht

lemma lower_copies (hx : p.Lower X x) (n : ℕ) : p.Lower (n • X) (n * x) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using p.lower_zero
  intro t ht
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mul_comm, ← le_div_iff₀ hn']
  apply hx
  apply p.of_copies hn
  rwa [mul_div_cancel₀ _ hn'.ne']

/-- Cancel stock if its quote lower bound was paid. -/
theorem cancel (hx : p.Lower X x) (h : p.q (Y + X) (y + x)) : p.q Y y := by
  refine p.cancel_many (X := X) (x := x) ?_ 1 ?_
  · intro k n
    rw [add_comm]
    exact fun _ ht => p.lower_copies hx n (p.cancel_o k ht)
  · rwa [one_nsmul, Nat.cast_one, one_mul]

theorem lower_add (hx : p.Lower X x) (hy : p.Lower Y y) : p.Lower (X+Y) (x+y) := by
  intro t ht
  rw [← le_sub_iff_add_le]
  exact hx (p.cancel hy (by rwa [sub_add_cancel]))

lemma price_zero : p.Price 0 0 := ⟨p.feasible.zero, p.lower_zero⟩

theorem price_add (hx : p.Price X x) (hy : p.Price Y y) : p.Price (X+Y) (x+y) :=
  ⟨p.split hx.offer hy.offer, p.lower_add hx.lower hy.lower⟩

theorem price_unique (hx : p.Price X x) (hy : p.Price X y) : x = y :=
  (hx.lower hy.offer).antisymm (hy.lower hx.offer)

theorem closed (hx : ∀ t > x, ∃ s, p.q X s ∧ s < t) : p.q X x := by
  let r : M → ℝ → Prop := fun X x => ∀ t > x, ∃ s, p.q X s ∧ s < t
  have le : p.q ≤ r := fun _ _ hb _ ht => ⟨_, hb, ht⟩
  refine p.max ⟨?_, le _ _ p.feasible.zero, ?_⟩ le X x hx
  · intro A B C a c seq ha hc t ht
    obtain ⟨s, hs, hs'⟩ := ha (t-c) (lt_sub_iff_add_lt.mpr ht)
    obtain ⟨u, hu, hu'⟩ := hc (t-s) (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp hs'))
    exact ⟨s+u, p.step seq hs hu, lt_sub_iff_add_lt'.mp hu'⟩
  · intro n t ht
    by_contra! tneg
    obtain ⟨s, hs, hs'⟩ := ht 0 tneg
    exact hs'.not_ge (p.feasible.nonneg n hs)

/-- If quoted and quotes bounded below, there is a price. -/
theorem exists_price (hx : p.Lower X x) (hy : p.q X y) : ∃ t, p.Price X t := by
  let S := {t | p.q X t}
  have h : BddBelow S := ⟨x, fun _ ht => hx ht⟩
  refine ⟨sInf S, p.closed ?_, fun _ ht => csInf_le h ht⟩
  intro t ht
  exact exists_lt_of_csInf_lt (show S.Nonempty from ⟨y, hy⟩) ht

end Prices
end QuoteMarket
end OAI.NumberTheory.BSD.C11
