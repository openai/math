module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Ground

/-!
# Market rules

Connection data for two profiles, possibly with different angles in
different pairs. Two calculi:

* `Cable`, budgeting behind a second profile whose factors are each
  in contact with the first.
* `Gain`, budgeting how far in front a second profile will land.

Combine the two for `Over`: the clearance game.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

structure Market (P : Type*) where
  mass : P → ℝ
  touch : P → P → ℝ → ℝ → Prop

namespace Market

universe u
variable {P : Type u} [PartialOrder P] [AddCommGroup P]
variable {m : Market P} {p q : P} {k b : ℝ}

/-- Division of q against p at angle k with lag b. -/
inductive Cable (m : Market P) (p : P) : P → ℝ → ℝ → Prop
  | zero (hp : 0 ≤ p) {k : ℝ} (hk : 1 ≤ k) : Cable m p 0 k 0
  | contact {q : P} {M k E : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M) (le : M ≤ k)
      (h : m.touch p q M E) : Cable m p q k (M * m.mass q)
  | add {q v : P} {k a b : ℝ} :
      Cable m p q k a → Cable m p v k b → Cable m p (q + v) k (a + b)

namespace Cable

lemma first (h : m.Cable p q k b) : 0 ≤ p := by induction h <;> assumption

lemma second [IsOrderedAddMonoid P] (h : m.Cable p q k b) : 0 ≤ q := by
  induction h with
  | zero => exact le_rfl
  | contact => assumption
  | add _ _ h j => exact add_nonneg h j

lemma angle (h : m.Cable p q k b) : 1 ≤ k := by
  induction h with
  | contact _ _ h le => exact h.trans le
  | _ => assumption

lemma lag (h : m.Cable p q k b) (nn : ∀ {q}, 0 ≤ q → 0 ≤ m.mass q) : 0 ≤ b := by
  induction h with
  | zero => exact le_rfl
  | contact _ hq h => exact mul_nonneg (zero_le_one.trans h) (nn hq)
  | add _ _ h j => exact add_nonneg h j

lemma sum {ι : Type*} (hp : 0 ≤ p) (hk : 1 ≤ k) (s : Finset ι)
    {q : ι → P} {b : ι → ℝ} (h : ∀ i ∈ s, m.Cable p (q i) k (b i)) :
    m.Cable p (∑ i ∈ s, q i) k (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (m := m) hp hk)
  | @insert i s ne ih =>
      rw [Finset.sum_insert ne, Finset.sum_insert ne]
      exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cable

def Fairway (m : Market P) (p q : P) (M : ℝ) : Prop :=
  m.touch p q M (M * m.mass p * m.mass q)

variable [Module ℝ P]

/-- Full balance at the given split, on the pieces used to fill the layers. -/
structure Spring (m : Market P) (p q : P) (k : ℝ) : Prop where
  first : 0 ≤ p
  second : 0 ≤ q
  angle : 1 ≤ k
  mass : m.mass (p + q) = m.mass p + m.mass q
  pq : ∀ u ∈ Set.Icc (0 : ℝ) 1, m.Fairway p (u • q) k
  qp : ∀ u ∈ Set.Icc (0 : ℝ) 1, m.Fairway q (u • p) k

lemma Spring.symm (h : m.Spring p q k) : m.Spring q p k :=
  ⟨h.second, h.first, h.angle, by rw [add_comm q p, h.mass, add_comm], h.qp, h.pq⟩

lemma Spring.fairway (h : m.Spring p q k) : m.Fairway p q k := by
  simpa only [one_smul] using h.pq 1 ⟨zero_le_one, le_rfl⟩

/-- Score certificate, relative to the first profile. -/
inductive Gain (m : Market P) : P → P → ℝ → ℝ → Prop
  | free {p q : P} {k b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : m.mass p = 0) : Gain m p q k b
  | zero {p : P} (hp : 0 ≤ p) (k : ℝ) : Gain m p 0 k 0
  | proportional {p : P} (hp : 0 ≤ p) (k : ℝ) {u : ℝ} (hu : 0 ≤ u) :
      Gain m p (u • p) k (k * m.mass (u • p))
  | contact {p q : P} {M k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M) (le : M ≤ k)
      (h : m.Fairway p q M) : Gain m p q k (M * m.mass q)
  | add {p q v : P} {k a b : ℝ} :
      Gain m p q k a → Gain m p v k b → Gain m p (q + v) k (a + b)
  | merge {p q v : P} {k b : ℝ} (h : m.Spring p q k) :
      Gain m p v k b → Gain m q v k b → Gain m (p + q) v k b
  | down {p q : P} {k l b : ℝ} : Gain m p q k (k * b) → 0 ≤ l → l ≤ k → Gain m p q l (l * b)
  | anti {p q : P} {k a b : ℝ} : Gain m p q k b → a ≤ b → Gain m p q k a

namespace Gain

lemma first [IsOrderedAddMonoid P] (g : m.Gain p q k b) : 0 ≤ p := by
  induction g with
  | merge h => exact add_nonneg h.first h.second
  | _ => assumption

lemma second [IsOrderedAddMonoid P] [PosSMulMono ℝ P] (g : m.Gain p q k b) : 0 ≤ q := by
  induction g with
  | zero => exact le_rfl
  | proportional h _ hu => exact smul_nonneg hu h
  | add _ _ h j => exact add_nonneg h j
  | _ => assumption

lemma sum {ι : Type*} (hp : 0 ≤ p) (s : Finset ι)
    {q : ι → P} {b : ι → ℝ} (h : ∀ i ∈ s, m.Gain p (q i) k (b i)) :
    m.Gain p (∑ i ∈ s, q i) k (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (m := m) hp k)
  | @insert i s ne ih =>
      rw [Finset.sum_insert ne, Finset.sum_insert ne]
      exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Gain

/-- Clearing q modulo a sum. Simultaneous: in each summand pᵢ we must earn,
besides the target score a,

* the full lag for dividing out the other summands,
* the full kᵢ times the mass of pᵢ.

No requirement of uniform angles or separation costs. -/
structure Coalition (m : Market P) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → P) (k : ι → ℝ) (b : ι → ι → ℝ) (q : P) (a : ℝ) : Prop where
  first : ∀ i ∈ s, 0 ≤ p i
  second : 0 ≤ q
  angle : ∀ i ∈ s, 1 ≤ k i
  cable : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → m.Cable (p i) (p j) (k i) (b i j)
  gain : ∀ i ∈ s, m.Gain (p i) q (k i)
    (a + k i * m.mass (p i) + ∑ j ∈ s.erase i, b i j)

/-- Ink of first profile must lie in ink of second on windows of horizontal
width at most a. -/
inductive Over (m : Market P) : P → P → ℝ → Prop
  | «enough» {p q : P} {a : ℝ} (hq : 0 ≤ q) (h : q ≤ p) : Over m p q a
  | coalition {ι : Type u} [DecidableEq ι] {s : Finset ι} {p : ι → P} {k : ι → ℝ}
      {b : ι → ι → ℝ} {q : P} {a : ℝ} : Coalition m s p k b q a →
      Over m q (∑ i ∈ s, p i) a

lemma Over.nonneg [IsOrderedAddMonoid P] (h : m.Over p q b) : 0 ≤ p ∧ 0 ≤ q := by
  cases h with
  | «enough» hq h => exact ⟨hq.trans h, hq⟩
  | coalition c => exact ⟨c.second, Finset.sum_nonneg c.first⟩

end Market
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
