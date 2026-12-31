module

public import OAI.NumberTheory.Langlands.Fr.FramedBasic
public import OAI.NumberTheory.Langlands.WittFrobenius

/-!
Polynomial-regular families. For each target bracket depth, after uniformly
clearing p-denominators, we can match to arbitrary digit precision with
an Ainf-coefficient polynomial in one sufficiently late root.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open Fr
variable {p : ℕ} [Fact p.Prime] {Z : Type*}
local notation "A" => AinfC p
local notation "R" => FrameC p

/-- Congruence between a rational element and an integral approximant,
up to p^m and deep bracket. -/
def Match (d : ℝ) (m : ℕ) (x : R) (v : A) : Prop :=
  ∃ e : A, x - algebraMap A R (v + (p : A)^m * e) ∈ ideal p d

lemma Match.weaken {d d' m} {x : R} {v : A} (h : Match d m x v) (le : d' ≤ d) :
    Match d' m x v :=
  let ⟨_,he⟩ := h
  ⟨_,ideal_anti le he⟩

lemma Match.int {d m} {x : R} {v : A} (h : Match d m x v) : IsInt d x :=
  let ⟨_,he⟩ := h
  ⟨_,he⟩

lemma Match.times {d m} {x : R} {v : A} (h : Match d m x v) (a : A) :
    Match d m (algebraMap A R a * x) (a * v) := by
  obtain ⟨e,he⟩ := h
  refine ⟨a * e,?_⟩
  rw [mul_left_comm _ a, ← mul_add, map_mul, ← mul_sub]
  exact Ideal.mul_mem_left _ _ he

lemma Match.total {κ : Type*} [Fintype κ] {d m} {x : κ → R} {v : κ → A}
    (h : ∀ i, Match d m (x i) (v i)) :
    Match d m (∑ i, x i) (∑ i, v i) := by
  choose e he using h
  refine ⟨∑ i, e i, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun i _ => he i)

structure Root (e : ℕ → Z → A) : Prop where
  pow : ∀ n z, e (n + 1) z ^ p = e n z
  frob : ∀ n z, Witt.frob (e (n + 1) z) = e n z

def Regular (e : ℕ → Z → A) (f : Z → R) : Prop :=
  ∀ d : ℝ, ∃ k : ℕ, ∀ m : ℕ, ∃ (n : ℕ) (P : Polynomial A),
    ∀ z, Match d m ((p : R)^k * f z) (P.eval (e n z))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
