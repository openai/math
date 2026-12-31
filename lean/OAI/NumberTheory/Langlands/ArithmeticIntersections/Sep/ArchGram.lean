module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramSubmod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.GramBound
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Embedding-averaged log volume identities
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix

variable {F : Type} [Field F] [NumberField F]
variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]


lemma archGram_reindex (A : Matrix m n F) (e : p ≃ m) (f : q ≃ n) :
    archGram (A.submatrix e f) = archGram A := by
  apply Finset.expect_congr rfl
  intro σ _
  exact logGram_reindex (A.map σ) e f

lemma archGram_one [DecidableEq m] : archGram (1 : Matrix m m F) = 0 := by
  simp [archGram, logGram_square]

lemma archGram_mul {A : Matrix m m F} {B : Matrix m n F} (ha : Wide A) (hb : Wide B) :
    archGram (A * B) = archGram A + archGram B := by
  unfold archGram
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro σ _
  rw [Matrix.map_mul, logGram_mul (ha.map σ) (hb.map σ)]

lemma archGram_block {A : Matrix m n F} {B : Matrix p q F} (ha : Wide A) (hb : Wide B) :
    archGram (fromBlocks A 0 0 B) = archGram A + archGram B := by
  unfold archGram
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro σ _
  simpa [fromBlocks_map] using logGram_block (ha.map σ) (hb.map σ)

open scoped Kronecker in
lemma archGram_kronecker {A : Matrix m n F} {B : Matrix p q F} (ha : Wide A) (hb : Wide B) :
    archGram (A ⊗ₖ B) = Fintype.card p * archGram A + Fintype.card m * archGram B := by
  unfold archGram
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro σ _
  have : (A ⊗ₖ B).map σ = (A.map σ) ⊗ₖ (B.map σ) := by ext; simp
  rw [this, logGram_kronecker (ha.map σ) (hb.map σ)]

lemma archGram_pair_le {A : Matrix m n F} {B : Matrix p n F} (h : Wide (A.fromRows B)) :
    archGram (A.fromRows B) ≤ archGram A + archGram B := by
  unfold archGram
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  rw [fromRows_map]
  exact logGram_pair_le (by rw [← fromRows_map]; exact h.map σ)

lemma archGram_submod {A : Matrix m n F} {B : Matrix p n F} {C : Matrix q n F}
    (h : Wide ((A.fromRows B).fromRows C)) (h' : Wide (A.fromRows C)) :
    archGram ((A.fromRows B).fromRows C) + archGram A ≤
    archGram (A.fromRows B) + archGram (A.fromRows C) := by
  unfold archGram
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  simp only [fromRows_map]
  apply logGram_submod
  · simpa only [fromRows_map] using h.map σ
  · simpa only [fromRows_map] using h'.map σ

lemma archGram_smul_natCast {A : Matrix m n F} (ha : Wide A) (d : ℕ) (hd : d ≠ 0) :
    archGram ((d : F) • A) = Fintype.card m * Real.log d + archGram A := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have h (σ : F →+* ℂ) : ((d : F) • A).map σ = (d : ℂ) • A.map σ := by
    ext; simp
  simp [archGram, h, logGram_smul (ha.map _) hd', Finset.expect_add_distrib]

lemma archGram_le [Nonempty n] {A : Matrix m n F} (ha : Wide A)
    {x : ℝ} (hx : ∀ (σ : F →+* ℂ) i j, ‖σ (A i j)‖ ≤ Real.exp x) :
    archGram A ≤ Fintype.card m * (Real.log (Fintype.card n) + x) :=
  Finset.expect_le Finset.univ_nonempty (fun σ _ ↦ logGram_le (ha.map σ) (hx σ))

lemma archGram_mul_le [Nonempty n] [Nonempty p] {A : Matrix m n F} {B : Matrix n p F}
    (hab : Wide (A * B))
    {x : ℝ} (hx : ∀ (σ : F →+* ℂ) i j, ‖σ (B i j)‖ ≤ Real.exp x) :
    archGram (A * B) ≤ archGram A +
      Fintype.card m * (Real.log (Fintype.card p) + (Real.log (Fintype.card n) + x)) := by
  rw [← Fintype.expect_const (ι := F →+* ℂ) (_ * _ : ℝ), archGram, archGram,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  have h := hab.map σ
  rw [Matrix.map_mul] at h ⊢
  exact logGram_mul_le h (hx σ)

lemma archGram_graph_le [DecidableEq m] [Nonempty m] (A : Matrix m n F)
    {g : (F →+* ℂ) → ℝ} (hg : ∀ σ, 0 ≤ g σ)
    (h : ∀ (σ : F →+* ℂ) i j, ‖σ (A i j)‖ ≤ Real.exp (g σ)) :
    archGram (A.fromCols (1 : Matrix m m F)) ≤
    Fintype.card n * (Real.log (Fintype.card (m ⊕ n)) + 𝔼 σ, g σ) := by
  rw [← Fintype.expect_const (ι := F →+* ℂ) (Real.log _),
    ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro σ _
  rw [fromCols_map, Matrix.map_one _ (map_zero σ) (map_one σ), logGram_graph]
  refine logGram_le (wide_graph _) ?_
  rintro i (j|j)
  · simpa using h σ j i
  · by_cases e : i = j
    · simpa [e] using Real.one_le_exp (hg σ)
    · simp [e, Real.exp_nonneg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
