module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions

/-!
# Counting bounds

Two key counting estimates for circuit construction. The elementary bounded-multiplicities
encoding gives a sufficient bound in both cases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {α : Type*} [DecidableEq α] {n B : ℕ}

private def counts (s : Multiset α) (h : s.card ≤ n) : α → Fin (n + 1) :=
  fun x => ⟨s.count x, Nat.lt_succ_of_le ((s.count_le_card x).trans h)⟩

private theorem counts_inj {s t : Multiset α} {hs : s.card ≤ n} {ht : t.card ≤ n}
    (e : counts s hs = counts t ht) : s = t :=
  Multiset.ext.mpr fun x => congrArg Fin.val (congrFun e x)

/-- Bound on the number of distinct antidiagonal terms, for coefficient calculation. -/
theorem card_antidiagonal_le [Fintype α] {s : Multiset α} (h : s.card ≤ n) :
    s.antidiagonal.toFinset.card ≤ (n + 1) ^ Fintype.card α := by
  have ha (x : s.antidiagonal.toFinset) : x.val.1 + x.val.2 = s :=
    Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp x.property)
  have hc (x : s.antidiagonal.toFinset) : x.val.1.card ≤ n :=
    calc
      _ ≤ x.val.1.card + x.val.2.card := Nat.le_add_right _ _
      _ ≤ n := by rw [← Multiset.card_add, ha]; exact h
  let f := fun x => counts _ (hc x)
  have hi : Function.Injective f := by
    intro x y e
    have e₁ := counts_inj e
    have eq := (ha x).trans (ha y).symm
    rw [e₁] at eq
    exact Subtype.ext (Prod.ext e₁ (add_left_cancel eq))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi

/-- The universe of possible template terms is finite with controlled size. -/
theorem exists_term_finset (m k : ℕ) (hk : 0 < k) (hB : B ≤ 2 * k) :
    ∃ s : Finset (Term B), (∀ e, e ∈ s ↔ Term.Bounds m k e) ∧
      s.card ≤ (2 * k + 1) ^ (2 * B + 4) := by
  let P (e : Term B) := Term.Bounds m k e
  let f (x : Subtype P) :
      ((Letter B → Fin (2 * k + 1)) × Fin B × Fin (2 * k + 1) × Bool) :=
    (counts x.val.slots (by have := x.property.degree; omega),
      x.val.pad, ⟨x.val.high, by have := x.property.degree; omega⟩, x.val.extra)
  have hi : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Term.ext (counts_inj h.1) h.2.1 h.2.2.1 h.2.2.2)
  let := Fintype.ofInjective f hi
  refine ⟨Finset.univ.map (Function.Embedding.subtype P), ?_, ?_⟩
  · intro e
    simp [P]
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Letter.card] at h
  rw [Finset.card_map, Finset.card_univ]
  apply h.trans
  rw [show 2 * B + 4 = 2 * B + 1 + (1 + (1 + 1)) by omega, pow_add _ (2 * B + 1)]
  apply Nat.mul_le_mul_left
  rw [pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
