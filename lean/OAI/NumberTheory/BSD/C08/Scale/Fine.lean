module

public import OAI.NumberTheory.BSD.Prob.Penalty.Basic

/-!
# Subdividing penalties

Split into pieces of small positive weights, omitting zeros. Also an
induction principle for consuming a penalty one charge at a time when
the remaining charges are pushed to a changing space of targets.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Penalty

variable {α β : Type*}

/-- Weights in (0, ε]. -/
def Fine (p : Penalty α) (ε : ℝ) : Prop :=
  ∀ s ∈ p.entries, 0 < (s.1 : ℝ) ∧ (s.1 : ℝ) ≤ ε

@[simp]
theorem fine_zero (ε : ℝ) : (0 : Penalty α).Fine ε := by
  simp [Fine]

theorem fine_add (p q : Penalty α) (ε : ℝ) :
    (p + q).Fine ε ↔ p.Fine ε ∧ q.Fine ε := by
  simp only [Fine, entries_add, List.mem_append, or_imp]
  exact forall_and

theorem fine_one {c ε : ℝ} (hc : 0 ≤ c) (x : α) :
    (one c x).Fine ε ↔ 0 < c ∧ c ≤ ε := by
  simp only [Fine, entries_one, List.mem_singleton, forall_eq, Real.coe_toNNReal _ hc]

theorem fine_push (p : Penalty α) (f : α → β) (ε : ℝ) :
    (p.push f).Fine ε ↔ p.Fine ε := by
  simp only [Fine, entries_push, List.mem_map, forall_exists_index, and_imp]
  constructor
  · exact fun h _ hs => h _ _ hs rfl
  · rintro h _ s hs rfl
    exact h s hs

theorem Fine.push {p : Penalty α} {ε} (hp : p.Fine ε) (f : α → β) :
    (p.push f).Fine ε :=
  (fine_push ..).mpr hp

private theorem exists_fine_one {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (x : α) :
    ∃ q : Penalty α, q.Fine ε ∧ (∀ y ∈ q, y = x) ∧ (∀ f, q.sum f = c * f x) := by
  rcases hc.eq_or_lt with rfl | hc
  · exact ⟨0, by simp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (c / ε)
  have hn' : (0 : ℝ) < n := lt_trans (div_pos hc hε) hn
  let h := c / n
  have h₀ : 0 < h := div_pos hc hn'
  have h₁ : h ≤ ε := (div_le_iff₀' hn').mpr ((div_lt_iff₀ hε).mp hn).le
  have many (i : ℕ) : ∃ q : Penalty α, q.Fine ε ∧ (∀ y ∈ q, y = x) ∧
      (∀ f, q.sum f = (i * h) * f x) := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨q, hf, he, hs⟩ := ih
      refine ⟨q + one h x, (fine_add ..).mpr ⟨hf, (fine_one h₀.le x).mpr ⟨h₀, h₁⟩⟩, ?_, ?_⟩
      · exact fun y hy => ((mem_add ..).mp hy).elim (he y) (mem_one ..).mp
      · intro f
        rw [add_sum, hs, one_sum, max_eq_left h₀.le, Nat.cast_succ, add_mul, add_mul, one_mul]
  simpa only [h, mul_div_cancel₀ _ hn'.ne'] using many n

theorem exists_fine (p : Penalty α) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Penalty α, q.Fine ε ∧ (∀ x ∈ q, x ∈ p) ∧ (∀ f, q.sum f = p.sum f) := by
  induction p using Penalty.induction with
  | zero => exact ⟨0, by simp⟩
  | cons c hc x p ih =>
    obtain ⟨q, hf, he, hs⟩ := ih
    obtain ⟨r, hf', he', hs'⟩ := exists_fine_one hε hc x
    refine ⟨r + q, (fine_add ..).mpr ⟨hf', hf⟩, ?_, ?_⟩
    · intro y hy
      rw [mem_add, mem_one]
      exact ((mem_add ..).mp hy).imp (he' y) (he y)
    · intro f
      rw [add_sum, add_sum, hs, hs', one_sum, max_eq_left hc]

/-- Induction with changing space of targets. The base case must hold at zero
in every space. The inductive step must work for a penalty formed by adding
a single charge to a tail, given the IH for that tail pushed to any space.
For an induction restricted to fine penalties, one can incorporate the
`Fine` assumption in the motive; see `fine_add`, `fine_one`, and `Fine.push`. -/
theorem induction_push {ι : Type*} {L : ι → Type*} {P : ∀ i, Penalty (L i) → Prop}
    (zero : ∀ i, P i 0)
    (cons : ∀ i c, 0 ≤ c → ∀ (x : L i) (p : Penalty (L i)),
      (∀ j (f : L i → L j), P j (p.push f)) → P i (one c x + p))
    (i : ι) (p : Penalty (L i)) : P i p := by
  suffices ∀ j (f : L i → L j), P j (p.push f) by
    simpa only [push_id] using this i id
  induction p using Penalty.induction with
  | zero => intro j f; exact zero j
  | cons c hc x p ih =>
    intro j f
    rw [add_push, one_push]
    apply cons j c hc
    intro k g
    rw [push_push]
    exact ih _ _

end OAI.NumberTheory.BSD.Penalty
