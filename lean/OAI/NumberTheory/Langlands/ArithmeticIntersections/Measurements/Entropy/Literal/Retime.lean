module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Scale

/-!
# Through filter with slots retimed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Scale Filter

set_option autoImplicit false
variable {lens : Unit} [Observer lens]

local notation "F" => (lex : Filter Scale)

variable {C : Type} {r s : C → ℕ}

private def cap (r : C → ℕ) (n : ℕ) (f : C → ℝ) (k : ℝ) : C → ℝ :=
  fun i => if r i < n then f i else k

/-- Cut through a last active tick (one value for all coincident slots). -/
private lemma trim (n m : ℕ) (P : (C → ℝ) → Prop)
    (ext : ∀ f g : C → ℝ, (∀ i, r i ≤ n → f i = g i) → P f = P g)
    (below : ∀ i, r i < n → s i < m)
    (at_eq : ∀ i, r i = n → s i = m) :
    (∀ᶠ σ in F, P (σ ∘ s)) ↔
      ∀ᶠ (k : ℕ) in (free : Filter ℕ), ∀ᶠ σ in F, P (cap r n (σ ∘ s) k) := by
  rw [← eventually_fresh m (P := fun σ k => P (cap r n (σ ∘ s) k)) ?_]
  · refine eventually_congr (.of_forall fun σ => ?_)
    refine Iff.of_eq (ext _ _ ?_)
    intro i hi
    rcases hi.lt_or_eq with h | h
    · exact (ite_eq_left h).symm
    · simp [cap,h,at_eq i h]

  · intro σ τ e
    refine funext fun k => congrArg P (funext fun i => ?_)
    unfold cap
    split
    · next h => exact e _ (below i h)
    · rfl

private lemma reduced (order : ∀ i j, r i < r j ↔ s i < s j)
    (n : ℕ) (P : (C → ℝ) → Prop)
    (ext : ∀ f g : C → ℝ, (∀ i, r i < n → f i = g i) → P f = P g) :
    (∀ᶠ σ in F, P (σ ∘ r)) ↔ ∀ᶠ σ in F, P (σ ∘ s) := by
  induction n generalizing P with
  | zero =>
    exact eventually_congr (.of_forall fun σ => Iff.of_eq (ext _ _ (by simp)))
  | succ n ih =>
    by_cases h : ∃ j, r j = n
    · obtain ⟨j,rfl⟩ := h
      simp only [Nat.lt_succ_iff] at ext
      rw [trim (r := r) (s := r) (r j) (r j) P ext (fun _ => id) (fun _ => id),
          trim (r := r) (s := s) (r j) (s j) P ext (fun i => (order i j).mp) ?_]
      · refine eventually_congr (.of_forall fun k =>
          ih (fun f => P (cap r (r j) f k)) (fun f g e => congrArg P ?_))
        refine funext fun i => ?_
        by_cases c : r i < r j <;> simp [cap,c,e]
      · intro i e; have := order i j; have := order j i; omega
    · exact ih P (fun f g e => ext f g fun i hi =>
        e i ((Nat.le_of_lt_succ hi).lt_of_ne (fun q => h ⟨i,q⟩)))

/-- Slot assignments with the same order and ties give identical filters. -/
lemma retime_slots [Finite C] (order : ∀ i j, r i < r j ↔ s i < s j) (P : (C → ℝ) → Prop) :
    (∀ᶠ σ in F, P (σ ∘ r)) ↔ ∀ᶠ σ in F, P (σ ∘ s) := by
  obtain ⟨n,hn⟩ := (Set.finite_range r).bddAbove
  exact reduced order (n+1) P (fun _ _ e =>
    congrArg P (funext fun i => e i (Nat.lt_succ_of_le (hn ⟨i,rfl⟩))))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
