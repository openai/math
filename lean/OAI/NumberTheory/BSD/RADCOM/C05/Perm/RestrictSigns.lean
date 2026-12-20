module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.ChargeMoment

/-!
# Restriction of sign tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PermCharge

open scoped BigOperators

variable {I J : Type*} (l r : J ↪ I)

def restrict (z : Signs I) : Signs J := (z.1 ∘ l, z.2 ∘ r)

def extend (z : Signs J) : Signs I :=
  (Function.extend l z.1 0, Function.extend r z.2 0)

@[simp] theorem restrict_extend (z : Signs J) : restrict l r (extend l r z) = z :=
  Prod.ext (funext fun _ => l.injective.extend_apply ..) (funext fun _ => r.injective.extend_apply ..)

theorem restrict_add (x y : Signs I) :
    restrict l r (x + y) = restrict l r x + restrict l r y := rfl

theorem expect_comp_surjective {G H : Type*} [Fintype G] [AddGroup G]
    [Fintype H] [AddGroup H] (p : G → H) (surj : Function.Surjective p)
    (add : ∀ x y, p (x + y) = p x + p y) (f : H → ℝ) :
    𝔼 x, f (p x) = 𝔼 y, f y := by
  have h (y) : (𝔼 x, f (p x + y)) = 𝔼 x, f (p x) := by
    obtain ⟨z, rfl⟩ := surj y
    refine Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => ?_
    rw [← add]; rfl
  have k (x) : (𝔼 y, f (p x + y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addLeft (p x)) _ _ fun _ => rfl
  simpa only [k, h, Finset.expect_const Finset.univ_nonempty] using
    (Finset.expect_comm Finset.univ Finset.univ (fun x y => f (p x + y))).symm

variable [Fintype I] [Fintype J] {n : ℕ}

theorem expect_restricts [DecidableEq I] [DecidableEq J] (f : (Fin n → Signs J) → ℝ) :
    𝔼 x : Fin n → Signs I, f (fun t => restrict l r (x t)) = 𝔼 y, f y :=
  expect_comp_surjective _ (fun y => ⟨fun t => extend l r (y t),
    funext fun t => restrict_extend l r (y t)⟩) (fun _ _ => rfl) f

variable {π : Equiv.Perm I} {τ : Equiv.Perm J}

theorem parity_extend (h : ∀ j, π (l j) = r (τ j)) (z : Signs J) :
    parity π (extend l r z) = parity τ z := by
  unfold parity extend
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map l)), Finset.sum_map]
  · simp only [h, l.injective.extend_apply, r.injective.extend_apply]
  · intro i _ hi
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi
    simp [Function.extend_apply' _ _ _ hi]

theorem partialPooled_add_compl [DecidableEq I] (π : Equiv.Perm I)
    (s : Finset I) (z : Fin n → Signs I) :
    partialPooled π s z + partialPooled π sᶜ z = pooled π z := by
  rw [← partialPooled_univ]
  simp_rw [partialPooled, Finset.sum_product]
  rw [← add_div, ← Finset.sum_add_distrib]
  simp only [Finset.sum_add_sum_compl]

theorem partialPooled_restrict (h : ∀ j, π (l j) = r (τ j)) (z : Fin n → Signs I) :
    partialPooled π (Finset.univ.map l) z =
      Real.sqrt (Fintype.card J) / Real.sqrt (Fintype.card I) *
        pooled τ (fun t => restrict l r (z t)) := by
  rw [← partialPooled_univ]
  simp_rw [partialPooled, Finset.sum_product, Finset.sum_map]
  have e (t j) :
      atom π (t, l j) z = atom τ (t, j) (fun t => restrict l r (z t)) := by
    simp [atom, h, restrict]
  simp_rw [e]
  cases isEmpty_or_nonempty J
  · simp
  · have h : Real.sqrt (Fintype.card J) ≠ 0 := by
      have : 0 < Fintype.card J := Fintype.card_pos
      positivity
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ h]

end OAI.NumberTheory.BSD.RADCOM.PermCharge
