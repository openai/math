module

public import OAI.Geometry.Langlands.EF.Shrink.Net
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# EF Shrink: basic lemmas on contraction
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Function

variable {A : Type} [Fintype A]

lemma card_msg [DecidableEq A] (w : A → ℕ) :
    Fintype.card (∀ a, Fin (w a) → Bool) = 2 ^ (∑ a, w a) := by
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  simp

variable {V V' : Type} [Fintype V] [Fintype V'] {d : ℕ}
variable {p : V × Fin d → V × Fin d} {w : V × Fin d → ℕ} {t : V → Table d}
variable {p' : V' × Fin d → V' × Fin d} {w' : V' × Fin d → ℕ} {t' : V' → Table d}

lemma abs_contract_le (ht : ∀ v x y, |t v x y| ≤ 1) :
    |contract p w t| ≤ 2 ^ (∑ a, w a) := by
  classical
  unfold contract
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) ?_).trans ?_
  · intro x _
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => ht ..)
  · simp only [Finset.sum_const, Finset.card_univ, card_msg, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat, le_refl]

/-- Add inactive vertices: their factors are one, their assigned outgoing words have
width zero, active vertices only read one another. Also allows bijective renaming. -/
lemma contract_padding (i : V → V') (hi : Injective i)
    (hp : ∀ v j, p' (i v, j) = (i (p (v, j)).1, (p (v, j)).2))
    (hw : ∀ v j, w' (i v, j) = w (v, j))
    (ht : ∀ v, t' (i v) = t v)
    (hw0 : ∀ v ∉ Set.range i, ∀ j, w' (v, j) = 0)
    (ht1 : ∀ v ∉ Set.range i, ∀ x y, t' v x y = 1) :
    contract p' w' t' = contract p w t := by
  classical
  let e : V × Fin d → V' × Fin d := fun a => (i a.1, a.2)
  have he : Injective e := fun _ _ h =>
    Prod.ext (hi (congrArg Prod.fst h)) (congrArg (fun a : V' × Fin d => a.2) h)
  have : w = w' ∘ e := funext fun ⟨_, _⟩ => (hw ..).symm
  subst w
  have hw' (a) (ha : a ∉ Set.range e) : w' a = 0 := by
    rcases a with ⟨v, j⟩
    apply hw0
    rintro ⟨v', rfl⟩
    exact ha ⟨(v', j), rfl⟩
  let r : (∀ a, Fin (w' a) → Bool) → ∀ a, Fin ((w' ∘ e) a) → Bool :=
    fun x a => x (e a)
  have hr : Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card, card_msg, card_msg]
    constructor
    · intro x y h
      funext a
      by_cases ha : a ∈ Set.range e
      · obtain ⟨b, rfl⟩ := ha
        exact congrFun h b
      · funext k
        exact Fin.elim0 (Fin.cast (hw' a ha) k)
    · exact congrArg _ (Fintype.sum_of_injective e he (w' ∘ e) w' hw' (fun _ => rfl)).symm
  unfold contract
  apply Fintype.sum_bijective r hr
  intro x
  symm
  apply Fintype.prod_of_injective i hi _ _ (fun _ hv => ht1 _ hv _ _)
  intro v
  rw [ht]
  simp only [hp]
  rfl

end OAI.Geometry.Langlands.EF.Shrink
