module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Basis

/-!
# Compatible primitive roots for choosing bases
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

namespace Mu

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]

lemma compatible_primitive (inv : (ℓ : K) ≠ 0) :
    ∃ x : ℕ → K, (∀ n, IsPrimitiveRoot (x n) (ℓ^(n+1))) ∧ ∀ n, x (n+1) ^ ℓ = x n := by
  choose y hy using fun x : K => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos ℓ)
  obtain ⟨z,hz⟩ := primitive_exists ℓ inv
  let x := fun n : ℕ => y^[n] z
  have e (n) : x (n+1) ^ ℓ = x n := by
    unfold x
    rw [Function.iterate_succ_apply', hy]
  refine ⟨x, ?_, e⟩
  intro n
  induction n with
  | zero => simpa [x]
  | succ n h =>
    constructor
    · rw [pow_succ' ℓ (n+1),pow_mul,e]
      exact h.pow_eq_one
    · intro k hk
      have d : ℓ^(n+1) ∣ k := h.dvd_of_pow_eq_one k (by rw [← e,pow_right_comm,hk,one_pow])
      obtain ⟨k,rfl⟩ := (dvd_pow_self ℓ (Nat.succ_ne_zero n)).trans d
      rw [pow_mul,e] at hk
      rw [pow_succ']
      exact mul_dvd_mul_left _ (h.dvd_of_pow_eq_one _ hk)

lemma compatible_basis (inv : InvertibleOn (spec K) ℓ) {X : Spc} (f : X ⟶ spec K) :
    ∃ b : ∀ n : ℕ, Basis X (ℓ^(n+1)),
      ∀ n, (b (n+1)).down (pow_dvd_pow ℓ (Nat.le_succ _)) = b n := by
  obtain ⟨x,h,e⟩ := compatible_primitive (inv.atField (𝟙 (spec K)))
  refine ⟨fun n => (Basis.ofRoot _ (h n)).pull f, ?_⟩
  intro n
  rw [Basis.down_pull,Basis.down_ofRoot]
  have k : x (n+1) ^ (ℓ^(n+1+1) / ℓ^(n+1)) = x n := by
    rw [pow_succ ℓ (n+1), Nat.mul_div_cancel_left _ (NeZero.pos _), e]
  simp only [k]

end Mu

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
