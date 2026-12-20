module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Taylor
public import OAI.RingTheory.Frobenius.PBasis

/-!
# Single-letter coefficient estimates

`FormalMotion.weight_le_of_coeff` lets us bound the weight at exponent `j` in terms
of weights of Cartier components at exponents ≤ `j / p` and weights of
`p`-monomials.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
noncomputable section

variable {ι : Type*} {p : ℕ}

/-- Inductively propagate estimates on coordinates to a monomial in them.
`d` stands for the total degree. -/
lemma monomial_induction {M : Type*} [CommMonoid M] [Fintype ι]
    (P : ℕ → M → Prop) (x : ι → M)
    (one : P 0 1) (coord : ∀ i, P 1 (x i))
    (mul : ∀ {d d' : ℕ} {a b : M}, P d a → P d' b → P (d + d') (a * b))
    (e : ι → Fin p) :
    ∃ d ≤ Fintype.card ι * (p - 1), P d (pMonomial x e) := by
  classical
  refine ⟨∑ i, (e i).val, ?_, ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      Nat.le_pred_of_lt (e i).isLt
  · rw [pMonomial_eq]
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => simpa using one
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        refine mul ?_ ih
        generalize (e i).val = n
        induction n with
        | zero => simpa using one
        | succ n ih => rw [pow_succ]; exact mul ih (coord i)

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {A : Subalgebra k K} (σ : FormalMotion A) (m : LogValuation K Γ) (c : Γ)

/-- Gauss weight of the term of order `j` at log-radius `c`. -/
def weight (j : ℕ) (f : K) : WithBot Γ :=
  m (σ.taylor j f) + ↑(j • c)

@[simp] lemma weight_zero (j : ℕ) : σ.weight m c j 0 = ⊥ := by
  simp [weight]

@[simp] lemma weight_zero_apply (f : K) : σ.weight m c 0 f = m f := by
  simp [weight]

lemma weight_one (j : ℕ) : σ.weight m c j 1 = if j = 0 then 0 else ⊥ := by
  by_cases h : j = 0 <;> simp [h, weight]

lemma weight_algebraMap_le [m.Trivial k] (j : ℕ) (a : k) :
    σ.weight m c j (algebraMap k K a) ≤ 0 := by
  by_cases h : j = 0
  · rw [h, weight_zero_apply]
    exact m.trivial_le a
  simp [weight, taylor_algebraMap, h]

lemma weight_smul_le [m.Trivial k] (j : ℕ) (a : k) (f : K) :
    σ.weight m c j (a • f) ≤ σ.weight m c j f := by
  rw [weight, weight, map_smul]
  exact add_le_add (m.map_smul_le _ _) le_rfl

variable {j : ℕ} {f g : K} {b : WithBot Γ}

private lemma add_offset_le {x y : K} {a : WithBot Γ}
    (hx : m x + a ≤ b) (hy : m y + a ≤ b) :
    m (x + y) + a ≤ b := by
  refine (add_le_add (m.map_add x y) le_rfl).trans ?_
  rw [← max_add_add_right]
  exact max_le hx hy

lemma weight_add_le (hf : σ.weight m c j f ≤ b) (hg : σ.weight m c j g ≤ b) :
    σ.weight m c j (f + g) ≤ b := by
  rw [weight, map_add]
  exact add_offset_le m hf hg

lemma weight_span_le [m.Trivial k] {s : Set K}
    (h : ∀ x ∈ s, σ.weight m c j x ≤ b) (hf : f ∈ Submodule.span k s) :
    σ.weight m c j f ≤ b := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ hx hy => exact σ.weight_add_le m c hx hy
  | smul r x _ hx => exact (σ.weight_smul_le m c j r x).trans hx

lemma weight_mono {b c : Γ} (h : b ≤ c) (j : ℕ) (f : K) :
    σ.weight m b j f ≤ σ.weight m c j f :=
  add_le_add le_rfl (WithBot.coe_le_coe.mpr (nsmul_le_nsmul_right h j))

private lemma sum_offset_le {s : Finset ι} {x : ι → K} {a : WithBot Γ}
    (h : ∀ i ∈ s, m (x i) + a ≤ b) :
    m (∑ i ∈ s, x i) + a ≤ b :=
  Finset.sum_induction _ (fun z ↦ m z + a ≤ b)
    (fun _ _ ↦ add_offset_le m) (by simp) h

lemma weight_sum_le {s : Finset ι} {x : ι → K}
    (h : ∀ i ∈ s, σ.weight m c j (x i) ≤ b) :
    σ.weight m c j (∑ i ∈ s, x i) ≤ b := by
  rw [weight, map_sum]
  exact sum_offset_le m h

lemma weight_mul_le
    (h : ∀ r s, r + s = j → σ.weight m c r f + σ.weight m c s g ≤ b) :
    σ.weight m c j (f * g) ≤ b := by
  rw [weight, taylor_mul]
  apply sum_offset_le
  rintro ⟨r, s⟩ hrs
  obtain rfl : r + s = j := Finset.mem_antidiagonal.mp hrs
  rw [m.map_mul, add_smul, WithBot.coe_add, add_add_add_comm]
  exact h r s rfl

variable [ExpChar K p]

lemma weight_char_pow_mul (r : ℕ) (f : K) :
    σ.weight m c (p * r) (f ^ p) = p • σ.weight m c r f := by
  rw [weight, weight, taylor_char_pow_mul, m.map_pow,
    mul_smul, WithBot.coe_nsmul (r • c), smul_add]

lemma weight_le_of_coeff [Finite ι] {x : ι → K} (hx : IsPBasis p x)
    (h : ∀ e r s, p * r + s = j →
      p • σ.weight m c r (hx.coeff f e) + σ.weight m c s (pMonomial x e) ≤ b) :
    σ.weight m c j f ≤ b := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [← hx.pSum_coeff f, pSum_eq]
  refine σ.weight_sum_le m c fun e _ ↦ σ.weight_mul_le m c fun i s hi ↦ ?_
  by_cases hp : p ∣ i
  · obtain ⟨r, rfl⟩ := hp
    rw [weight_char_pow_mul]
    exact h e r s hi
  rw [weight, taylor_char_pow, ite_eq_right hp, m.map_zero, WithBot.bot_add, WithBot.bot_add]
  exact bot_le

end
end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
