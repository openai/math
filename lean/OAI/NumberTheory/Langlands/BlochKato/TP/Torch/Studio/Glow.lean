module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Regular

/-!
# Good reduction is multiplicative
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open MPoly MvPolynomial

variable {μ : Type} {x : PinPoint} (hx : x.rational ≠ noon)

def pool : Subring K where
  carrier := {a | x.abv a ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb := (finite_nonarch hx ..).trans (max_le ha hb)
  neg_mem' {a} ha := show x.abv (-a) ≤ 1 by rw [x.abv.map_neg]; exact ha
  mul_mem' {a b} ha hb := show x.abv (a*b) ≤ 1 by
    rw [map_mul]
    exact (mul_le_of_le_one_left (x.abv.nonneg _) ha).trans hb

def dimmer : Ideal (pool hx) where
  carrier := {a | x.abv a < 1}
  zero_mem' := by simp
  add_mem' ha hb := (finite_nonarch hx ..).trans_lt (max_lt ha hb)
  smul_mem' a b hb := by
    change x.abv ((a : K)*b) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (x.abv.nonneg _) a.property) hb

local instance : (dimmer hx).IsPrime where
  ne_top' := by rw [Ne, Ideal.eq_top_iff_one]; change ¬ x.abv 1 < 1; simp
  mem_or_mem' {a b} h := by
    change x.abv ((a : K)*b) < 1 at h
    change x.abv a < 1 ∨ x.abv b < 1
    rw [map_mul] at h
    by_contra! hn
    exact h.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)

lemma bright_pool (f : MvPolynomial μ (pool hx)) :
    Bright x (MvPolynomial.map (pool hx).subtype f) ↔
      MvPolynomial.map (Ideal.Quotient.mk (dimmer hx)) f ≠ 0 := by
  have eq (e) : (MvPolynomial.map (Ideal.Quotient.mk (dimmer hx)) f).coeff e = 0 ↔
      x.abv (f.coeff e : pool hx) < 1 := by
    rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  unfold Bright
  simp only [coeff_map, Subring.coe_subtype]
  constructor
  · rintro ⟨_, e, h⟩ hf
    exact ((eq e).mp (by rw [hf, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])).ne h
  · intro hf
    refine ⟨fun e => (f.coeff e).property, ?_⟩
    by_contra! he
    apply hf
    ext e
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, eq]
    exact lt_of_le_of_ne (f.coeff e).property (he e)

lemma pool_preimage {f : Poly μ} (h : Bright x f) :
    ∃ g, MvPolynomial.map (pool hx).subtype g = f := by
  let a (e) : pool hx := ⟨f.coeff e, h.1 e⟩
  refine ⟨∑ e ∈ f.support, monomial e (a e), ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact f.as_sum.symm

include hx

lemma bright_mul {f g : Poly μ} (hf : Bright x f) (hg : Bright x g) : Bright x (f*g) := by
  obtain ⟨f,rfl⟩ := pool_preimage hx hf
  obtain ⟨g,rfl⟩ := pool_preimage hx hg
  rw [← map_mul, bright_pool, map_mul]
  exact mul_ne_zero ((bright_pool hx f).mp hf) ((bright_pool hx g).mp hg)

omit hx in
lemma bright_monomial (x : PinPoint) (e : μ →₀ ℕ) : Bright x (monomial e 1) := by
  classical
  refine ⟨fun d => ?_, e, by simp⟩
  rw [coeff_monomial]
  split <;> simp

lemma bright_pow {f : Poly μ} (hf : Bright x f) (n : ℕ) : Bright x (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact bright_monomial x 0
  | succ _ ih => rw [pow_succ]; exact bright_mul hx ih hf

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
