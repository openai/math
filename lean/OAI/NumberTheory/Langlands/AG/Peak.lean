module

public import OAI.NumberTheory.Langlands.AG.Excess

/-!
# Top peak via an excess on a joint divisor

When a cycle on a projective bundle is in very high degree, evaluating
its hyperplane-section moment against an excess class on that section
recovers the entire cycle. The cycle on the section does not have to be
canonical: it just has to push to hyperplane intersection.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory CategoryTheory.Limits
variable {S : Type 1} [Category.{1} S] [HasPullbacks S] [BM S] [Biv S]
  {C Q D : S}

lemma A.pull_excess_same {f : Q ⟶ C} (ξ : A Q) (c : ℕ → A C) (m : ℕ)
    (j : D ⟶ Q) :
    pull j (excess f ξ c m) = excess (j ≫ f) (pull j ξ) c m := by
  simp [excess,pull_comp]

namespace Op.ProjLaw

variable [Good Q] [Good C] {f : Q ⟶ C} {ξ : A Q} {c : ℕ → A C} {m : ℕ} {P : Op f}

private lemma high (h : P.ProjLaw ξ (m+1)) (pos : 0 < m) (unit : c 0 = 1)
    (y : CH Q) (low : ∀ i < m, push f (A.cap (𝟙 _) (ξ ^ i) y) = 0) :
    P.eval (push f (A.cap (𝟙 _) (A.excess f ξ c m) (A.cap (𝟙 _) ξ y))) = y := by
  apply (h.basis (.id_horiz _)).detect
  intro i hi
  simp only [projGet,LinearMap.comp_apply,h.push_cap_pow hi]
  by_cases hl : i < m
  · rw [ite_eq_right (by omega),low i hl]
  obtain rfl : i = m := by omega
  rw [ite_eq_left rfl]
  have eq (a : ℕ) (k : ℕ) :
      push f (A.cap (𝟙 _) (A.pull f (c a) * ξ^k) (A.cap (𝟙 _) ξ y)) =
      A.cap (𝟙 _) (c a) (push f (A.cap (𝟙 _) (ξ^(k+1)) y)) := by
    rw [A.cap_push h.proper,Category.comp_id,pow_succ,
      map_mul,Module.End.mul_apply,A.cap_pull,Category.id_comp,map_mul,Module.End.mul_apply]
  rw [A.excess,map_sum,LinearMap.sum_apply,map_sum,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
  · rw [eq,unit,map_one,Module.End.one_apply,Nat.sub_zero,Nat.sub_add_cancel pos]
  · intro a ha hne
    rw [Finset.mem_range] at ha
    rw [eq,low _ (by omega),map_zero]

lemma peak [Good D] (h : P.ProjLaw ξ (m+1)) (pos : 0 < m) (deg : ξ.HasDegree 1)
    (unit : c 0 = 1) {j : D ⟶ Q} (pj : BProper j)
    {y : CH Q} {d : ℤ} (hy : y ∈ grade Q d)
    (bd : ∀ i : ℤ, d - m < i → grade C i = ⊥)
    {z : CH D} (joint : A.cap (𝟙 _) ξ y = push j z) :
    P.eval (push (j ≫ f)
      (A.cap (𝟙 _) (A.excess (j ≫ f) (A.pull j ξ) c m) z)) = y := by
  have low (i : ℕ) (hi : i < m) : push f (A.cap (𝟙 _) (ξ ^ i) y) = 0 := by
    have e := push_grade h.proper ((deg.pow i).cap (𝟙 _) hy)
    rwa [bd _ (by omega),Submodule.mem_bot] at e
  have t := high h pos unit y low
  rw [joint,A.cap_push pj,Category.comp_id] at t
  rw [push_comp pj h.proper,← A.pull_excess_same,A.cap_pull,Category.id_comp]
  exact t

end OAI.NumberTheory.Langlands.AG.Op.ProjLaw
