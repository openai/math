module

public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Op.HomogeneousPart
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Nonnegative part product
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  [HasPullbacks C] [GradeLaw C] [HomogeneousSeeds C]
variable {X T : C}

namespace A

lemma projected [Good T] (u : T ⟶ X) (a : A X) {j} {x : CH T}
    (hx : x ∈ grade T j) {i d} (e : j - d = i) :
    gradeProj (grade T) i (cap u a x) = cap u (a.part d) x := by
  subst i
  exact (Op.part_action a (.id _) _ _ hx).symm

lemma below [Good T] (u : T ⟶ X) (a : A X) (ha : ∀ d < 0, a.part d = 0)
    {j} {x : CH T} (hx : x ∈ grade T j) {i} (h : j < i) :
    gradeProj (grade T) i (cap u a x) = 0 := by
  rw [projected u a hx (show j - (j - i) = i by omega), ha _ (by omega),map_zero]
  rfl

lemma part_mul (a b : A X) (ha : ∀ d < 0, a.part d = 0) (hb : ∀ d < 0, b.part d = 0) (n : ℕ) :
    (a*b).part n = ∑ i ∈ Finset.antidiagonal n, a.part i.1 * b.part i.2 := by
  apply ext
  intro T _ u x
  have s := GradeLaw.split T
  induction x using s.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | homog j x hx =>
    rw [← projected _ _ hx rfl,map_mul,Module.End.mul_apply]
    let D := Finset.antidiagonal n
    let w : ℕ × ℕ → ℤ := fun i => j - i.2
    let I := D.image w
    obtain ⟨S,hS⟩ := s.finite_sum (cap u b x)
    rw [← hS (I ∪ S) Finset.subset_union_right,map_sum,map_sum]
    rw [← Finset.sum_subset (s₁ := I) Finset.subset_union_left]
    · dsimp only [I]
      rw [Finset.sum_image, map_sum,LinearMap.sum_apply]
      · apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_antidiagonal.mp hi
        rw [projected u a (s.proj_mem ..) (show w i - i.1 = j - n by dsimp [w]; omega),
            projected u b hx (rfl : j - i.2 = w i),map_mul]
        rfl
      · rintro ⟨i,j⟩ h ⟨v,z⟩ h' e
        have := Finset.mem_antidiagonal.mp h
        have := Finset.mem_antidiagonal.mp h'
        dsimp [w] at e
        ext <;> omega
    · intro k _ hk
      by_cases hi : j < k
      · rw [below u b hb hx hi,map_zero,map_zero]
      apply below u a ha (s.proj_mem ..)
      by_contra h
      exact hk (Finset.mem_image.mpr ⟨((k+n-j).toNat,(j-k).toNat),
        Finset.mem_antidiagonal.mpr (by dsimp; omega),by dsimp [w]; omega⟩)

end A
end OAI.NumberTheory.Langlands.AG
