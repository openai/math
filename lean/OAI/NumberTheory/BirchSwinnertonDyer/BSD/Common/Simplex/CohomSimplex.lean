module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Alternating deletion calculus
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex

section
variable {G A : Type*} [AddCommGroup A]

/-- The alternating face differential on all simplices. Index here is the
number of vertices (so this includes the augmentation). -/
def δ {n : ℕ} (f : (Fin n → G) → A) (x : Fin (n+1) → G) : A :=
  ∑ i : Fin (n+1), ((-1 : ℤ) ^ i.val) • f (x ∘ i.succAbove)

lemma δ_zero {n : ℕ} : δ (0 : (Fin n → G) → A) = 0 := by ext; simp [δ]

lemma δ_add {n : ℕ} (f f' : (Fin n → G) → A) : δ (f + f') = δ f + δ f' := by
  ext; simp [δ, smul_add, Finset.sum_add_distrib]

lemma δ_sub {n : ℕ} (f f' : (Fin n → G) → A) : δ (f - f') = δ f - δ f' := by
  ext; simp [δ, smul_sub, Finset.sum_sub_distrib]

lemma δ_map {B : Type*} [AddCommGroup B] {F : Type*} [FunLike F A B]
    [AddMonoidHomClass F A B] (g : F) {n : ℕ} (f : (Fin n → G) → A) (x) :
    δ (fun y => g (f y)) x = g (δ f x) := by
  simp [δ, map_sum]

lemma δ_pull {H : Type*} (g : H → G) {n : ℕ} (f : (Fin n → G) → A) (x) :
    δ (fun y => f (g ∘ y)) x = δ f (g ∘ x) := rfl

lemma δ_base (f : (Fin 0 → G) → A) (x) : δ f x = f Fin.elim0 := by
  simp [δ, Subsingleton.elim (_ : Fin 0 → G) Fin.elim0]

lemma δ_cons {n : ℕ} (f : (Fin (n+1) → G) → A) (x) (y) :
    δ f (Fin.cons x y) = f y - δ (fun z => f (Fin.cons x z)) y := by
  have h : (Fin.cons x y : _ → G) ∘ (0 : Fin (n+2)).succAbove = y := by ext; simp
  have h' (i : Fin (n+1)) : (Fin.cons x y : _ → G) ∘ i.succ.succAbove =
      Fin.cons x (y ∘ i.succAbove) := by
    ext j
    cases j using Fin.cases <;> simp
  unfold δ
  rw [Fin.sum_univ_succ, h]
  simp [h', pow_succ, sub_eq_add_neg]

lemma δ_sq {n : ℕ} (f : (Fin n → G) → A) : δ (δ f) = 0 := by
  induction n with
  | zero =>
    ext x
    rw [← Fin.cons_self_tail x, δ_cons]
    simp [δ_base]
  | succ n ih =>
    ext x
    rw [← Fin.cons_self_tail x, δ_cons]
    have h g : (fun z => δ f (Fin.cons g z)) = f - δ (fun z => f (Fin.cons g z)) :=
      funext (δ_cons f g)
    rw [h, δ_sub, ih, sub_zero, sub_self]; rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex
