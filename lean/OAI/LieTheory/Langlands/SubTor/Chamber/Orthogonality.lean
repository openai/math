module

public import OAI.LieTheory.Langlands.SubTor.Chamber.Denominator
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Weyl + Schur = orthogonality of denominator transforms
-/

@[expose] public noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open MeasureTheory.Langlands NumberTheory.Langlands

open AddMonoidAlgebra Classical Function _root_.MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)


/-- Weyl denominator without the leading phase. -/
def delta (t : T.S) : ℂ := ∏ a ∈ C.pos, conj (1 - T.char a t)

lemma continuous_delta : Continuous C.delta := by
  unfold delta; fun_prop

lemma delta_mul_conj (t : T.S) : C.delta t * conj (C.delta t) = C.jacobian t := by
  rw [Complex.mul_conj', delta, norm_prod, jacobian, Finset.prod_pow, Complex.ofReal_pow]
  simp_rw [Complex.norm_conj]

/-- Denominator transform. -/
def denChar (x : URep.Class G) : ℤ[T.h] := C.denominator * T.formalChar x

/-- Integral Fourier expansion after a rho shift. -/
structure DenFourier (f : ℤ[T.h]) (F : T.S → ℂ) : Prop where
  mem : ∀ m, f.coeff m ≠ 0 → m - C.rho ∈ T.X
  eval : ∀ z, T.eval z f = Complex.exp (⟪C.rho, z⟫ * I) * F (T.exp z)

variable [IsCompactLie G]

section Den

variable [RootGeometry.{u}]

lemma eval_denominator_delta (z : T.h) :
    T.eval z C.denominator = Complex.exp (⟪C.rho, z⟫ * I) * C.delta (T.exp z) := by
  rw [C.eval_denominator, delta]
  congr 1
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  rw [map_sub, map_one, T.char_exp (T.root_mem_X (C.pos_subset ha)),
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

lemma denFourier_denominator_mul {f : ℤ[T.h]} {F : T.S → ℂ}
    (hf : ∀ n, f.coeff n ≠ 0 → n ∈ T.X) (he : ∀ z, T.eval z f = F (T.exp z)) :
    C.DenFourier (C.denominator * f) (fun t ↦ C.delta t * F t) :=
  ⟨C.support_denominator_mul f hf,
   fun z ↦ by rw [map_mul, C.eval_denominator_delta, he, mul_assoc]⟩

lemma denFourier_denChar (x : URep.Class G) :
    C.DenFourier (C.denChar x) (fun t ↦ C.delta t * x.char t.val) :=
  C.denFourier_denominator_mul
    (fun _ hn ↦ T.mem_X_of_mem_weights x (by simpa [coeff_formalChar] using hn))
    (T.eval_formalChar x)

end Den

section Fourier

variable [TorusTheory.For G] {C} {f g : ℤ[T.h]} {F F' : T.S → ℂ}

lemma DenFourier.expansion (h : C.DenFourier f F) (t : T.S) :
    F t = ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * T.char (m - C.rho) t := by
  obtain ⟨z, rfl⟩ := T.exp_surjective t
  apply mul_left_cancel₀ (Complex.exp_ne_zero _)
  rw [← h.eval, T.eval_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [T.char_exp (h.mem _ (Finsupp.mem_support_iff.mp hm)), mul_left_comm,
    ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← inner_add_left, add_sub_cancel]

lemma DenFourier.continuous (h : C.DenFourier f F) : Continuous F := by
  rw [funext h.expansion]; fun_prop

variable [MeasurableSpace G] [BorelSpace G]

private lemma integral_char_mul_conj_char {m n : T.h} (hm : m ∈ T.X) (hn : n ∈ T.X) :
    ∫ t : T.S, T.char m t * conj (T.char n t) ∂haarProb T.S =
      if m = n then 1 else 0 := by
  have he (t : T.S) : T.char n t * conj (T.char n t) = 1 := by
    rw [Complex.mul_conj', T.norm_char hn, Complex.ofReal_one, one_pow]
  split
  · subst m; simp_rw [he]; simp
  rename_i hne
  by_contra h
  apply hne
  apply T.char_inj hm hn
  ext t
  have hh := integral_mul_left_eq_self (μ := haarProb T.S)
    (fun u ↦ T.char m u * conj (T.char n u)) t
  simp_rw [map_mul, mul_mul_mul_comm (T.char m t) _ (conj (T.char n t)),
    integral_const_mul] at hh
  have he' : T.char m t * conj (T.char n t) = 1 :=
    mul_right_cancel₀ h (hh.trans (one_mul _).symm)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (he t)) (he'.trans (he t).symm)

lemma DenFourier.integral_char (h : C.DenFourier f F) {m : T.h} (hm : m - C.rho ∈ T.X) :
    ∫ t : T.S, F t * conj (T.char (m - C.rho) t) ∂haarProb T.S = (f.coeff m : ℂ) := by
  simp_rw [h.expansion, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum, Finset.sum_eq_single m]
  · rw [integral_const_mul, integral_char_mul_conj_char hm hm, ite_eq_left rfl, mul_one]
  · intro n hn hne
    rw [integral_const_mul, integral_char_mul_conj_char
      (h.mem n (Finsupp.mem_support_iff.mp hn)) hm, ite_eq_right (by simpa), mul_zero]
  · intro hn
    rw [integral_const_mul, Finsupp.notMem_support_iff.mp hn, Int.cast_zero, zero_mul]
  · intro n _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)

lemma DenFourier.integral (h : C.DenFourier f F) (h' : C.DenFourier g F') :
    ∫ t, F t * conj (F' t) ∂haarProb T.S =
      (↑(∑ m ∈ g.coeff.support, f.coeff m * g.coeff m) : ℂ) := by
  simp_rw [h'.expansion, map_sum, map_mul, map_intCast, Finset.mul_sum]
  rw [integral_finsetSum, Int.cast_sum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp_rw [mul_left_comm _ (g.coeff m : ℂ)]
    rw [integral_const_mul, h.integral_char (h'.mem _ (Finsupp.mem_support_iff.mp hm)),
      Int.cast_mul, mul_comm]
  · intro n _
    exact (h.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Fourier

variable [RootTheory.{u}] [ConnectedSpace G]

lemma orthogonality_denChar (hT : T.IsMax) (σ τ : UDual G) :
    ∑ m ∈ (C.denChar τ.val).coeff.support,
      (C.denChar σ.val).coeff m * (C.denChar τ.val).coeff m =
      if σ = τ then Nat.card T.W else 0 := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  have he := C.weyl_integration hT (f := fun g ↦ σ.val.char g * conj (τ.val.char g))
    (σ.val.continuous_char.mul τ.val.continuous_char.star)
    (fun g x ↦ by rw [σ.val.char_conj, τ.val.char_conj])
  rw [show ∫ g, σ.val.char g * conj (τ.val.char g) ∂haarProb G = _ from
    σ.char_orthonormal τ, mul_ite, mul_one, mul_zero] at he
  rw [← Int.cast_inj (α := ℂ),
    ← (C.denFourier_denChar σ.val).integral (C.denFourier_denChar τ.val)]
  push_cast
  rw [he]
  congr 1
  funext t
  rw [map_mul, ← C.delta_mul_conj, mul_mul_mul_comm]

lemma sum_sq_denChar (hT : T.IsMax) (σ : UDual G) :
    ∑ m ∈ (C.denChar σ.val).coeff.support, (C.denChar σ.val).coeff m ^ 2 =
      Nat.card T.W := by
  simpa only [sq, ite_eq_left] using C.orthogonality_denChar hT σ σ

lemma denChar_injective_on_irreducibles (hT : T.IsMax) {σ τ : UDual G}
    (he : C.denChar σ.val = C.denChar τ.val) : σ = τ := by
  by_contra h
  have hh := C.orthogonality_denChar hT σ τ
  rw [ite_eq_right h, he, C.orthogonality_denChar hT, ite_eq_left rfl] at hh
  exact (Int.natCast_pos.mpr Nat.card_pos).ne' hh

end OAI.LieTheory.Langlands.SubTor.Chamber
