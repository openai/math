module

public import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
public import OAI.NumberTheory.Langlands.MGL.Swap

/-!
# Lower normalized induction of a pair, as the opposite product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}

open scoped TensorProduct
open Filter _root_.Topology

variable (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

/-- Lower normalized induction, via upper normalized induction of swapped pair. -/
abbrev lowerProdAt : SmRep (MGL n K) :=
  prodAt ((Nat.add_comm b a).trans h) τ π

abbrev lowerProd : SmRep (MGL (a+b) K) :=
  lowerProdAt rfl π τ

/-- Evaluation in lower convention. -/
def lowerEval (g : MGL n K) : (lowerProdAt h π τ) →ₗ[ℂ] (π.V ⊗[ℂ] τ.V) :=
  (TensorProduct.comm ℂ τ.V π.V).toLinearMap.comp
    (prodEval ((Nat.add_comm b a).trans h) τ π (MGL.swap₂ a b h * g))

lemma lowerEval_eq (g : MGL n K) (v : lowerProdAt h π τ) :
    lowerEval h π τ g v =
    TensorProduct.comm ℂ τ.V π.V
      (prodEval ((Nat.add_comm b a).trans h) τ π (MGL.swap₂ a b h * g) v) := rfl

lemma lowerEval_ρ (g k : MGL n K) (v : lowerProdAt h π τ) :
    lowerEval h π τ g ((lowerProdAt h π τ).ρ k v) = lowerEval h π τ (g * k) v := by
  rw [lowerEval_eq, lowerEval_eq, ← mul_assoc]
  rfl

lemma lowerProdAt_ext {v w : lowerProdAt h π τ}
    (he : ∀ g, lowerEval h π τ g v = lowerEval h π τ g w) : v = w := by
  apply prodAt_ext
  intro g
  specialize he ((MGL.swap₂ a b h)⁻¹ * g)
  rw [lowerEval_eq, lowerEval_eq, mul_inv_cancel_left] at he
  exact (TensorProduct.comm ℂ _ _).injective he

lemma lowerEval_smooth (v : lowerProdAt h π τ) :
    ∀ᶠ k in 𝓝 (1 : MGL n K), ∀ g, lowerEval h π τ (g * k) v = lowerEval h π τ g v :=
  ((lowerProdAt h π τ).smooth v).mono fun k hk g => by rw [← lowerEval_ρ, hk]

omit [IsUltrametricDist K] in
lemma deltaHalf_swap (m : MGL a K × MGL b K) :
    deltaHalf (m.2, m.1) = (deltaHalf m)⁻¹ := by
  rw [deltaHalf_apply, deltaHalf_apply, mul_inv_rev]
  have e (χ : LocalChar K) (x : Kˣ) : χ⁻¹ x = (χ x)⁻¹ := rfl
  simp only [neg_div, LocalChar.normPow_neg, e, inv_inv]

lemma lowerEval_block (m : MGL a K × MGL b K) (g : MGL n K) (v : lowerProdAt h π τ) :
    lowerEval h π τ (MGL.block₂ a b h m * g) v =
    (deltaHalf m : ℂ)⁻¹ • TensorProduct.map (π.ρ m.1) (τ.ρ m.2) (lowerEval h π τ g v) := by
  rw [lowerEval_eq, lowerEval_eq, ← mul_assoc, MGL.swap₂_mul_block₂, mul_assoc,
    prodEval_block, deltaHalf_swap, Units.val_inv_eq_inv_val, map_smul, TensorProduct.map_comm]
  rfl

end OAI.NumberTheory.Langlands.BZ
