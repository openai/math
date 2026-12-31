module

public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import OAI.LinearAlgebra.Langlands.Vector

/-!
# Reduction of linear maps

Linear actions on local-field vector spaces preserving the standard lattices can be reduced to
act on words. The key intertwining property is `RedVec.map`.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Word

open LinearAlgebra.Langlands NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

theorem RedVec.basisFun (i : ι) :
    RedVec (Pi.basisFun K ι i) (Pi.basisFun (Word K n) ι i) := by
  classical
  intro j
  rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-- Reduce a linear map (laws when integral). -/
def redLin (n : ℕ) (f : (ι → K) →ₗ[K] (κ → K)) :
    (ι → Word K n) →ₗ[Word K n] (κ → Word K n) :=
  (Pi.basisFun (Word K n) ι).constr (Word K n) fun i ↦ redVec n (f (Pi.basisFun K ι i))

omit [Fintype κ] in
theorem redLin_basisFun (f : (ι → K) →ₗ[K] (κ → K)) (i : ι) :
    redLin n f (Pi.basisFun (Word K n) ι i) = redVec n (f (Pi.basisFun K ι i)) :=
  Module.Basis.constr_basis ..

variable {f : (ι → K) →ₗ[K] (κ → K)}

theorem RedVec.map {x : ι → K} {w : ι → Word K n} (h : RedVec x w)
    (hf : ∀ y, ‖f y‖ ≤ ‖y‖) : RedVec (f x) (redLin n f w) := by
  rw [← sum_basisFun x, ← sum_basisFun w, map_sum, map_sum]
  simp_rw [map_smul, redLin_basisFun]
  intro j
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Red.sum fun i _ ↦
    ((redVec_self ((hf _).trans_eq (norm_basisFun i))).smul (h i)) j

theorem redLin_comp {g : (κ → K) →ₗ[K] (ν → K)}
    (hg : ∀ y, ‖g y‖ ≤ ‖y‖) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    redLin n (g.comp f) = (redLin n g).comp (redLin n f) := by
  apply LinearMap.ext
  intro w
  obtain ⟨x, h⟩ := exists_redVec w
  exact (h.map (f := g.comp f) fun y ↦ (hg _).trans (hf y)).unique ((h.map hf).map hg)

theorem redLin_id :
    redLin n (LinearMap.id : Module.End K (ι → K)) = LinearMap.id := by
  apply LinearMap.ext
  intro w
  obtain ⟨x, h⟩ := exists_redVec w
  exact (h.map (f := LinearMap.id) fun _ ↦ le_rfl).unique h

theorem redLin_dotAdj (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    redLin n (dotAdj f) = dotAdj (redLin n f) := by
  apply LinearMap.ext
  intro w
  obtain ⟨y, hy⟩ := exists_redVec w
  refine ext_dot (fun v ↦ ?_)
  obtain ⟨x, hx⟩ := exists_redVec v
  rw [dot_dotAdj]
  refine (hx.dot (hy.map (norm_dotAdj_le f hf))).unique ?_
  rw [dot_dotAdj]
  exact (hx.map hf).dot hy

theorem redLin_leftInverse {g : (κ → K) →ₗ[K] (ι → K)}
    (hg : ∀ y, ‖g y‖ ≤ ‖y‖) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (h : Function.LeftInverse g f) :
    Function.LeftInverse (redLin n g) (redLin n f) := by
  change ∀ x, ((redLin n g).comp (redLin n f)) x = x
  rw [← redLin_comp hg hf, show g.comp f = LinearMap.id from LinearMap.ext h, redLin_id]
  exact fun _ ↦ rfl

/-- Reduce an isometric equivalence to an equivalence on words. -/
def redEquiv (n : ℕ) (e : (ι → K) ≃ₗ[K] (κ → K)) (he : ∀ x, ‖e x‖ = ‖x‖) :
    (ι → Word K n) ≃ₗ[Word K n] (κ → Word K n) :=
  have h : ∀ x, ‖e.toLinearMap x‖ ≤ ‖x‖ := fun x ↦ (he x).le
  have h' : ∀ y, ‖e.symm.toLinearMap y‖ ≤ ‖y‖ := fun y ↦ by
    change ‖e.symm y‖ ≤ _
    rw [← he, e.apply_symm_apply]
  { redLin n e.toLinearMap with
    invFun := redLin n e.symm.toLinearMap
    left_inv := redLin_leftInverse h' h e.symm_apply_apply
    right_inv := redLin_leftInverse h h' e.apply_symm_apply }

theorem redEquiv_apply (e : (ι → K) ≃ₗ[K] (κ → K)) (he : ∀ x, ‖e x‖ = ‖x‖)
    (x : ι → Word K n) : redEquiv n e he x = redLin n e.toLinearMap x := rfl

theorem redEquiv_symm_apply (e : (ι → K) ≃ₗ[K] (κ → K)) (he : ∀ x, ‖e x‖ = ‖x‖)
    (x : κ → Word K n) : (redEquiv n e he).symm x = redLin n e.symm.toLinearMap x := rfl

theorem RedVec.exists_dot_one {x : ι → K} {w : ι → Word K n} (h : RedVec x w)
    (hx : ‖x‖ = 1) : ∃ v, w ⬝ᵥ v = 1 := by
  have : ¬∀ i, ‖x i‖ < 1 := fun hy ↦ ((pi_norm_lt_iff one_pos).mpr hy).ne hx
  obtain ⟨i, hi⟩ := not_forall.mp this
  have hi' : ‖x i‖ = 1 := ((norm_le_pi_norm x i).trans_eq hx).antisymm (not_lt.mp hi)
  refine ⟨red n (x i)⁻¹ • Pi.basisFun _ _ i, ?_⟩
  rw [dotProduct_comm, smul_dotProduct, basisFun_dot, smul_eq_mul]
  refine ((red_self ?_).mul (h i)).unique ?_
  · rw [norm_inv, hi', inv_one]
  · rw [inv_mul_cancel₀ (norm_pos_iff.mp (hi'.symm ▸ one_pos))]
    exact .one

theorem RedVec.dot_surjective {x : ι → K} {w : ι → Word K n} (h : RedVec x w)
    (hx : ‖x‖ = 1) : Function.Surjective (fun v ↦ w ⬝ᵥ v) := by
  obtain ⟨v, hv⟩ := h.exists_dot_one hx
  exact fun a ↦ ⟨a • v, by simp only [dotProduct_smul, hv, smul_eq_mul, mul_one]⟩

theorem dot_surjective {x : ι → K} (hx : ‖x‖ = 1) :
    Function.Surjective (fun v ↦ redVec n x ⬝ᵥ v) :=
  (redVec_self hx.le).dot_surjective hx

end OAI.ArithmeticGeometry.Langlands.Word
