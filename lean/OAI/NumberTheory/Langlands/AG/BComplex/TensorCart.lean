module

public import OAI.NumberTheory.Langlands.AG.BComplex.Tensor
public import OAI.NumberTheory.Langlands.AG.BComplex.Homology
import OAI.NumberTheory.Langlands.IsBC.CancelTensor

/-!
# Tensoring with cartesian maps

Tensor a cartesian map by an additively bijective map: the result is a
quasi-isomorphism, i.e. additive bijectivity on homology.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace BComplex

open TensorProduct Function

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}

private lemma bij_tensor {M N M' N' : Type}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module S M'] [Module S N']
    {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'}
    (hf : IsBC f) (hg : Bijective g) : Bijective (TensorProduct.map f g) := by
  let : Module R N' := Module.compHom _ σ
  let g' : N →ₗ[R] N' := { g with map_smul' := map_smulₛₗ g }
  obtain ⟨e, he⟩ := hf.cancelTensor N' (fun _ _ => rfl)
  let d := TensorProduct.congr (LinearEquiv.ofBijective g' hg) (LinearEquiv.refl R M)
  suffices h : ⇑(TensorProduct.map f g) = (TensorProduct.comm S _ _) ∘ e ∘ d ∘
      (TensorProduct.comm R _ _) by
    rw [h]
    exact (TensorProduct.comm S _ _).bijective.comp (e.bijective.comp
      (d.bijective.comp (TensorProduct.comm R _ _).bijective))
  ext z
  simp only [Function.comp_apply]
  induction z with
  | add => simp [*]
  | tmul x y =>
    have hd : d (y ⊗ₜ x) = g y ⊗ₜ x := TensorProduct.congr_tmul ..
    rw [map_tmul, comm_tmul, hd, he, comm_tmul]

variable {P P' : BComplex R} {Q Q' : BComplex S}

lemma qi_bijective {f : Map σ P Q} (h : Bijective f.m) : f.QI := by
  intro n
  constructor
  · intro a b e
    obtain ⟨x, hx, rfl⟩ := exists_cl a
    obtain ⟨y, hy, rfl⟩ := exists_cl b
    rw [Map.H_cl, Map.H_cl, cl_eq] at e
    obtain ⟨z, hz⟩ := e
    obtain ⟨z, rfl⟩ := h.2 z
    exact cl_eq.mpr ⟨z, h.1 (by rw [← f.d_m, map_sub]; exact hz)⟩
  · intro a
    obtain ⟨x, hx, rfl⟩ := exists_cl a
    obtain ⟨x, rfl⟩ := h.2 x
    have : P.Cy n x := ⟨h.1 (by rw [← f.p_m, hx.deg.eq]),
      h.1 (by rw [← f.d_m, hx.d, map_zero])⟩
    exact ⟨cl x this, rfl⟩

lemma Map.IsCart.qi_tensor {f : Map σ P Q} (hf : f.IsCart)
    (g : Map σ P' Q') (hg : Bijective g.m) : (f.tensor g).QI := by
  obtain ⟨Z, i, j, h, k, e⟩ := hf
  have v : (i.tensor g).QI := qi_bijective (bij_tensor h hg)
  have w := (k.tensor (isEqv_id Q')).qi.comp v
  rw [tensor_comp] at w
  exact w.congr (e.tensor₁ g)

end BComplex
end OAI.NumberTheory.Langlands.AG
