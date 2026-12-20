module

public import OAI.NumberTheory.BSD.AG.Nary.IsPerm
public import OAI.NumberTheory.BSD.AG.Marks.HomBridge

/-!
# The marker of a product of maps

For external products: the marker of a pure tensor is a product.
For lines pulled back from smaller scopes, this uses resizing.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)
open VB

variable [EncodeAPI] {E : Geo} {t : Bool} {J : Scope}

section Nary

variable {ι : Type} [Fintype ι] {I : ι → Scope}
variable {L L' : ∀ i, Line (stage E Kalg t (I i))}
  {M M' : Line (stage E Kalg t J)}

theorem encodeHom_parts (h : ∀ i, I i ⊆ J)
    (eq : M = ∑ i, (L i).pull (stage.resize E Kalg t J (I i)))
    (eq' : M' = ∑ i, (L' i).pull (stage.resize E Kalg t J (I i)))
    (f : ∀ i, (L i).vb ⟶ᵥ (L' i).vb) (g : M.vb ⟶ᵥ M'.vb)
    (heq : g.mat () () = ∏ i, ((f i).pull (stage.resize E Kalg t J (I i))).mat () ()) :
    encodeHom M M' g = ∏ i, encodeHom (L i) (L' i) (f i) :=
  (encodeHom_prod eq eq' (fun i => (f i).pull (stage.resize E Kalg t J (I i))) g heq).trans
    (Finset.prod_congr rfl fun i _ => encodeHom_resize (h i) (f i))

theorem decodeHom_parts (h : ∀ i, I i ⊆ J)
    (eq : M = ∑ i, (L i).pull (stage.resize E Kalg t J (I i)))
    (eq' : M' = ∑ i, (L' i).pull (stage.resize E Kalg t J (I i)))
    (f : ∀ i, (L i).vb ⟶ᵥ (L' i).vb)
    (e : FramePerm M.vb (VB.prodTensor fun i => (L i).vb.pull (stage.resize E Kalg t J (I i))))
    (e' : FramePerm M'.vb (VB.prodTensor fun i => (L' i).vb.pull (stage.resize E Kalg t J (I i)))) :
    e'.iso.hom.comp (decodeHom M M' (∏ i, encodeHom (L i) (L' i) (f i))) =
      (VB.Hom.prodTensor fun i => (f i).pull (stage.resize E Kalg t J (I i))).comp e.iso.hom := by
  let u := (VB.Hom.prodTensor fun i => (f i).pull (stage.resize E Kalg t J (I i)))
  have hd : decodeHom M M' (∏ i, encodeHom (L i) (L' i) (f i)) =
      e'.iso.inv.comp (u.comp e.iso.hom) := by
    refine decodeHom_eq_of_encodeHom_eq (encodeHom_parts h eq eq' f _ ?_)
    exact (e.symm.conjugate_mat e'.symm u () ()).trans (by
      unfold u
      rw [Hom.prodTensor_mat]
      rfl)
  rw [hd, ← Hom.assoc, Iso.hom_inv, VB.Hom.id_comp]

end Nary

section Binary

variable {I₁ : Scope} {I₂ : Scope}
variable {L₁ L₁' : Line (stage E Kalg t I₁)} {L₂ L₂' : Line (stage E Kalg t I₂)}
  {M M' : Line (stage E Kalg t J)}

theorem encodeHom_parts₂ (h₁ : I₁ ⊆ J) (h₂ : I₂ ⊆ J)
    (eq : M = L₁.pull (stage.resize E Kalg t J I₁) + L₂.pull (stage.resize E Kalg t J I₂))
    (eq' : M' = L₁'.pull (stage.resize E Kalg t J I₁) + L₂'.pull (stage.resize E Kalg t J I₂))
    (f₁ : L₁.vb ⟶ᵥ L₁'.vb) (f₂ : L₂.vb ⟶ᵥ L₂'.vb) (g : M.vb ⟶ᵥ M'.vb)
    (heq : g.mat () () = (f₁.pull (stage.resize E Kalg t J I₁)).mat () () *
      (f₂.pull (stage.resize E Kalg t J I₂)).mat () ()) :
    encodeHom M M' g = encodeHom L₁ L₁' f₁ * encodeHom L₂ L₂' f₂ := by
  erw [← encodeHom_resize h₁ f₁, ← encodeHom_resize h₂ f₂,
    encodeHom_apply, encodeHom_apply, encodeHom_apply, ← encode_mul, heq, eq', eq,
    add_sub_add_comm]
  rfl

theorem decodeHom_parts₂ (h₁ : I₁ ⊆ J) (h₂ : I₂ ⊆ J)
    (eq : M = L₁.pull (stage.resize E Kalg t J I₁) + L₂.pull (stage.resize E Kalg t J I₂))
    (eq' : M' = L₁'.pull (stage.resize E Kalg t J I₁) + L₂'.pull (stage.resize E Kalg t J I₂))
    (f₁ : L₁.vb ⟶ᵥ L₁'.vb) (f₂ : L₂.vb ⟶ᵥ L₂'.vb)
    (e : FramePerm M.vb
      ((L₁.vb.pull (stage.resize E Kalg t J I₁)).tensor (L₂.vb.pull (stage.resize E Kalg t J I₂))))
    (e' : FramePerm M'.vb
      ((L₁'.vb.pull (stage.resize E Kalg t J I₁)).tensor (L₂'.vb.pull (stage.resize E Kalg t J I₂)))) :
    e'.iso.hom.comp (decodeHom M M' (encodeHom L₁ L₁' f₁ * encodeHom L₂ L₂' f₂)) =
      ((f₁.pull (stage.resize E Kalg t J I₁)).tensor (f₂.pull (stage.resize E Kalg t J I₂))).comp e.iso.hom := by
  let u := ((f₁.pull (stage.resize E Kalg t J I₁)).tensor (f₂.pull (stage.resize E Kalg t J I₂)))
  have hd : decodeHom M M' (encodeHom L₁ L₁' f₁ * encodeHom L₂ L₂' f₂) =
      e'.iso.inv.comp (u.comp e.iso.hom) := by
    refine decodeHom_eq_of_encodeHom_eq (encodeHom_parts₂ h₁ h₂ eq eq' f₁ f₂ _ ?_)
    exact (e.symm.conjugate_mat e'.symm u () ()).trans (by
      unfold u
      rw [Hom.tensor_mat]
      rfl)
  rw [hd, ← Hom.assoc, Iso.hom_inv, VB.Hom.id_comp]

end Binary
end OAI.NumberTheory.BSD.AG
