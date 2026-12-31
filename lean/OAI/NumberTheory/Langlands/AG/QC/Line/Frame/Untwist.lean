module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Untwisting with a frame

For `e : L.Frame x`, `e.untwist` removes a right tensor factor `L.sheaf`
at the point `x`. Its inverse is `fun m => m ⊗ₜ e.vec`. We provide an
eliminator to reduce to this form. The bundled equivalence is
`e.untwistL M`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line.Frame

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k}
  {L L' : Line X} {M N : QC X} {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

/-- Remove the line factor. -/
def untwistL (e : L.Frame x) (M : QC X) :
    (M.tensor L.sheaf).obj x ≃ₗ[A] M.obj x :=
  TensorProduct.congr (LinearEquiv.refl A _) e.coeffL ≪≫ₗ TensorProduct.rid A _

/-- Remove the line factor. -/
def untwist (e : L.Frame x) (z : (M.tensor L.sheaf).obj x) : M.obj x :=
  e.untwistL M z

variable (e : L.Frame x)

@[simp↓] lemma untwistL_apply (z : (M.tensor L.sheaf).obj x) :
    e.untwistL M z = e.untwist z := rfl

@[simp↓] lemma untwistL_symm_apply (m : M.obj x) :
    (e.untwistL M).symm m = m ⊗ₜ e.vec := rfl

lemma untwist_injective : Function.Injective (e.untwist (M := M)) := (e.untwistL M).injective

@[simp] lemma untwist_tmul (m : M.obj x) (l : L.sheaf.obj x) :
    e.untwist (M := M) (m ⊗ₜ l) = e.coeff l • m := rfl

section
variable (z w : (M.tensor L.sheaf).obj x)

@[simp] lemma untwist_add : e.untwist (z + w) = e.untwist z + e.untwist w :=
  map_add (e.untwistL M) ..

@[simp] lemma untwist_zero : e.untwist (M := M) 0 = 0 :=
  map_zero (e.untwistL M)

@[simp] lemma untwist_smul (a : A) : e.untwist (a • z) = a • e.untwist z :=
  map_smul (e.untwistL M) ..

@[simp] lemma untwist_neg : e.untwist (-z) = -e.untwist z :=
  map_neg (e.untwistL M) _

@[simp] lemma untwist_sub : e.untwist (z - w) = e.untwist z - e.untwist w :=
  map_sub (e.untwistL M) ..

@[simp] lemma untwist_tmul_vec : e.untwist z ⊗ₜ e.vec = z :=
  (e.untwistL M).symm_apply_apply z

end

@[elab_as_elim]
lemma untwist_induction {p : (M.tensor L.sheaf).obj x → Prop}
    (z : (M.tensor L.sheaf).obj x) (tmul : ∀ m, p (m ⊗ₜ e.vec)) : p z :=
  e.untwist_tmul_vec z ▸ tmul (e.untwist z)

@[simp] lemma untwist_map (φ : A ⟶ B) (h : X.map φ x = y)
    (z : (M.tensor L.sheaf).obj x) :
    (e.map φ h).untwist ((M.tensor L.sheaf).map φ h z) = M.map φ h (e.untwist z) := by
  induction z using e.untwist_induction
  simp

lemma untwist_pull {K : Line Y} {Q : QC Y} (f : X ⟶ Y) (e : K.Frame (f.app x))
    (z : (Q.tensor K.sheaf).obj (f.app x)) :
    (e.pull f).untwist (M := (QC.pull f).obj Q) z = e.untwist z := rfl

@[simp] lemma untwist_scale (a : Aˣ) (z : (M.tensor L.sheaf).obj x) :
    (e.scale a).untwist z = (↑a⁻¹ : A) • e.untwist z := by
  induction z using e.untwist_induction
  simp

lemma untwist_tensorHom (d : L'.Frame x) (f : M ⟶ N) (g : L.sheaf ⟶ L'.sheaf)
    (z : (M.tensor L.sheaf).obj x) :
    d.untwist ((tensorHom f g).app x z) =
      d.coeff (g.app x e.vec) • f.app x (e.untwist z) := by
  induction z using e.untwist_induction
  simp

@[simp] lemma untwist_tensorHom_id (f : M ⟶ N) (z : (M.tensor L.sheaf).obj x) :
    e.untwist ((tensorHom f (𝟙 _)).app x z) = f.app x (e.untwist z) := by
  rw [e.untwist_tensorHom]
  simp

lemma untwist_mul (d : L'.Frame x)
    (z : ((M.tensor L.sheaf).tensor L'.sheaf).obj x) :
    (e.mul d).untwist (M := M)
      ((tensorAssoc _ _ _).hom.app x z) = e.untwist (d.untwist z) := by
  induction z using d.untwist_induction with
  | tmul z =>
    induction z using e.untwist_induction
    rw [tensorAssoc_hom_tmul, untwist_tmul]
    simp

lemma untwist_one (z : (M.tensor (unit X)).obj x) :
    (one x).untwist (M := M) z = (tensorRid M).hom.app x z := by
  induction z using tensor_induction with
  | zero => simp
  | add _ _ ha hb => rw [untwist_add, Hom.app_add, ha, hb]
  | tmul => rfl

lemma coeff_untwist (d : L'.Frame x)
    (z : (L.sheaf.tensor L'.sheaf).obj x) :
    e.coeff (d.untwist z) = (e.mul d).coeff z := by
  induction z using d.untwist_induction
  simp

end QC.Line.Frame

end OAI.NumberTheory.Langlands.AG
