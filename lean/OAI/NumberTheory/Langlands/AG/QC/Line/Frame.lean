module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.IsBCTensor
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Frame calculus
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line.Frame

variable {k : Type} [CommRing k] {X Y : Space k} {A B C : CommAlgCat.{0} k}
  {L L' : Line X} {x : X A} {y : X B} {z : X C}

theorem nonempty (L : Line X) (x : X A) [IsLocalRing A] : Nonempty (L.Frame x) := by
  have h := L.isLine x
  have := h.finite
  have := h.projective
  let : Module.Free A (L.sheaf.obj x) := Module.free_of_flat_of_isLocalRing
  exact ⟨⟨LinearEquiv.ofFinrankEq _ _ (h.finrank.trans (HasRank.self A).finrank.symm)⟩⟩

/-- Frame at pulled-back line. -/
def pull {M : Line Y} (f : X ⟶ Y) (e : M.Frame (f.app x)) : (M.pull f).Frame x :=
  ⟨e.coeffL⟩

/-- Frame at extended point. -/
def map (e : L.Frame x) (φ : A ⟶ B) (h : X.map φ x = y) : L.Frame y where
  coeffL := (L.sheaf.isBC φ h).compare
    ((IsBC.ringHom (φ.hom : A →+* B)).comp (IsBC.equiv e.coeffL))

@[simp]
theorem coeff_map (e : L.Frame x) (φ : A ⟶ B) (h : X.map φ x = y)
    (m : L.sheaf.obj x) :
    (e.map φ h).coeff (L.sheaf.map φ h m) = φ (e.coeff m) :=
  (L.sheaf.isBC φ h).compare_apply
    ((IsBC.ringHom (φ.hom : A →+* B)).comp (IsBC.equiv e.coeffL)) m

@[simp]
theorem vec_map (e : L.Frame x) (φ : A ⟶ B) (h : X.map φ x = y) :
    (e.map φ h).vec = L.sheaf.map φ h e.vec :=
  (e.map φ h).coeff_injective (by simp)

theorem map_map (e : L.Frame x) (φ : A ⟶ B) (ψ : B ⟶ C)
    (h : X.map φ x = y) (g : X.map ψ y = z) :
    (e.map φ h).map ψ g = e.map (φ ≫ ψ) (by rw [X.map_comp, h, g]) :=
  ext _ _ (by simp)

theorem map_id (e : L.Frame x) : e.map (𝟙 _) (X.map_id _) = e :=
  ext _ _ (by simp)

/-- Scale the frame vector. -/
def scale (e : L.Frame x) (a : Aˣ) : L.Frame x where
  coeffL := a⁻¹ • e.coeffL

@[simp]
theorem coeff_scale (e : L.Frame x) (a : Aˣ) (m : L.sheaf.obj x) :
    (e.scale a).coeff m = (↑a⁻¹ : A) * e.coeff m := rfl

@[simp]
theorem vec_scale (e : L.Frame x) (a : Aˣ) :
    (e.scale a).vec = (a : A) • e.vec := by
  apply (e.scale a).coeff_injective
  rw [coeff_vec, coeff_scale]
  simp

theorem coeff_mul_coeff (e e' : L.Frame x) :
    e.coeff e'.vec * e'.coeff e.vec = 1 := by
  simpa only [coeff_smul, coeff_vec] using congrArg e'.coeff (e.coeff_smul_vec e'.vec)

/-- Ratio taking first frame to second. -/
def ratio (e e' : L.Frame x) : Aˣ :=
  ⟨e.coeff e'.vec, e'.coeff e.vec, coeff_mul_coeff e e', coeff_mul_coeff e' e⟩

@[simp]
theorem scale_ratio (e e' : L.Frame x) :
    e.scale (e.ratio e') = e' := by
  apply ext
  rw [vec_scale]
  exact e.coeff_smul_vec _

@[simp]
theorem ratio_scale (e : L.Frame x) (a : Aˣ) :
    e.ratio (e.scale a) = a := by
  ext
  simp [ratio]

/-- Transport frame by line isomorphism. -/
def transport (e : L.Frame x) (f : L.sheaf ≅ L'.sheaf) : L'.Frame x where
  coeffL :=
    let g : L'.sheaf.obj x ≃ₗ[A] L.sheaf.obj x :=
      { f.inv.appL x with
        invFun := f.hom.app x
        left_inv := QC.hom_inv_app _ _
        right_inv := QC.inv_hom_app _ _ }
    g.trans e.coeffL

@[simp]
theorem coeff_transport (e : L.Frame x) (f : L.sheaf ≅ L'.sheaf)
    (m : L'.sheaf.obj x) :
    (e.transport f).coeff m = e.coeff (f.inv.app x m) := rfl

@[simp]
theorem vec_transport (e : L.Frame x) (f : L.sheaf ≅ L'.sheaf) :
    (e.transport f).vec = f.hom.app x e.vec := rfl

end QC.Line.Frame

end OAI.NumberTheory.Langlands.AG
