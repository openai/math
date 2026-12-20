module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Basic

/-!
# Diagram morphisms: basic algebra and exactness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {Q : Shape} {C : Stage} {D E F G : Rep Q C}

@[simp] lemma id_app (D : Rep Q C) (i) : D.id.app i = (D.obj i).id := rfl

namespace Hom

lemma ext_app {φ ψ : D ⟶ᵣ E} (h : ∀ i, φ.app i = ψ.app i) : φ = ψ :=
  Hom.ext (funext h)

instance : Zero (D ⟶ᵣ E) :=
  ⟨⟨fun _ => 0, by intros; ext; simp⟩⟩

instance : Add (D ⟶ᵣ E) :=
  ⟨fun φ ψ => ⟨fun i => φ.app i + ψ.app i, by intros; ext; simp [naturality_apply]⟩⟩

instance : Neg (D ⟶ᵣ E) :=
  ⟨fun φ => ⟨fun i => -φ.app i, by intros; ext; simp [naturality_apply]⟩⟩

instance : Sub (D ⟶ᵣ E) :=
  ⟨fun φ ψ => ⟨fun i => φ.app i - ψ.app i, by intros; ext; simp [naturality_apply]⟩⟩

instance : AddCommGroup (D ⟶ᵣ E) where
  add_assoc f g h := ext_app fun i => add_assoc (f.app i) (g.app i) (h.app i)
  zero_add f := ext_app fun i => zero_add (f.app i)
  add_zero f := ext_app fun i => add_zero (f.app i)
  add_comm f g := ext_app fun i => add_comm (f.app i) (g.app i)
  neg_add_cancel f := ext_app fun i => neg_add_cancel (f.app i)
  sub_eq_add_neg f g := ext_app fun i => sub_eq_add_neg (f.app i) (g.app i)
  nsmul := nsmulRec
  zsmul := zsmulRec

def appAdd (D E : Rep Q C) (i) : (D ⟶ᵣ E) →+ (D.obj i ⟶ₒ E.obj i) :=
  ⟨⟨fun φ => φ.app i, rfl⟩, fun _ _ => rfl⟩

variable {ι : Type*}

@[simp] lemma zero_app (i) : (0 : D ⟶ᵣ E).app i = 0 := rfl
@[simp] lemma add_app (φ ψ : D ⟶ᵣ E) (i) : (φ + ψ).app i = φ.app i + ψ.app i := rfl
@[simp] lemma neg_app (φ : D ⟶ᵣ E) (i) : (-φ).app i = -φ.app i := rfl
@[simp] lemma sub_app (φ ψ : D ⟶ᵣ E) (i) : (φ - ψ).app i = φ.app i - ψ.app i := rfl

@[simp] lemma nsmul_app (n : ℕ) (φ : D ⟶ᵣ E) (i) : (n • φ).app i = n • φ.app i :=
  map_nsmul (appAdd D E i) n φ

@[simp] lemma zsmul_app (n : ℤ) (φ : D ⟶ᵣ E) (i) : (n • φ).app i = n • φ.app i :=
  map_zsmul (appAdd D E i) n φ

@[simp] lemma sum_app (s : Finset ι) (φ : ι → D ⟶ᵣ E) (i) :
    (∑ j ∈ s, φ j).app i = ∑ j ∈ s, (φ j).app i :=
  map_sum (appAdd D E i) φ s

@[simp] lemma comp_id (φ : D ⟶ᵣ E) : φ.comp D.id = φ := rfl
@[simp] lemma id_comp (φ : D ⟶ᵣ E) : E.id.comp φ = φ := rfl

lemma assoc (η : F ⟶ᵣ G) (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) :
    (η.comp ψ).comp φ = η.comp (ψ.comp φ) := rfl

@[simp] lemma comp_app (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) (i) :
    (ψ.comp φ).app i = (ψ.app i).comp (φ.app i) := rfl

@[simp] lemma zero_comp (φ : D ⟶ᵣ E) : (0 : E ⟶ᵣ F).comp φ = 0 := rfl

@[simp] lemma comp_zero (ψ : E ⟶ᵣ F) : ψ.comp (0 : D ⟶ᵣ E) = 0 := by ext; simp

lemma add_comp (ψ ψ' : E ⟶ᵣ F) (φ : D ⟶ᵣ E) :
    (ψ + ψ').comp φ = ψ.comp φ + ψ'.comp φ := rfl

lemma comp_add (ψ : E ⟶ᵣ F) (φ φ' : D ⟶ᵣ E) :
    ψ.comp (φ + φ') = ψ.comp φ + ψ.comp φ' := by ext; simp

lemma sub_comp (ψ ψ' : E ⟶ᵣ F) (φ : D ⟶ᵣ E) :
    (ψ - ψ').comp φ = ψ.comp φ - ψ'.comp φ := rfl

lemma comp_sub (ψ : E ⟶ᵣ F) (φ φ' : D ⟶ᵣ E) :
    ψ.comp (φ - φ') = ψ.comp φ - ψ.comp φ' := by ext; simp

@[simp] lemma neg_comp (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) :
    (-ψ).comp φ = -ψ.comp φ := rfl

@[simp] lemma comp_neg (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) :
    ψ.comp (-φ) = -ψ.comp φ := by ext; simp

lemma sum_comp (s : Finset ι) (ψ : ι → E ⟶ᵣ F) (φ : D ⟶ᵣ E) :
    (∑ i ∈ s, ψ i).comp φ = ∑ i ∈ s, (ψ i).comp φ := by ext; simp

lemma comp_sum (ψ : E ⟶ᵣ F) (s : Finset ι) (φ : ι → D ⟶ᵣ E) :
    ψ.comp (∑ i ∈ s, φ i) = ∑ i ∈ s, ψ.comp (φ i) := by ext; simp

variable {φ : D ⟶ᵣ E} {ψ : E ⟶ᵣ F}

lemma Injective.comp (hψ : ψ.Injective) (hφ : φ.Injective) :
    (ψ.comp φ).Injective := fun i => (hψ i).comp (hφ i)

lemma Injective.of_comp (h : (ψ.comp φ).Injective) : φ.Injective :=
  fun i => Function.Injective.of_comp (f := ψ.app i) (h i)

lemma Injective.cancel (h : ψ.Injective) {φ' : D ⟶ᵣ E}
    (e : ψ.comp φ = ψ.comp φ') : φ = φ' := by
  ext i x
  apply h
  change (ψ.comp φ).app i x = _
  rw [e]; rfl

lemma Surjective.comp (hψ : ψ.Surjective) (hφ : φ.Surjective) :
    (ψ.comp φ).Surjective := fun i => (hψ i).comp (hφ i)

lemma Surjective.of_comp (h : (ψ.comp φ).Surjective) : ψ.Surjective :=
  fun i => Function.Surjective.of_comp (g := φ.app i) (h i)

lemma Surjective.cancel (h : φ.Surjective) {ψ' : E ⟶ᵣ F}
    (e : ψ.comp φ = ψ'.comp φ) : ψ = ψ' := by
  ext i y
  obtain ⟨x, rfl⟩ := h i y
  change (ψ.comp φ).app i x = _
  rw [e]; rfl

lemma Exact.comp_zero (h : φ.Exact ψ) : ψ.comp φ = 0 := by
  ext i x
  change φ.app i x ∈ (ψ.app i).ker
  rw [← h i]
  exact Obj.Hom.mem_range.mpr ⟨x, rfl⟩

lemma LExact.left (h : φ.LExact ψ) : φ.Injective := fun i => (h i).1
lemma LExact.right (h : φ.LExact ψ) : φ.Exact ψ := fun i => (h i).2
lemma RExact.left (h : φ.RExact ψ) : φ.Exact ψ := fun i => (h i).1
lemma RExact.right (h : φ.RExact ψ) : ψ.Surjective := fun i => (h i).2
lemma Short.lexact (h : φ.Short ψ) : φ.LExact ψ := fun i => ⟨(h i).1, (h i).2.1⟩
lemma Short.rexact (h : φ.Short ψ) : φ.RExact ψ := fun i => (h i).2

end Hom

namespace Iso

variable (e : D ≅ᵣ E)

lemma bijective : e.hom.Bijective := fun i => (e.app i).bijective
lemma injective : e.hom.Injective := fun i => (e.app i).injective
lemma surjective : e.hom.Surjective := fun i => (e.app i).surjective

@[simp] lemma hom_app (i) : e.hom.app i = (e.app i).hom := rfl
@[simp] lemma symm_app (i) : e.symm.app i = (e.app i).symm := rfl
@[simp] lemma refl_app (i) : (refl D).app i = .refl _ := rfl
@[simp] lemma trans_app (f : E ≅ᵣ F) (i) : (e.trans f).app i = (e.app i).trans (f.app i) := rfl

lemma refl_hom : (refl D).hom = D.id := rfl
lemma trans_hom (f : E ≅ᵣ F) : (e.trans f).hom = f.hom.comp e.hom := rfl

@[simp] lemma symm_hom_comp : e.symm.hom.comp e.hom = D.id := by
  ext; simp [Obj.Iso.hom_apply]
@[simp] lemma hom_symm_comp : e.hom.comp e.symm.hom = E.id := by
  ext; simp [Obj.Iso.hom_apply]

end Iso
end OAI.NumberTheory.BSD.C05.Rep
