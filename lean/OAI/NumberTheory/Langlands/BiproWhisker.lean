module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Biproduct with spectator

Basic API for biproduct objects whiskered on the right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.bipro

open scoped Ac

variable {N : Ac} [SemTensor N] {ι : Type*} [Finite ι]

def wrIso (X : ι → N) (A : N) :
    IsoA (bipro X ⊗ₒ A) (bipro fun i => X i ⊗ₒ A) :=
  (tRight A).biproIso X

section
variable (X : ι → N) (A : N) (i : ι)

@[simp] theorem wrIso_hom_proj :
    (wrIso X A).hom ≫ₐ proj _ i = proj X i ▷ₐ A :=
  (tRight A).biproIso_hom_proj X i

@[simp] theorem incl_wrIso_hom :
    incl X i ▷ₐ A ≫ₐ (wrIso X A).hom = incl (fun i => X i ⊗ₒ A) i :=
  (tRight A).incl_biproIso_hom X i

@[simp] theorem wrIso_inv_proj :
    (wrIso X A).inv ≫ₐ proj X i ▷ₐ A = proj _ i :=
  (tRight A).biproIso_inv_proj X i

@[simp] theorem incl_wrIso_inv :
    incl _ i ≫ₐ (wrIso X A).inv = incl X i ▷ₐ A :=
  (tRight A).incl_biproIso_inv X i

end

variable {X Y : ι → N} {A B Z : N}

theorem ext_out_wr {f g : Mor (bipro X ⊗ₒ A) Z}
    (h : ∀ i, incl X i ▷ₐ A ≫ₐ f = incl X i ▷ₐ A ≫ₐ g) : f = g :=
  ((tRight A).mapBipro (biproData X)).ext_out h

theorem ext_in_wr {f g : Mor Z (bipro X ⊗ₒ A)}
    (h : ∀ i, f ≫ₐ proj X i ▷ₐ A = g ≫ₐ proj X i ▷ₐ A) : f = g :=
  ((tRight A).mapBipro (biproData X)).ext_in h

def descWr (f : ∀ i, Mor (X i ⊗ₒ A) Z) :
    Mor (bipro X ⊗ₒ A) Z :=
  (wrIso ..).hom ≫ₐ desc f

def liftWr (f : ∀ i, Mor Z (X i ⊗ₒ A)) :
    Mor Z (bipro X ⊗ₒ A) :=
  lift f ≫ₐ (wrIso ..).inv

@[simp] theorem incl_descWr (f : ∀ i, Mor (X i ⊗ₒ A) Z) (i : ι) :
    incl X i ▷ₐ A ≫ₐ descWr f = f i := by
  rw [descWr, ← Mor.seq_assoc, incl_wrIso_hom, incl_desc]

@[simp] theorem liftWr_proj (f : ∀ i, Mor Z (X i ⊗ₒ A)) (i : ι) :
    liftWr f ≫ₐ proj X i ▷ₐ A = f i := by
  rw [liftWr, Mor.seq_assoc, wrIso_inv_proj, lift_proj]

def mapWr (f : ∀ i, Mor (X i ⊗ₒ A) (Y i ⊗ₒ B)) :
    Mor (bipro X ⊗ₒ A) (bipro Y ⊗ₒ B) :=
  (wrIso ..).hom ≫ₐ map f ≫ₐ (wrIso ..).inv

@[simp] theorem incl_mapWr (f : ∀ i, Mor (X i ⊗ₒ A) (Y i ⊗ₒ B)) (i : ι) :
    incl X i ▷ₐ A ≫ₐ mapWr f = f i ≫ₐ incl Y i ▷ₐ B := by
  rw [mapWr, ← Mor.seq_assoc, incl_wrIso_hom, ← Mor.seq_assoc,
    incl_map, Mor.seq_assoc, incl_wrIso_inv]

@[simp] theorem mapWr_proj (f : ∀ i, Mor (X i ⊗ₒ A) (Y i ⊗ₒ B)) (i : ι) :
    mapWr f ≫ₐ proj Y i ▷ₐ B = proj X i ▷ₐ A ≫ₐ f i := by
  rw [mapWr, Mor.seq_assoc, Mor.seq_assoc, wrIso_inv_proj, map_proj,
      ← Mor.seq_assoc, wrIso_hom_proj]

end OAI.NumberTheory.Langlands.bipro
