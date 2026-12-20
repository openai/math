module
public import OAI.NumberTheory.BSD.Cat.Seed
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite splittings in additive seeds

A biproduct of a finite family, when it exists, is preserved by additive
functors, in particular by realizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed
variable {ι : Type*} (S : AddSeed) {X Y Z : S.Obj}

theorem sum_comp (s : Finset ι) (g : ι → (Y ⟶ₚ Z)) (f : X ⟶ₚ Y) :
    (∑ i ∈ s, g i) ∘ₚ f = ∑ i ∈ s, g i ∘ₚ f :=
  map_sum (S.precompHom f) g s

theorem comp_sum (g : Y ⟶ₚ Z) (s : Finset ι) (f : ι → (X ⟶ₚ Y)) :
    g ∘ₚ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₚ f i :=
  map_sum (S.compHom g) f s

variable {S} {T : AddSeed} {C : Stage}

theorem AddFun.map_sum (F : S.AddFun T) (s : Finset ι) (f : ι → (X ⟶ₚ Y)) :
    F.map (∑ i ∈ s, f i) = ∑ i ∈ s, F.map (f i) :=
  _root_.map_sum F.mapHom f s

theorem Model.map_sum (F : S.Model C) (s : Finset ι) (f : ι → (X ⟶ₚ Y)) :
    F.map (∑ i ∈ s, f i) = ∑ i ∈ s, F.map (f i) :=
  _root_.map_sum F.mapHom f s


/-- The legs of a decomposition of `X` as a biproduct of the family `A`. -/
structure Biproduct (S : AddSeed) (X : S.Obj) [Fintype ι] (A : ι → S.Obj) where
  proj (i) : X ⟶ₚ A i
  incl (i) : A i ⟶ₚ X
  diag (i) : proj i ∘ₚ incl i = S.id _
  off {i j} : i ≠ j → proj i ∘ₚ incl j = 0
  total : ∑ i, incl i ∘ₚ proj i = S.id X

namespace Biproduct

variable [Fintype ι] {A B : ι → S.Obj} (b : S.Biproduct X A)

attribute [simp] diag total

def map (F : S.AddFun T) : T.Biproduct (F.obj X) (fun i => F.obj (A i)) where
  proj i := F.map (b.proj i)
  incl i := F.map (b.incl i)
  diag i := by rw [← F.map_comp, diag, F.map_id]
  off h := by rw [← F.map_comp, off _ h, F.map_zero]
  total := by simp only [← F.map_comp, ← F.map_sum, total, F.map_id]

theorem map_proj (F : S.AddFun T) (i) : (b.map F).proj i = F.map (b.proj i) := rfl
theorem map_incl (F : S.AddFun T) (i) : (b.map F).incl i = F.map (b.incl i) := rfl

theorem proj_ext {f g : Y ⟶ₚ X} (h : ∀ i, b.proj i ∘ₚ f = b.proj i ∘ₚ g) : f = g := by
  rw [← S.id_comp f, ← S.id_comp g, ← b.total]
  simp only [sum_comp, S.assoc, h]


theorem incl_ext {f g : X ⟶ₚ Y} (h : ∀ i, f ∘ₚ b.incl i = g ∘ₚ b.incl i) : f = g := by
  rw [← S.comp_id f, ← S.comp_id g, ← b.total]
  simp only [comp_sum, ← S.assoc, h]

def lift (f : ∀ i, Y ⟶ₚ A i) : Y ⟶ₚ X :=
  ∑ i, b.incl i ∘ₚ f i

@[simp] theorem proj_lift (f : ∀ i, Y ⟶ₚ A i) (i) : b.proj i ∘ₚ b.lift f = f i := by
  simp only [lift, comp_sum, ← S.assoc]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [diag, id_comp]
  · intro j _ h; rw [b.off h.symm, zero_comp]

def desc (f : ∀ i, A i ⟶ₚ Y) : X ⟶ₚ Y :=
  ∑ i, f i ∘ₚ b.proj i

@[simp] theorem desc_incl (f : ∀ i, A i ⟶ₚ Y) (i) : b.desc f ∘ₚ b.incl i = f i := by
  simp only [desc, sum_comp, S.assoc]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [diag, comp_id]
  · intro j _ h; rw [b.off h, comp_zero]

def mapHom (b' : S.Biproduct Y B) (f : ∀ i, A i ⟶ₚ B i) : X ⟶ₚ Y :=
  b'.lift (fun i => f i ∘ₚ b.proj i)


@[simp] theorem proj_mapHom (b' : S.Biproduct Y B) (f : ∀ i, A i ⟶ₚ B i) (i) :
    b'.proj i ∘ₚ b.mapHom b' f = f i ∘ₚ b.proj i :=
  b'.proj_lift _ _

@[simp] theorem mapHom_incl (b' : S.Biproduct Y B) (f : ∀ i, A i ⟶ₚ B i) (i) :
    b.mapHom b' f ∘ₚ b.incl i = b'.incl i ∘ₚ f i := by
  have h : b.mapHom b' f = b.desc (fun j => b'.incl j ∘ₚ f j) := by
    simp only [mapHom, lift, desc, S.assoc]
  rw [h, desc_incl]

def mapIso (b' : S.Biproduct Y B) (e : ∀ i, A i ≅ₚ B i) : X ≅ₚ Y where
  hom := b.mapHom b' (fun i => (e i).hom)
  inv := b'.mapHom b (fun i => (e i).inv)
  hom_inv := b'.proj_ext fun i => by
    rw [← S.assoc, proj_mapHom, S.assoc, proj_mapHom, Iso.hom_inv_comp, comp_id]
  inv_hom := b.proj_ext fun i => by
    rw [← S.assoc, proj_mapHom, S.assoc, proj_mapHom, Iso.inv_hom_comp, comp_id]


/-- Change the summands by isomorphism. -/
def via (e : ∀ i, A i ≅ₚ B i) : S.Biproduct X B where
  proj i := (e i).hom ∘ₚ b.proj i
  incl i := b.incl i ∘ₚ (e i).inv
  diag i := by rw [S.assoc, ← S.assoc (b.proj _), diag, id_comp, Iso.hom_inv]
  off h := by rw [S.assoc, ← S.assoc (b.proj _), off _ h, zero_comp, comp_zero]
  total := by simp [S.assoc]

/-- Singleton. -/
def one (e : X ≅ₚ Y) : S.Biproduct X (fun _ : Unit => Y) where
  proj _ := e.hom
  incl _ := e.inv
  diag _ := e.hom_inv
  off h := (h rfl).elim
  total := by simp

/-- Flatten a two-level biproduct. -/
def flatten {κ : Type*} [Fintype κ] {B : ι → κ → S.Obj}
    (c : ∀ i, S.Biproduct (A i) (B i)) :
    S.Biproduct X (fun ij : ι × κ => B ij.1 ij.2) where
  proj ij := (c ij.1).proj ij.2 ∘ₚ b.proj ij.1
  incl ij := b.incl ij.1 ∘ₚ (c ij.1).incl ij.2
  diag _ := by rw [S.assoc, ← S.assoc (b.proj _), diag, id_comp, diag]
  off := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    dsimp
    rw [S.assoc, ← S.assoc (b.proj _)]
    by_cases e : i = k
    · subst k
      rw [diag, id_comp, off]
      rintro rfl; exact h rfl
    · rw [off _ e, zero_comp, comp_zero]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [S.assoc, ← comp_sum]
    simp only [← S.assoc, ← sum_comp, total, id_comp]

end Biproduct

namespace Biproduct

variable {ι : Type} [Fintype ι] {A : ι → S.Obj} (b : S.Biproduct X A) (M : S.Model C)

open Stage.Obj

theorem total_apply (x : M.obj X) :
    ∑ i, M.map (b.incl i) (M.map (b.proj i) x) = x := by
  have h := congrArg (fun f => M.map f x) b.total
  simpa only [M.map_sum, M.map_comp, M.map_id, Hom.sum_apply, Hom.comp_apply] using! h


theorem proj_sum_incl (x : ∀ i, M.obj (A i)) (i) :
    M.map (b.proj i) (∑ j, M.map (b.incl j) (x j)) = x i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Hom.comp_apply, ← M.map_comp, diag, M.map_id]
    rfl
  · intro j _ h
    rw [← Hom.comp_apply, ← M.map_comp, b.off h.symm, M.map_zero]
    rfl

/-- The canonical Stage iso to the biproduct after realization. -/
def piIso : M.obj X ≅ₒ C.pi (fun i => M.obj (A i)) where
  hom := Hom.pi fun i => M.map (b.proj i)
  bijective := by
    constructor
    · intro x y h
      have e (i) : M.map (b.proj i) x = M.map (b.proj i) y := congrFun h i
      rw [← b.total_apply M x, ← b.total_apply M y]
      simp only [e]
    · intro y
      exact ⟨_, funext (b.proj_sum_incl M y)⟩


theorem piIso_hom :
    (b.piIso M).hom = Hom.pi fun i => M.map (b.proj i) := rfl

@[simp] theorem piIso_apply (x : M.obj X) (i) :
    b.piIso M x i = M.map (b.proj i) x := rfl

theorem piIso_symm_apply (x) :
    (b.piIso M).symm x = ∑ i, M.map (b.incl i) (x i) := by
  apply (b.piIso M).injective
  rw [Stage.Obj.Iso.apply_symm_apply]
  symm
  exact funext (b.proj_sum_incl M x)

include b in
theorem vol :
    (M.obj X).vol = ∑ i, (M.obj (A i)).vol :=
  (b.piIso M).vol_eq.trans (vol_pi _)

end Biproduct
end OAI.NumberTheory.ShaFiniteness.AddSeed
