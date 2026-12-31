module

public import OAI.NumberTheory.Langlands.DG.Cpx

/-!
# Matrix entries and sparse chain maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.cpx

open _root_.CategoryTheory Preadditive Limits
universe u v
variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {A B T : (cpx C).Obj}

/-- The entries of a chain map. -/
def ent (f : (cpx C).Z A B) : cmat A B := f.1

theorem ent_ext {f g : (cpx C).Z A B} (h : ∀ i j, ent f i j = ent g i j) : f = g :=
  Subtype.ext (funext fun i => funext (h i))

theorem chain_ent (f : (cpx C).Z A B) : ChainMap A B (ent f) :=
  (closed_iff _).mp (tw.closed f)

theorem ent_z (f : cmat A B) (h i j) : ent (z A B f h) i j = f i j := rfl

theorem ent_zcomp (f : (cpx C).Z A B) (g : (cpx C).Z B T) (i j) :
    ent ((cpx C).zcomp g f) i j = ∑ k, ent f i k ≫ ent g k j := rfl

theorem ent_zid (i) : ent ((cpx C).zid A) i i = 𝟙 _ := tw.ident_diag _ _

theorem ent_zid_zero {i j} (h : i ≠ j) : ent ((cpx C).zid A) i j = 0 := tw.ident_off _ h

theorem ent_zero (i j) : ent (0 : (cpx C).Z A B) i j = 0 := rfl

theorem ent_add (f g : (cpx C).Z A B) (i j) :
    ent (f + g) i j = ent f i j + ent g i j := rfl

theorem ent_sum {I : Type*} (s : Finset I) (f : I → (cpx C).Z A B) (i j) :
    ent (∑ k ∈ s, f k) i j = ∑ k ∈ s, ent (f k) i j :=
  map_sum (⟨⟨fun g => ent g i j, rfl⟩, fun _ _ => rfl⟩ :
    (cpx C).Z A B →+ (A.cell i ⟶ B.cell j)) f s

/-- A singleton column. -/
def col {J : Type*} (Y : J → C) {X} (j : J) (f : X ⟶ Y j) (k : J) : X ⟶ Y k := by
  classical exact if h : j = k then h ▸ f else 0

/-- A singleton row. -/
def row {J : Type*} (Y : J → C) {X} (j : J) (f : Y j ⟶ X) (k : J) : Y k ⟶ X := by
  classical exact if h : j = k then h ▸ f else 0

section
omit [Linear ℚ C]
variable {J : Type*} {Y : J → C} {X Z : C} {j k : J}

@[simp] lemma col_eq (f : X ⟶ Y j) : col Y j f j = f := dite_eq_left rfl
lemma col_ne (f : X ⟶ Y j) (h : j ≠ k) : col Y j f k = 0 := dite_eq_right h
@[simp] lemma row_eq (f : Y j ⟶ X) : row Y j f j = f := dite_eq_left rfl
lemma row_ne (f : Y j ⟶ X) (h : j ≠ k) : row Y j f k = 0 := dite_eq_right h

variable [Fintype J]

lemma col_sum (f : X ⟶ Y j) (g : ∀ k, Y k ⟶ Z) :
    ∑ k, col Y j f k ≫ g k = f ≫ g j := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), col_eq]
  intro k _ h
  rw [col_ne _ h.symm, zero_comp]

lemma row_sum (f : ∀ k, Z ⟶ Y k) (g : Y j ⟶ X) :
    ∑ k, f k ≫ row Y j g k = f j ≫ g := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), row_eq]
  intro k _ h
  rw [row_ne _ h.symm, comp_zero]

end

variable (A B) (e : A.idx ≃ B.idx) (sh : ∀ i, A.shift i = B.shift (e i))

include sh

/-- A chain map along a bijection of cells. -/
def along (f : ∀ i, A.cell i ⟶ B.cell (e i))
    (h : ∀ i j, f i ≫ B.d (e i) (e j) = A.d i j ≫ f j) : (cpx C).Z A B :=
  z _ _ (fun i => col B.cell (e i) (f i)) {
    grade i k he := col_ne _ (by rintro rfl; exact he (sh i))
    comm i k := by
      obtain ⟨j,rfl⟩ := e.surjective k
      rw [col_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), col_eq, h]
      intro k _ w
      rw [col_ne _ (e.injective.ne w), comp_zero]
  }

lemma ent_along (f h i) :
    ent (along A B e sh f h) i = col B.cell (e i) (f i) := rfl

def against (f : ∀ i, B.cell (e i) ⟶ A.cell i)
    (h : ∀ i j, f i ≫ A.d i j = B.d (e i) (e j) ≫ f j) : (cpx C).Z B A :=
  z _ _ (fun k i => row B.cell (e i) (f i) k) {
    grade k i he := row_ne _ (by rintro rfl; exact he (sh i).symm)
    comm k j := by
      obtain ⟨i,rfl⟩ := e.surjective k
      rw [row_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), row_eq, h]
      intro k _ w
      rw [row_ne _ (e.injective.ne w), zero_comp]
  }

lemma ent_against (f h k i) :
    ent (against A B e sh f h) k i = row B.cell (e i) (f i) k := rfl

/-- Isomorphism by bijection of cells. -/
def permIso (f : ∀ i, A.cell i ≅ B.cell (e i))
    (h : ∀ i j, (f i).hom ≫ B.d (e i) (e j) = A.d i j ≫ (f j).hom) : A ≅ B where
  hom := (cpx C).π (along A B e sh (fun i => (f i).hom) h)
  inv := (cpx C).π (against A B e sh (fun i => (f i).inv) (by
    intro i j
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  hom_inv_id := by
    rw [← DGCat.π_zcomp, ← DGCat.π_zid]
    congr 1
    refine ent_ext fun i j => ?_
    simp only [ent_zcomp, ent_along, col_sum, ent_against]
    obtain rfl | w := eq_or_ne j i
    · rw [row_eq, Iso.hom_inv_id, ent_zid]
    rw [row_ne _ (e.injective.ne w), comp_zero, ent_zid_zero w.symm]
  inv_hom_id := by
    rw [← DGCat.π_zcomp, ← DGCat.π_zid]
    congr 1
    refine ent_ext fun i j => ?_
    obtain ⟨i,rfl⟩ := e.surjective i
    simp only [ent_zcomp, ent_along, ent_against]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), row_eq]
    · obtain rfl | w := eq_or_ne (e i) j
      · rw [col_eq, Iso.inv_hom_id, ent_zid]
      rw [col_ne _ w, comp_zero, ent_zid_zero w]
    intro k _ w
    rw [row_ne _ (e.injective.ne w), zero_comp]

end OAI.NumberTheory.Langlands.DG.cpx
