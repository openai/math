module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total

/-!
# Matrix entries of cellular complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {I : Type*} [Preorder I] (c : Cell I)
  {C : Type u} [Category.{v} C] [Preadditive C] {A : C}

lemma δ_single (X : I ⥤ C) (g : ∀ i, A ⟶ X.obj i) (i j)
    (h : ∀ k, k ≠ i → g k = 0) :
    c.δ X g j = g i ≫ c.edge X i j := by
  apply Finset.sum_eq_single
  · intro k _ hk
    rw [h k hk, zero_comp]
  · intro hi
    simp [c.edge_zero X (not_ne_iff.mp (mt c.mem_faces.mpr hi))]

open Preadditive

section Cochain

variable [c.HasCochain C] (X : I ⥤ C) {Y : I ⥤ C}

open Classical in
/-- Inclusion into cochain terms (zero unless degree matches). -/
def ι (n : ℤ) (i : I) : X.obj i ⟶ (c.cochain X).X n :=
  c.lift X n (fun j _ => if h : i = j then eqToHom (congrArg X.obj h) else 0)

@[reassoc]
lemma ι_π {n i} (h : c.deg i = n) : c.ι X n i ≫ c.π X n i = 𝟙 _ := by
  rw [ι, lift_π _ _ _ _ h, _root_.dite_eq_left rfl]
  rfl

@[reassoc]
lemma ι_π_ne (n) {i j} (h : i ≠ j) : c.ι X n i ≫ c.π X n j = 0 := by
  by_cases hj : c.deg j = n
  · rw [ι, lift_π _ _ _ _ hj, _root_.dite_eq_right h]
  rw [π_zero _ _ hj, comp_zero]

lemma ι_zero {n i} (h : c.deg i ≠ n) : c.ι X n i = 0 := by
  refine c.π_ext X (fun j hj => ?_)
  rw [zero_comp, ι_π_ne _ _ _ (by rintro rfl; exact h hj)]

@[reassoc]
lemma ι_d_π {n m i} (hi : c.deg i = n) (j) (h : n + 1 = m := by lia) :
    c.ι X n i ≫ (c.cochain X).d n m ≫ c.π X m j = c.edge X i j := by
  subst m
  rw [d_π, comp_δ, δ_single _ _ _ i _ (fun k hk => c.ι_π_ne X n hk.symm), ι_π _ _ hi, Category.id_comp]

@[reassoc]
lemma ι_cochainMap {X} (f : X ⟶ Y) (n i) :
    c.ι X n i ≫ (c.cochainMap f).f n = f.app i ≫ c.ι Y n i := by
  apply π_ext
  intro j hj
  by_cases h : i = j
  · subst i
    simp [cochainMap_π, c.ι_π _ hj, c.ι_π_assoc _ hj]
  simp [cochainMap_π, c.ι_π_ne _ _ h, c.ι_π_ne_assoc _ _ h]

instance : (c.cochainFunctor (C := C)).Additive where
  map_add {X Y} f g := by
    change c.cochainMap (f+g) = c.cochainMap f + c.cochainMap g
    ext n
    apply π_ext
    intros
    simp [add_comp, cochainMap_π, comp_add]

@[reassoc]
lemma sum_π_ι' (n) [Fintype {i // c.deg i = n}] :
    ∑ i : {i // c.deg i = n}, c.π X n i ≫ c.ι X n i = 𝟙 _ := by
  apply π_ext
  intro j hj
  rw [sum_comp, Finset.sum_eq_single (⟨j,hj⟩ : {i // c.deg i = n})]
  · simp [c.ι_π _ hj]
  · rintro ⟨i,hi⟩ _ hij
    simp [c.ι_π_ne _ _ (show i ≠ j by rintro rfl; exact hij rfl)]
  · simp

@[reassoc]
lemma sum_π_ι [Fintype I] (n) : ∑ i, c.π X n i ≫ c.ι X n i = 𝟙 _ := by
  rw [← sum_π_ι']
  exact (Fintype.sum_subtype_add_sum_subtype (fun i => c.deg i = n) _).symm.trans <| by
    exact add_eq_left.mpr (Finset.sum_eq_zero (fun i _ => by rw [π_zero _ _ i.2, zero_comp]))

lemma ι_ext {n} [Finite {i // c.deg i = n}] {f g : (c.cochain X).X n ⟶ A}
    (h : ∀ i, c.deg i = n → c.ι X n i ≫ f = c.ι X n i ≫ g) : f = g := by
  let := Fintype.ofFinite {i // c.deg i = n}
  rw [← Category.id_comp f, ← Category.id_comp g, ← sum_π_ι']
  rw [sum_comp, sum_comp]
  exact Finset.sum_congr rfl (fun i _ => by rw [Category.assoc, h _ i.2, Category.assoc])

/-- Descend out of a cochain term. -/
def desc (n) [Finite {i // c.deg i = n}] (g : ∀ i, c.deg i = n → (X.obj i ⟶ A)) :
    (c.cochain X).X n ⟶ A :=
  letI := Fintype.ofFinite {i // c.deg i = n}
  ∑ i : {i // c.deg i = n}, c.π X n i ≫ g i i.2

@[reassoc]
lemma ι_desc {n} [Finite {i // c.deg i = n}] (g : ∀ i, c.deg i = n → (X.obj i ⟶ A))
    (i) (hi : c.deg i = n) :
    c.ι X n i ≫ c.desc X n g = g i hi := by
  let := Fintype.ofFinite {i // c.deg i = n}
  rw [desc, comp_sum, Finset.sum_eq_single (⟨i,hi⟩ : {i // c.deg i = n})]
  · simp [c.ι_π_assoc _ hi]
  · rintro ⟨j,hj⟩ _ h
    simp [c.ι_π_ne_assoc _ _ (show i ≠ j by rintro rfl; exact h rfl)]
  · simp

lemma isZero_cochain_X (n) (h : ∀ i, c.deg i = n → IsZero (X.obj i)) :
    IsZero ((c.cochain X).X n) :=
  (IsZero.iff_id_eq_zero _).mpr <| c.π_ext X fun i hi => (h i hi).eq_of_tgt _ _

end Cochain

section Total

variable [HasLimitsOfShape (Discrete I) C] (X : ChDiagram I C) {Y : ChDiagram I C}

open Classical in
/-- Inclusion into total terms (zero unless degree matches). -/
def totalι (n q : ℤ) (i : I) : (X.obj i).X q ⟶ (c.total X).X n :=
  c.totalLift X n (fun r j _ =>
    if h : i = j ∧ q = r then eqToHom (by rw [h.1,h.2]) else 0)

@[reassoc]
lemma totalι_totalπ {n q i} (h : n - c.deg i = q) :
    c.totalι X n q i ≫ c.totalπ X n q i = 𝟙 _ := by
  rw [totalι, totalLift_totalπ _ _ _ _ _ h, _root_.dite_eq_left ⟨rfl,rfl⟩]
  rfl

@[reassoc]
lemma totalι_totalπ_ne' (n) {q r i j} (h : ¬ (i = j ∧ q = r)) :
    c.totalι X n q i ≫ c.totalπ X n r j = 0 := by
  by_cases hj : n - c.deg j = r
  · rw [totalι, totalLift_totalπ _ _ _ _ _ hj, _root_.dite_eq_right h]
  rw [totalπ_zero _ _ hj, comp_zero]

@[reassoc]
lemma totalι_totalπ_ne (n q r) {i j} (h : i ≠ j) :
    c.totalι X n q i ≫ c.totalπ X n r j = 0 :=
  c.totalι_totalπ_ne' X n (fun a => h a.1)

lemma totalι_zero {n q i} (h : n - c.deg i ≠ q) : c.totalι X n q i = 0 := by
  refine c.totalπ_ext X (fun r j hj => ?_)
  rw [zero_comp, totalι_totalπ_ne' _ _ _ (by rintro ⟨rfl,rfl⟩; exact h hj)]

set_option backward.isDefEq.respectTransparency false
omit [HasLimitsOfShape (Discrete I) C] in
lemma edge_eval (i j) (q) :
    c.edge (X ⋙ HomologicalComplex.eval C _ q) i j = (c.edge X i j).f q := by
  unfold edge
  split <;> simp

lemma totalι_d_totalπ_aux {n m} (q r i j) (h : n + 1 = m) :
    c.totalι X n q i ≫ (c.total X).d n m ≫ c.totalπ X m r j =
      c.totalι X n q i ≫ c.totalπ X n r i ≫ (c.edge X i j).f r +
      ((c.deg j).negOnePow : ℤ) •
        (c.totalι X n q i ≫ c.totalπ X n (r-1) j ≫ (X.obj j).d (r-1) r) := by
  subst m
  rw [d_totalπ, comp_Δ, Δ, δRow, δ_single _ _ _ i _
    (fun k hk => c.totalι_totalπ_ne X n q r hk.symm), edge_eval]
  simp only [Category.assoc]

@[reassoc]
lemma totalι_d_totalπ_horiz {n m q i} (hi : n - c.deg i = q) (j)
    (h : n + 1 = m := by lia) :
    c.totalι X n q i ≫ (c.total X).d n m ≫ c.totalπ X m q j = (c.edge X i j).f q := by
  rw [totalι_d_totalπ_aux _ _ _ _ _ _ h, totalι_totalπ_assoc _ _ hi,
    totalι_totalπ_ne'_assoc _ _ _ (by omega)]
  simp

@[reassoc]
lemma totalι_d_totalπ_vert {n m q i} (hi : n - c.deg i = q) (r)
    (h : n + 1 = m := by lia) :
    c.totalι X n q i ≫ (c.total X).d n m ≫ c.totalπ X m r i =
      ((c.deg i).negOnePow : ℤ) • (X.obj i).d q r := by
  by_cases e : q + 1 = r
  · subst r
    rw [totalι_d_totalπ_aux _ _ _ _ _ _ h,
      totalι_totalπ_ne'_assoc _ _ _ (by omega), add_sub_cancel_right,
      totalι_totalπ_assoc _ _ hi]
    simp
  rw [totalπ_zero _ _ (by omega), comp_zero, comp_zero, (X.obj i).shape q r e, smul_zero]

@[reassoc]
lemma totalι_d_totalπ_other (n m) {q r i j} (h₁ : i ≠ j) (h₂ : q ≠ r)
    (h : n + 1 = m := by lia) :
    c.totalι X n q i ≫ (c.total X).d n m ≫ c.totalπ X m r j = 0 := by
  rw [totalι_d_totalπ_aux _ _ _ _ _ _ h,
    totalι_totalπ_ne'_assoc _ _ _ (by omega), totalι_totalπ_ne_assoc _ _ _ _ _ h₁]
  simp

@[reassoc]
lemma totalι_totalMap {X} (f : X ⟶ Y) (n q i) :
    c.totalι X n q i ≫ (c.totalMap f).f n = (f.app i).f q ≫ c.totalι Y n q i := by
  apply totalπ_ext
  intro r j hj
  by_cases h : i = j ∧ q = r
  · obtain ⟨rfl,rfl⟩ := h
    simp [totalMap_totalπ, c.totalι_totalπ _ hj, c.totalι_totalπ_assoc _ hj]
  simp [totalMap_totalπ, c.totalι_totalπ_ne' _ _ h, c.totalι_totalπ_ne'_assoc _ _ h]

instance : (c.totalFunctor (C := C)).Additive where
  map_add {X Y} f g := by
    change c.totalMap (f+g) = c.totalMap f + c.totalMap g
    ext n
    apply totalπ_ext
    intros
    simp [add_comp, totalMap_totalπ, comp_add]

@[reassoc]
lemma sum_totalπ_totalι [Fintype I] (n) :
    ∑ i, c.totalπ X n (n - c.deg i) i ≫ c.totalι X n (n - c.deg i) i = 𝟙 _ := by
  apply totalπ_ext
  rintro _ j rfl
  rw [sum_comp, Finset.sum_eq_single j]
  · simp [c.totalι_totalπ _ rfl]
  · intro i _ hij
    simp [c.totalι_totalπ_ne _ _ _ _ hij]
  · simp

lemma totalι_ext {n} [Finite I] {f g : (c.total X).X n ⟶ A}
    (h : ∀ q i, n - c.deg i = q → c.totalι X n q i ≫ f = c.totalι X n q i ≫ g) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← Category.id_comp g, ← sum_totalπ_totalι]
  simp [sum_comp, h]

/-- Descend out of a total term. -/
def totalDesc (n) [Finite I] (g : ∀ q i, n - c.deg i = q → ((X.obj i).X q ⟶ A)) :
    (c.total X).X n ⟶ A :=
  letI := Fintype.ofFinite I
  ∑ i, c.totalπ X n (n - c.deg i) i ≫ g _ i rfl

@[reassoc]
lemma totalι_totalDesc {n} [Finite I] (g : ∀ q i, n - c.deg i = q → ((X.obj i).X q ⟶ A))
    (q i) (hi : n - c.deg i = q) :
    c.totalι X n q i ≫ c.totalDesc X n g = g q i hi := by
  let := Fintype.ofFinite I
  subst q
  rw [totalDesc, comp_sum, Finset.sum_eq_single i]
  · simp [c.totalι_totalπ_assoc _ rfl]
  · intro j _ h
    simp [c.totalι_totalπ_ne_assoc _ _ _ _ h.symm]
  · simp

lemma isZero_total_X (n)
    (h : ∀ q i, n - c.deg i = q → IsZero ((X.obj i).X q)) :
    IsZero ((c.total X).X n) :=
  (IsZero.iff_id_eq_zero _).mpr <| c.totalπ_ext X fun q i hi => (h q i hi).eq_of_tgt _ _

end Total

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
