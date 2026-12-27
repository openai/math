module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Attaching to a total complex

`attach` maps from K to the total complex of X given a family of
maps `K ⟶ X i` satisfying the cellular cocycle condition in degree 0.

Two other edge maps:
* `take₀` from the total complex to a degree-zero cell with no incoming differential,
* `send₀` into the total complex from a degree-zero cell with no outgoing differential.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {I : Type w} [Preorder I] (c : Cell I)
  {C : Type u} [Category.{v} C] [Preadditive C] [HasLimitsOfShape (Discrete I) C]
  (X : ChDiagram I C)

open HomologicalComplex

lemma d_totalπ' (n m p q i) (hn : n + 1 = m := by lia) (hp : p + 1 = q := by lia) :
    (c.total X).d n m ≫ c.totalπ X m q i =
      c.δRow X q (c.totalπ X n q) i +
      ((c.deg i).negOnePow : ℤ) • (c.totalπ X n p i ≫ (X.obj i).d p q) := by
  subst m q
  rw [d_totalπ, Δ, add_sub_cancel_right]

omit [HasLimitsOfShape (Discrete I) C] in
lemma δ_eval {K : CochainComplex C ℤ} (g : ∀ i, K ⟶ X.obj i) (i q) :
    (c.δ X g i).f q = c.δRow X q (fun j => (g j).f q) i := by
  rw [δRow, δ, δ]
  change (eval C _ q).map _ = _
  rw [Functor.map_sum]
  simp [edge_eval]

section attach

variable {K : CochainComplex C ℤ} (g : ∀ i, K ⟶ X.obj i)

def attachTerm (n : ℤ) : K.X n ⟶ (c.total X).X n :=
  c.totalLift X n (fun q i _ =>
    if h : n = q then (g i).f n ≫ eqToHom (congrArg (X.obj i).X h) else 0)

lemma attachTerm_π (n i) (hi : c.deg i = 0) :
    c.attachTerm X g n ≫ c.totalπ X n n i = (g i).f n := by
  rw [attachTerm, totalLift_totalπ _ _ _ _ _ (by omega), _root_.dite_eq_left rfl,
    eqToHom_refl, Category.comp_id]

lemma attachTerm_π_zero (n q i) (h : n ≠ q) :
    c.attachTerm X g n ≫ c.totalπ X n q i = 0 := by
  by_cases hi : n - c.deg i = q
  · rw [attachTerm, totalLift_totalπ _ _ _ _ _ hi, _root_.dite_eq_right h]
  · rw [totalπ_zero _ _ hi, comp_zero]

lemma attachTerm_δ (hg : ∀ i, c.deg i = 1 → c.δ X g i = 0) (n q i)
    (hi : n + 1 - c.deg i = q) :
    c.attachTerm X g n ≫ c.δRow X q (c.totalπ X n q) i = 0 := by
  rw [comp_δRow]
  obtain rfl | hne := eq_or_ne n q
  · have h₁ : c.deg i = 1 := by omega
    rw [← zero_f K (X.obj i) n, ← hg i h₁, δ_eval]
    apply δ_congr
    intro j hj
    exact attachTerm_π _ _ _ _ _ (by have := c.step hj; omega)
  · apply δ_zero
    exact fun _ _ => attachTerm_π_zero _ _ _ _ _ _ hne

variable (hg : ∀ i, c.deg i = 1 → c.δ X g i = 0)

include hg in
/-- Attach a family of maps in degree zero. -/
def attach : K ⟶ c.total X where
  f := c.attachTerm X g
  comm' := by
    rintro n _ rfl
    apply totalπ_ext
    intro q i hi
    rw [Category.assoc, d_totalπ, Δ, Preadditive.comp_add, attachTerm_δ _ _ _ hg _ _ _ hi,
      zero_add, Preadditive.comp_zsmul, ← Category.assoc, Category.assoc (K.d ..)]
    by_cases h : n + 1 = q
    · subst h
      have h₀ : c.deg i = 0 := by omega
      rw [add_sub_cancel_right, attachTerm_π _ _ _ _ _ h₀, attachTerm_π _ _ _ _ _ h₀]
      simp [h₀, (g i).comm]
    · rw [attachTerm_π_zero _ _ _ _ _ _ h, attachTerm_π_zero _ _ _ _ _ _ (by omega)]
      simp

@[reassoc]
lemma attach_π (n i) (hi : c.deg i = 0) :
    (c.attach X g hg).f n ≫ c.totalπ X n n i = (g i).f n :=
  attachTerm_π c X g n i hi

@[reassoc]
lemma attach_π_zero (n q i) (h : n ≠ q) :
    (c.attach X g hg).f n ≫ c.totalπ X n q i = 0 :=
  attachTerm_π_zero c X g n q i h

variable {L : CochainComplex C ℤ} {Y : ChDiagram I C}
  (g' : ∀ i, L ⟶ Y.obj i) (hg' : ∀ i, c.deg i = 1 → c.δ Y g' i = 0)

lemma attach_naturality (f : X ⟶ Y) (a : K ⟶ L)
    (h : ∀ i, c.deg i = 0 → a ≫ g' i = g i ≫ f.app i) :
    a ≫ c.attach Y g' hg' = c.attach X g hg ≫ c.totalMap f := by
  ext n
  apply totalπ_ext
  intro q i hi
  rw [comp_f, comp_f, Category.assoc, Category.assoc, totalMap_totalπ]
  obtain rfl | hne := eq_or_ne n q
  · have h₀ : c.deg i = 0 := by omega
    rw [attach_π _ _ _ _ _ _ h₀, attach_π_assoc _ _ _ _ _ _ h₀, ← comp_f, ← comp_f, h i h₀]
  · rw [attach_π_zero _ _ _ _ _ _ _ hne, attach_π_zero_assoc _ _ _ _ _ _ _ hne, comp_zero, zero_comp]

end attach

section take

/-- Projection to a degree-zero cell without incoming differential. -/
def take₀ (i) (hi : c.deg i = 0) (h : ∀ j, c.inc j i = 0) :
    c.total X ⟶ X.obj i where
  f n := c.totalπ X n n i
  comm' := by
    rintro n _ rfl
    rw [d_totalπ' _ _ _ _ n _ _ rfl rfl]
    have hh : c.δRow X (n+1) (c.totalπ X n (n+1)) i = 0 := by
      apply δ_zero
      intro j hj; exact (hj (h j)).elim
    simp [hh, hi]

variable (i) (hi : c.deg i = 0) (h : ∀ j, c.inc j i = 0)

lemma take₀_f (n) : (c.take₀ X i hi h).f n = c.totalπ X n n i := rfl

variable {X} in
@[reassoc]
lemma totalMap_take₀ {Y : ChDiagram I C} (f : X ⟶ Y) :
    c.totalMap f ≫ c.take₀ Y i hi h = c.take₀ X i hi h ≫ f.app i := by
  ext
  simp [take₀_f, totalMap_totalπ]

@[reassoc]
lemma attach_take₀ {K : CochainComplex C ℤ} (g : ∀ i, K ⟶ X.obj i)
    (hg : ∀ i, c.deg i = 1 → c.δ X g i = 0) :
    c.attach X g hg ≫ c.take₀ X i hi h = g i := by
  ext
  rw [comp_f, take₀_f, attach_π _ _ _ _ _ _ hi]

end take

section send

/-- Inclusion from a degree-zero cell without outgoing differential. -/
def send₀ (i) (hi : c.deg i = 0) (h : ∀ j, c.inc i j = 0) :
    X.obj i ⟶ c.total X where
  f n := c.totalι X n n i
  comm' := by
    rintro n _ rfl
    have hn : n - c.deg i = n := by omega
    apply totalπ_ext
    intro r j hj
    rw [Category.assoc, Category.assoc]
    obtain rfl | hne := eq_or_ne i j
    · have hr : r = n+1 := by omega
      subst hr
      rw [totalι_d_totalπ_vert _ _ hn _ rfl, totalι_totalπ _ _ hj]
      simp [hi]
    · rw [totalι_totalπ_ne _ _ _ _ _ hne, comp_zero]
      obtain rfl | hr := eq_or_ne n r
      · rw [totalι_d_totalπ_horiz _ _ hn _ rfl, edge_zero _ _ (h j), zero_f]
      · exact totalι_d_totalπ_other _ _ _ _ hne hr

variable (i) (hi : c.deg i = 0) (h : ∀ j, c.inc i j = 0)

lemma send₀_f (n) : (c.send₀ X i hi h).f n = c.totalι X n n i := rfl

variable {X} in
@[reassoc]
lemma send₀_totalMap {Y : ChDiagram I C} (f : X ⟶ Y) :
    c.send₀ X i hi h ≫ c.totalMap f = f.app i ≫ c.send₀ Y i hi h := by
  ext
  simp [send₀_f, totalι_totalMap]

lemma send₀_take₀ (h' : ∀ j, c.inc j i = 0) :
    c.send₀ X i hi h ≫ c.take₀ X i hi h' = 𝟙 _ := by
  ext n
  exact totalι_totalπ _ _ (by omega : n - c.deg i = n)

end send

section unit

variable [Subsingleton I]

omit [HasLimitsOfShape (Discrete I) C] in
lemma inc_of_subsingleton (i j) : c.inc i j = 0 := by
  rw [Subsingleton.elim i j, inc_self]

variable (i) (hi : c.deg i = 0)

/-- Total complex on a singleton. -/
def unitIso : c.total X ≅ X.obj i where
  hom := c.take₀ X i hi (fun _ => c.inc_of_subsingleton ..)
  inv := c.send₀ X i hi (fun _ => c.inc_of_subsingleton ..)
  inv_hom_id := send₀_take₀ ..
  hom_inv_id := by
    ext n
    apply totalπ_ext
    intro q j hj
    obtain rfl := Subsingleton.elim i j
    have h : q = n := by omega
    subst h
    simp [take₀_f, send₀_f, totalι_totalπ _ _ hj]

lemma unitIso_hom_f (n) : (c.unitIso X i hi).hom.f n = c.totalπ X n n i := rfl
lemma unitIso_inv_f (n) : (c.unitIso X i hi).inv.f n = c.totalι X n n i := rfl

variable {X} in
@[reassoc]
lemma unitIso_naturality {Y : ChDiagram I C} (f : X ⟶ Y) :
    c.totalMap f ≫ (c.unitIso Y i hi).hom = (c.unitIso X i hi).hom ≫ f.app i :=
  c.totalMap_take₀ i hi (fun _ => c.inc_of_subsingleton ..) f

end unit
end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
