module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cobound
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Cellular total complex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {ι : Type w} [Preorder ι] (c : Cell ι)
  {C : Type u} [Category.{v} C] [Preadditive C] [HasLimitsOfShape (Discrete ι) C]
  (X : ChDiagram ι C)

def totalTerm (n : ℤ) : C := ∏ᶜ fun i => (X.obj i).X (n - c.deg i)

/-- Projection to a cell, zero unless `n - c.deg i = q`. -/
def totalProj (n q : ℤ) (i : ι) : c.totalTerm X n ⟶ (X.obj i).X q :=
  if h : n - c.deg i = q
  then Pi.π (fun i => (X.obj i).X (n - c.deg i)) i ≫ eqToHom (congrArg (X.obj i).X h)
  else 0

def δRow {A : C} (q : ℤ) (g : ∀ i, A ⟶ (X.obj i).X q) (i : ι) : A ⟶ (X.obj i).X q :=
  c.δ (X ⋙ HomologicalComplex.eval C _ q) g i


section
omit [HasLimitsOfShape (Discrete ι) C]

variable {A : C} (g : ∀ q i, A ⟶ (X.obj i).X q)

/-- Total coboundary applied to generalized elements. -/
def Δ (q : ℤ) (i : ι) : A ⟶ (X.obj i).X q :=
  c.δRow X q (g q) i +
    (Int.negOnePow (c.deg i) : ℤ) • (g (q-1) i ≫ (X.obj i).d (q-1) q)

open Preadditive

lemma comp_δRow {B : C} (f : B ⟶ A) (q) (h : ∀ i, A ⟶ (X.obj i).X q) (j) :
    f ≫ c.δRow X q h j = c.δRow X q (fun i => f ≫ h i) j :=
  c.comp_δ (X ⋙ HomologicalComplex.eval C _ q) h f j

lemma comp_Δ {B : C} (f : B ⟶ A) (q i) :
    f ≫ c.Δ X g q i = c.Δ X (fun q i => f ≫ g q i) q i := by
  simp only [Δ, comp_add, comp_δRow, comp_zsmul, Category.assoc]

lemma δRow_d (p q) (h : ∀ i, A ⟶ (X.obj i).X p) (j) :
    c.δRow X p h j ≫ (X.obj j).d p q =
      c.δRow X q (fun i => h i ≫ (X.obj i).d p q) j := by
  let d : (X ⋙ HomologicalComplex.eval C _ p) ⟶ X ⋙ HomologicalComplex.eval C _ q :=
    { app := fun i => (X.obj i).d p q
      naturality := fun i j f => (X.map f).comm p q }
  exact c.δ_naturality h d j

lemma δRow_δRow (q) (h : ∀ i, A ⟶ (X.obj i).X q) (j) : c.δRow X q (c.δRow X q h) j = 0 :=
  c.δ_δ (X ⋙ HomologicalComplex.eval C _ q) h j

lemma δRow_add (q) (g h : ∀ i, A ⟶ (X.obj i).X q) (j) :
    c.δRow X q (fun i => g i + h i) j = c.δRow X q g j + c.δRow X q h j :=
  c.δ_add (X ⋙ HomologicalComplex.eval C _ q) g h j

lemma δRow_sign (q) (h : ∀ i, A ⟶ (X.obj i).X q) (j) :
    c.δRow X q (fun i => ((c.deg i).negOnePow : ℤ) • h i) j =
      -((c.deg j).negOnePow : ℤ) • c.δRow X q h j := by
  refine Eq.trans ?_ (c.δ_zsmul (X ⋙ HomologicalComplex.eval C _ q) h (-((c.deg j).negOnePow : ℤ)) j)
  apply c.δ_congr
  intro i hi
  have s : -((c.deg j).negOnePow : ℤ) = ((c.deg i).negOnePow : ℤ) := by
    simp [← c.step hi, Int.negOnePow_add]
  exact congrArg (· • h i) s.symm

@[simp] lemma Δ_Δ (q j) : c.Δ X (c.Δ X g) q j = 0 := by
  unfold Δ
  rw [δRow_add, δRow_δRow, δRow_sign, add_comp, zsmul_comp, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, smul_zero, add_zero, δRow_d, zero_add,
    neg_smul, neg_add_cancel]

variable {X} {Y : ChDiagram ι C} (f : X ⟶ Y)

lemma δRow_naturality (q) (h : ∀ i, A ⟶ (X.obj i).X q) (j) :
    c.δRow X q h j ≫ (f.app j).f q =
      c.δRow Y q (fun i => h i ≫ (f.app i).f q) j :=
  c.δ_naturality (X := X ⋙ HomologicalComplex.eval C _ q) h (Functor.whiskerRight f (HomologicalComplex.eval C _ q)) j

lemma Δ_naturality (q j) :
    c.Δ X g q j ≫ (f.app j).f q = c.Δ Y (fun q i => g q i ≫ (f.app i).f q) q j := by
  simp only [Δ, add_comp, δRow_naturality, zsmul_comp, Category.assoc, HomologicalComplex.Hom.comm]

end

def totalDiff (n : ℤ) : c.totalTerm X n ⟶ c.totalTerm X (n+1) :=
  Pi.lift (f := fun i => (X.obj i).X (n+1 - c.deg i))
    (fun i => c.Δ X (c.totalProj X n) (n+1 - c.deg i) i)

lemma totalProj_zero {n q i} (h : n - c.deg i ≠ q) : c.totalProj X n q i = 0 := _root_.dite_eq_right h

lemma totalProj_diag (n i) : c.totalProj X n (n - c.deg i) i =
    Pi.π (fun j => (X.obj j).X (n - c.deg j)) i := by
  simp [totalProj]

lemma totalProj_ext {A : C} {n} {f g : A ⟶ c.totalTerm X n}
    (h : ∀ q i, n - c.deg i = q → f ≫ c.totalProj X n q i = g ≫ c.totalProj X n q i) :
    f = g := by
  apply Pi.hom_ext
  intro i
  simpa only [totalProj_diag] using! h _ i rfl

lemma δRow_zero (n q i) (h : n+1 - c.deg i ≠ q) :
    c.δRow X q (c.totalProj X n q) i = 0 := by
  refine c.δ_zero (X ⋙ HomologicalComplex.eval C _ q) (c.totalProj X n q) i (fun j hj => ?_)
  exact c.totalProj_zero X (by have := c.step hj; omega)

lemma totalDiff_proj (n q i) :
    c.totalDiff X n ≫ c.totalProj X (n+1) q i = c.Δ X (c.totalProj X n) q i := by
  by_cases h : n+1 - c.deg i = q
  · subst q
    rw [totalProj_diag, totalDiff, Pi.lift_comp_π]
  · rw [totalProj_zero _ _ h, comp_zero, Δ, δRow_zero _ _ _ _ _ h,
      totalProj_zero _ _ (by omega), zero_comp, smul_zero, zero_add]

lemma totalDiff_sq (n) : c.totalDiff X n ≫ c.totalDiff X (n+1) = 0 := by
  apply totalProj_ext
  intro q i hi
  rw [Category.assoc, totalDiff_proj, zero_comp, comp_Δ]
  simp [totalDiff_proj]

/-- Total cellular cochain complex with coefficients in X. -/
def total : CochainComplex C ℤ :=
  CochainComplex.of (c.totalTerm X) (c.totalDiff X) (c.totalDiff_sq X)

/-- Projection from total, zero unless `n - c.deg i = q`. -/
def totalπ (n q : ℤ) (i : ι) : (c.total X).X n ⟶ (X.obj i).X q := c.totalProj X n q i

lemma totalπ_zero {n q i} (h : n - c.deg i ≠ q) : c.totalπ X n q i = 0 :=
  c.totalProj_zero X h

lemma totalπ_ext {A : C} {n} {f g : A ⟶ (c.total X).X n}
    (h : ∀ q i, n - c.deg i = q → f ≫ c.totalπ X n q i = g ≫ c.totalπ X n q i) :
    f = g := c.totalProj_ext X h

lemma d_totalπ (n q i) :
    (c.total X).d n (n+1) ≫ c.totalπ X (n+1) q i = c.Δ X (c.totalπ X n) q i := by
  change CochainComplex.of.d _ _ n (n+1) ≫ c.totalProj X (n+1) q i = c.Δ X (c.totalProj X n) q i
  rw [CochainComplex.of_d, totalDiff_proj]

/-- Lift into total complex terms. -/
def totalLift {A : C} (n : ℤ)
    (g : ∀ q i, n - c.deg i = q → (A ⟶ (X.obj i).X q)) : A ⟶ (c.total X).X n :=
  Pi.lift (f := fun i => (X.obj i).X (n - c.deg i)) (fun i => g _ i rfl)

@[reassoc]
lemma totalLift_totalπ {A : C} {n} (g : ∀ q i, n - c.deg i = q → (A ⟶ (X.obj i).X q))
    (q i) (hi : n - c.deg i = q) :
    c.totalLift X n g ≫ c.totalπ X n q i = g q i hi := by
  subst q
  unfold totalπ
  rw [totalProj_diag, totalLift, Pi.lift_comp_π]

variable {X} {Y : ChDiagram ι C} (f : X ⟶ Y)

def totalMapTerm (n) : (c.total X).X n ⟶ (c.total Y).X n :=
  c.totalLift Y n (fun q i _ => c.totalπ X n q i ≫ (f.app i).f q)

lemma totalMapTerm_π (n q i) :
    c.totalMapTerm f n ≫ c.totalπ Y n q i = c.totalπ X n q i ≫ (f.app i).f q := by
  by_cases h : n - c.deg i = q
  · unfold totalMapTerm; exact totalLift_totalπ _ _ _ _ _ h
  rw [totalπ_zero _ Y h, totalπ_zero _ X h, comp_zero, zero_comp]

def totalMap : c.total X ⟶ c.total Y where
  f := c.totalMapTerm f
  comm' := by
    rintro n _ rfl
    apply totalπ_ext
    intro q i hi
    rw [Category.assoc, d_totalπ, comp_Δ, Category.assoc, totalMapTerm_π,
      ← Category.assoc, d_totalπ, Δ_naturality]
    simp [totalMapTerm_π]

@[reassoc]
lemma totalMap_totalπ (n q i) :
    (c.totalMap f).f n ≫ c.totalπ Y n q i = c.totalπ X n q i ≫ (f.app i).f q :=
  c.totalMapTerm_π f n q i

/-- Total cellular cochain functor. -/
def totalFunctor : ChDiagram ι C ⥤ CochainComplex C ℤ where
  obj := c.total
  map := c.totalMap
  map_id X := by
    ext n
    apply totalπ_ext
    intros
    simp [totalMap_totalπ]
  map_comp _ _ := by
    ext n
    apply totalπ_ext
    intros
    simp [totalMap_totalπ, totalMap_totalπ_assoc]

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
