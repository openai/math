module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C]
variable {I : Type*} [AddCommGroup I] [One I] {R R' S S' : I → C}

abbrev StepBlocks (R S : I → C) := ∀ (t : Tag) (i : I), R i ⟶ S (t.dst i)

namespace StepBlocks

def a (d : StepBlocks R S) (i : I) : R i ⟶ S (i+1) := d .a i
def c (d : StepBlocks R S) (i : I) : R i ⟶ S (i+1) := d .c i
def p (d : StepBlocks R S) (i : I) : R i ⟶ S i := d .p i

end StepBlocks

/-- Step matrix from perturbation blocks. -/
def stepX (d : StepBlocks R S) (s : Sums R) (t : Sums S) (j : I) :
    (s j).pt ⟶ (t j).pt :=
  (s j).mat (t j)
    (-d.p (j-1)) 0
    ((-(d.a (j-1) + d.c (j-1))) ≫ eqToHom (congrArg S (sub_add_cancel j 1)))
    (-d.p j)

@[reassoc] lemma stepX_square (d : StepBlocks R S) (d' : StepBlocks R' S')
    (f : ∀ i, R i ⟶ R' i) (g : ∀ i, S i ⟶ S' i)
    (w : ∀ u i, f i ≫ d' u i = d u i ≫ g (u.dst i))
    (s : Sums R) (s' : Sums R') (t : Sums S) (t' : Sums S') (j : I) :
    (s j).map (s' j) (f _) (f _) ≫ stepX d' s' t' j =
    stepX d s t j ≫ (t j).map (t' j) (g _) (g _) := by
  rw [stepX, stepX, BinSum.map_mat, BinSum.mat_map]
  congr 1

  · rw [Preadditive.comp_neg, Preadditive.neg_comp]; exact congrArg Neg.neg (w .p _)
  · simp
  · have wa : f (j-1) ≫ d'.a (j-1) = d.a (j-1) ≫ g _ := w .a _
    have wc : f (j-1) ≫ d'.c (j-1) = d.c (j-1) ≫ g _ := w .c _
    have z (i k : I) (h : i = k) :
        g i ≫ eqToHom (congrArg S' h) = eqToHom (congrArg S h) ≫ g k := by subst i; simp
    rw [← Category.assoc, Preadditive.comp_neg, Preadditive.comp_add, wa, wc,
        ← Preadditive.add_comp, ← Preadditive.neg_comp, Category.assoc,
        z _ _ (sub_add_cancel _ _), Category.assoc]
  · rw [Preadditive.comp_neg, Preadditive.neg_comp]; exact congrArg Neg.neg (w .p _)

namespace Pair
variable (X : Pair C I) (s : Sums X.R)

/-- Endomorphism homotopic to identity using only perturbation blocks. -/
def shiftMap : X.complex' s ⟶ X.complex' s :=
  𝟙 _ - X.boundary X s s (fun _ => 𝟙 _)

lemma shiftMap_f (i : I) :
    (X.shiftMap s).f i = stepX (X.blocks - Blocks.basic X.R).get s s i := by
  rw [shiftMap, HomologicalComplex.sub_f_apply, boundary_f]

  erw [HomologicalComplex.id_f, ← (s i).mat_id, ← BinSum.mat_sub]
  rw [stepX]
  congr 1 <;> simp [off, StepBlocks.a, StepBlocks.c, StepBlocks.p]

def shiftHomotopy : Homotopy (𝟙 _) (X.shiftMap s) where
  hom := (X.nullHomotopy X s s (fun _ => 𝟙 _)).hom
  zero := (X.nullHomotopy X s s (fun _ => 𝟙 _)).zero
  comm i := by
    rw [shiftMap, HomologicalComplex.sub_f_apply,
        (X.nullHomotopy X s s (fun _ => 𝟙 _)).comm,
        HomologicalComplex.zero_f_apply, add_zero, add_sub_cancel]

lemma shiftHomotopy_hom {i j : I} (h : i + 1 = j) :
    (X.shiftHomotopy s).hom j i =
      X.backwardMap X s s (fun _ => 𝟙 _) j i h := by
  simp [shiftHomotopy, nullHomotopy, Homotopy.nullHomotopy', h]

def shiftIter : ℕ → (X.complex' s ⟶ X.complex' s)
  | 0 => 𝟙 _
  | n+1 => shiftIter n ≫ X.shiftMap s

@[simp] lemma shiftIter_zero : X.shiftIter s 0 = 𝟙 _ := rfl

lemma shiftIter_succ (n : ℕ) : X.shiftIter s (n+1) = X.shiftIter s n ≫ X.shiftMap s := rfl

def shiftIterHomotopy : ∀ n, Homotopy (𝟙 _) (X.shiftIter s n)
  | 0 => Homotopy.refl _
  | n+1 =>
    (shiftIterHomotopy n).trans <|
      (Homotopy.ofEq (Category.comp_id (X.shiftIter s n)).symm).trans <|
        (X.shiftHomotopy s).compLeft (X.shiftIter s n)

lemma shiftIterHomotopy_zero_hom (i j : I) :
    (X.shiftIterHomotopy s 0).hom i j = 0 := rfl

lemma shiftIterHomotopy_succ_hom (n : ℕ) (i j : I) :
    (X.shiftIterHomotopy s (n+1)).hom i j =
    (X.shiftIterHomotopy s n).hom i j +
      (X.shiftIter s n).f i ≫ (X.shiftHomotopy s).hom i j := by
  rw [shiftIterHomotopy]
  simp

variable {X} {Y : Pair C I} (t : Sums Y.R) (f : X ⟶ Y)

@[reassoc] lemma shiftMap_naturality :
    complexMap' s t f ≫ Y.shiftMap t = X.shiftMap s ≫ complexMap' s t f := by
  ext i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, shiftMap_f, shiftMap_f]
  exact stepX_square _ _ f.f f.f (f.comm.sub_blocks (Blocks.basic_inter _)).get _ _ _ _ i

@[reassoc] lemma shiftHomotopy_naturality (i j : I) :
    (complexMap' s t f).f i ≫ (Y.shiftHomotopy t).hom i j =
      (X.shiftHomotopy s).hom i j ≫ (complexMap' s t f).f j := by
  by_cases h : j + 1 = i
  · rw [shiftHomotopy_hom _ _ h, shiftHomotopy_hom _ _ h, complexMap'_f, complexMap'_f]
    unfold backwardMap backward
    erw [BinSum.map_mat, BinSum.mat_map]
    simp only [Category.comp_id, comp_zero, zero_comp]
    congr 1
    have z (k : I) (e : k = j) : f.f k ≫ eqToHom (congrArg Y.R e) =
        eqToHom (congrArg X.R e) ≫ f.f j := by subst k; simp
    exact z _ (by rw [← h, add_sub_cancel_right])
  · rw [Homotopy.zero _ _ _ h, Homotopy.zero _ _ _ h, comp_zero, zero_comp]

@[reassoc] lemma shiftIter_naturality (n : ℕ) :
    complexMap' s t f ≫ Y.shiftIter t n = X.shiftIter s n ≫ complexMap' s t f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [shiftIter_succ, shiftIter_succ, ← Category.assoc, ih, Category.assoc,
        shiftMap_naturality, Category.assoc]


@[reassoc] lemma shiftIterHomotopy_naturality (n : ℕ) (i j : I) :
    (complexMap' s t f).f i ≫ (Y.shiftIterHomotopy t n).hom i j =
      (X.shiftIterHomotopy s n).hom i j ≫ (complexMap' s t f).f j := by
  induction n with
  | zero =>
    rw [shiftIterHomotopy_zero_hom, shiftIterHomotopy_zero_hom, comp_zero, zero_comp]
  | succ n ih =>
    rw [shiftIterHomotopy_succ_hom, shiftIterHomotopy_succ_hom,
        Preadditive.comp_add, Preadditive.add_comp, ih]
    congr 1
    rw [← Category.assoc, ← HomologicalComplex.comp_f, shiftIter_naturality,
        HomologicalComplex.comp_f, Category.assoc, shiftHomotopy_naturality, Category.assoc]

end Pair
end BSD.P3.Paired

end OAI.NumberTheory.BirchSwinnertonDyer
