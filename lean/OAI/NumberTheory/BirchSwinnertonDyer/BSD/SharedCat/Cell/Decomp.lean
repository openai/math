module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Embedding.ClosedMap
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Short exact sequence of an upper part and a lower part

For a cell decomposition into upper and lower parts, inclusion and restriction
form a degreewise split short exact sequence. This is the basic tool for using
the cell filtration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

open Embedding

variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]
  {c : Cell I} {d : Cell J} {e : Cell K}
  {C : Type*} [Category* C]

section cochain

namespace Embedding

variable [Preadditive C] [c.HasCochain C] [d.HasCochain C] [e.HasCochain C]
  (a : Embedding c e) (b : Embedding d e) (X : K ⥤ C)

lemma inclTerm_zero (h : Disjoint (Set.range a) (Set.range b)) (n) :
    a.inclTerm X n ≫ b.resTerm X n = 0 := by
  apply π_ext
  intro j _
  rw [Category.assoc, resTerm_π, zero_comp]
  exact inclTerm_π_zero _ _ _ _ (Set.disjoint_left.mp h.symm ⟨_,rfl⟩)

lemma resTerm_inclTerm_add (h : IsCompl (Set.range a) (Set.range b)) (n) :
    (a.resTerm X n ≫ a.inclTerm X n) + (b.resTerm X n ≫ b.inclTerm X n) = 𝟙 _ := by
  apply π_ext
  intro k _
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.id_comp]
  by_cases ha : k ∈ Set.range a
  · rw [inclTerm_π_zero b _ _ _ (Set.disjoint_left.mp h.disjoint ha), comp_zero, add_zero]
    obtain ⟨i,rfl⟩ := ha
    rw [inclTerm_π, resTerm_π]
  · rw [inclTerm_π_zero a _ _ _ ha, comp_zero, zero_add]
    have hb : k ∈ Set.range b := by rwa [← h.compl_eq]
    obtain ⟨i,rfl⟩ := hb
    rw [inclTerm_π, resTerm_π]

/-- Term splitting for any complementary ranges. -/
def splitTerms (h : IsCompl (Set.range a) (Set.range b)) (n) :
    (ShortComplex.mk _ _ (a.inclTerm_zero b X h.disjoint n)).Splitting :=
  .mk (a.resTerm X n) (b.inclTerm X n)
    (a.inclTerm_resTerm _ _) (b.inclTerm_resTerm _ _) (a.resTerm_inclTerm_add b _ h n)

end Embedding

namespace Decomp

variable {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)

section

variable [Preadditive C] [c.HasCochain C] [d.HasCochain C] [e.HasCochain C]
  (X : K ⥤ C)

lemma incl_res : hi.incl X h.upper ≫ lo.res X h.lower = 0 := by
  ext n
  exact hi.inclTerm_zero lo X h.isCompl.symm.disjoint n

/-- Decomposition sequence: upper part → whole → lower part. -/
abbrev sc := ShortComplex.mk _ _ (h.incl_res X)

/-- Splitting of the decomposition sequence at degree n. -/
def split (n) :
    ((h.sc X).map (HomologicalComplex.eval C _ n)).Splitting :=
  hi.splitTerms lo X h.isCompl.symm n

end

end Decomp

lemma Decomp.ses {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)
    [Abelian C] [c.HasCochain C] [d.HasCochain C] [e.HasCochain C] (X : K ⥤ C) :
    IsSES (hi.incl X h.upper) (lo.res X h.lower) :=
  (HomologicalComplex.shortExact_of_degreewise_shortExact (h.sc X)
    (fun n => (h.split X n).shortExact)).ses

namespace Embedding

variable [Preadditive C] [c.HasCochain C] [e.HasCochain C] (f : Embedding c e)

/-- Restricted cochain complex functor. -/
def cochainPart : (K ⥤ C) ⥤ CochainComplex C ℤ where
  obj X := c.cochain (f.pull X)
  map a := c.cochainMap (f.pullMap a)
  map_id _ := c.cochainFunctor.map_id _
  map_comp a b := c.cochainFunctor.map_comp (f.pullMap a) (f.pullMap b)

def inclNat (h : f.Upper) : f.cochainPart (C := C) ⟶ e.cochainFunctor where
  app X := f.incl X h
  naturality _ _ := f.incl_naturality h

def resNat (h : f.Lower) : e.cochainFunctor ⟶ f.cochainPart (C := C) where
  app X := f.res X h
  naturality _ _ := f.res_naturality h

end Embedding

lemma Decomp.sesNat {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)
    [Abelian C] [c.HasCochain C] [d.HasCochain C] [e.HasCochain C] :
    IsSES (hi.inclNat (C := C) h.upper) (lo.resNat h.lower) :=
  .of_app fun X => h.ses X

end cochain

section total

namespace Embedding

variable [Preadditive C] [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
    [HasLimitsOfShape (Discrete K) C]
  (a : Embedding c e) (b : Embedding d e) (X : ChDiagram K C)

lemma totalInclTerm_zero (h : Disjoint (Set.range a) (Set.range b)) (n) :
    a.totalInclTerm X n ≫ b.totalResTerm X n = 0 := by
  apply totalπ_ext
  intro q j _
  rw [Category.assoc, totalResTerm_totalπ, zero_comp]
  exact totalInclTerm_totalπ_zero _ _ _ _ _ (Set.disjoint_left.mp h.symm ⟨_,rfl⟩)

lemma totalResTerm_totalInclTerm_add (h : IsCompl (Set.range a) (Set.range b)) (n) :
    (a.totalResTerm X n ≫ a.totalInclTerm X n) + (b.totalResTerm X n ≫ b.totalInclTerm X n) = 𝟙 _ := by
  apply totalπ_ext
  intro q k _
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.id_comp]
  by_cases ha : k ∈ Set.range a
  · rw [totalInclTerm_totalπ_zero b _ _ _ _ (Set.disjoint_left.mp h.disjoint ha), comp_zero, add_zero]
    obtain ⟨i,rfl⟩ := ha
    rw [totalInclTerm_totalπ, totalResTerm_totalπ]
  · rw [totalInclTerm_totalπ_zero a _ _ _ _ ha, comp_zero, zero_add]
    have hb : k ∈ Set.range b := by rwa [← h.compl_eq]
    obtain ⟨i,rfl⟩ := hb
    rw [totalInclTerm_totalπ, totalResTerm_totalπ]

/-- Term splitting for any complementary ranges. -/
def totalSplitTerms (h : IsCompl (Set.range a) (Set.range b)) (n) :
    (ShortComplex.mk _ _ (a.totalInclTerm_zero b X h.disjoint n)).Splitting :=
  .mk (a.totalResTerm X n) (b.totalInclTerm X n)
    (a.totalInclTerm_totalResTerm _ _) (b.totalInclTerm_totalResTerm _ _) (a.totalResTerm_totalInclTerm_add b _ h n)

end Embedding

namespace Decomp

variable {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)

section

variable [Preadditive C] [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
    [HasLimitsOfShape (Discrete K) C]
  (X : ChDiagram K C)

lemma totalIncl_totalRes : hi.totalIncl X h.upper ≫ lo.totalRes X h.lower = 0 := by
  ext n
  exact hi.totalInclTerm_zero lo X h.isCompl.symm.disjoint n

/-- Decomposition sequence: upper part → whole → lower part. -/
abbrev totalSC := ShortComplex.mk _ _ (h.totalIncl_totalRes X)

/-- Splitting of the decomposition sequence at degree n. -/
def totalSplit (n) :
    ((h.totalSC X).map (HomologicalComplex.eval C _ n)).Splitting :=
  hi.totalSplitTerms lo X h.isCompl.symm n

end

end Decomp

lemma Decomp.totalSES {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)
    [Abelian C] [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
    [HasLimitsOfShape (Discrete K) C] (X : ChDiagram K C) :
    IsSES (hi.totalIncl X h.upper) (lo.totalRes X h.lower) :=
  (HomologicalComplex.shortExact_of_degreewise_shortExact (h.totalSC X)
    (fun n => (h.totalSplit X n).shortExact)).ses

namespace Embedding

variable [Preadditive C] [HasLimitsOfShape (Discrete I) C]
    [HasLimitsOfShape (Discrete K) C] (f : Embedding c e)

/-- Restricted total complex functor. -/
def totalPart : (ChDiagram K C) ⥤ CochainComplex C ℤ where
  obj X := c.total (f.pull X)
  map a := c.totalMap (f.pullMap a)
  map_id _ := c.totalFunctor.map_id _
  map_comp a b := c.totalFunctor.map_comp (f.pullMap a) (f.pullMap b)

def totalInclNat (h : f.Upper) : f.totalPart (C := C) ⟶ e.totalFunctor where
  app X := f.totalIncl X h
  naturality _ _ := f.totalIncl_naturality h

def totalResNat (h : f.Lower) : e.totalFunctor ⟶ f.totalPart (C := C) where
  app X := f.totalRes X h
  naturality _ _ := f.totalRes_naturality h

end Embedding

lemma Decomp.totalSESNat {lo : Embedding c e} {hi : Embedding d e} (h : Decomp lo hi)
    [Abelian C] [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
    [HasLimitsOfShape (Discrete K) C] :
    IsSES (hi.totalInclNat (C := C) h.upper) (lo.totalResNat h.lower) :=
  .of_app fun X => h.totalSES X

end total

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
