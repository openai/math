module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Cohomology long exact sequences

Convenience API. The LES of a short exact sequence `h` is `h.les`;
its `δ'` agrees with `h.δ'` in `OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES`.

Example: `(h.ladder h' a b c hf hg).quasiIso₂ ha hc` says the middle
map in a morphism of short exact sequences is a quasi-isomorphism if
the outer maps are quasi-isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex CochainComplex

variable {D : Type*} [Category* D] [Abelian D]
  {A B C A' B' C' : CochainComplex D ℤ}

/-- Long exact sequence in cohomology. Does not assume further properties
of f and g themselves. -/
abbrev ComplexLES (f : A ⟶ B) (g : B ⟶ C) :=
  LES (fun i => homologyMap f i) (fun i => homologyMap g i)

namespace LES

variable {f : A ⟶ B} {g : B ⟶ C} (s : ComplexLES f g)

include s

lemma exactAt₁ (i) (hc : C.ExactAt (i-1)) (hb : B.ExactAt i) : A.ExactAt i :=
  (exactAt_iff_isZero_homology ..).mpr
    (s.isZero₁ i hc.isZero_homology hb.isZero_homology)

lemma exactAt₂ (i) (ha : A.ExactAt i) (hc : C.ExactAt i) : B.ExactAt i :=
  (exactAt_iff_isZero_homology ..).mpr
    (s.isZero₂ i ha.isZero_homology hc.isZero_homology)

lemma exactAt₃ (i) (hb : B.ExactAt i) (ha : A.ExactAt (i+1)) : C.ExactAt i :=
  (exactAt_iff_isZero_homology ..).mpr
    (s.isZero₃ i hb.isZero_homology ha.isZero_homology)

lemma acyclic₁ (hc : C.Acyclic) (hb : B.Acyclic) : A.Acyclic :=
  fun i => s.exactAt₁ i (hc _) (hb _)
lemma acyclic₂ (ha : A.Acyclic) (hc : C.Acyclic) : B.Acyclic :=
  fun i => s.exactAt₂ i (ha _) (hc _)
lemma acyclic₃ (hb : B.Acyclic) (ha : A.Acyclic) : C.Acyclic :=
  fun i => s.exactAt₃ i (hb _) (ha _)

lemma quasiIsoAt_f (i) (hp : C.ExactAt (i-1)) (h : C.ExactAt i) : QuasiIsoAt f i :=
  (quasiIsoAt_iff_isIso_homologyMap ..).mpr
    (s.isIso_f i hp.isZero_homology h.isZero_homology)

lemma quasiIsoAt_g (i) (h : A.ExactAt i) (hs : A.ExactAt (i+1)) : QuasiIsoAt g i :=
  (quasiIsoAt_iff_isIso_homologyMap ..).mpr
    (s.isIso_g i h.isZero_homology hs.isZero_homology)

lemma exactAt₃_of_quasiIsoAt (i) (h : QuasiIsoAt f i) (hs : QuasiIsoAt f (i+1)) :
    C.ExactAt i := by
  rw [exactAt_iff_isZero_homology, s.isZero₃_iff]
  exact ⟨inferInstance,inferInstance⟩

lemma exactAt₁_of_quasiIsoAt (i) (hp : QuasiIsoAt g (i-1)) (h : QuasiIsoAt g i) :
    A.ExactAt i := by
  rw [exactAt_iff_isZero_homology, s.isZero₁_iff]
  exact ⟨inferInstance,inferInstance⟩

lemma quasiIso_f_iff : QuasiIso f ↔ C.Acyclic :=
  ⟨fun _ i => s.exactAt₃_of_quasiIsoAt i inferInstance inferInstance,
    fun h => ⟨fun i => s.quasiIsoAt_f i (h _) (h _)⟩⟩

lemma quasiIso_g_iff : QuasiIso g ↔ A.Acyclic :=
  ⟨fun _ i => s.exactAt₁_of_quasiIsoAt i inferInstance inferInstance,
    fun h => ⟨fun i => s.quasiIsoAt_g i (h _) (h _)⟩⟩

lemma isLE₁ (n) (h : C.IsLE (n-1)) (h' : B.IsLE n) : A.IsLE n := by
  rw [isLE_iff]
  intro i hi
  exact s.exactAt₁ i (C.exactAt_of_isLE (n-1) _ (by omega))
    (B.exactAt_of_isLE n _ (by omega))

lemma isGE₁ (n) (h : C.IsGE (n-1)) (h' : B.IsGE n) : A.IsGE n := by
  rw [isGE_iff]
  intro i hi
  exact s.exactAt₁ i (C.exactAt_of_isGE (n-1) _ (by omega))
    (B.exactAt_of_isGE n _ (by omega))

lemma isLE₂ (n) (h : A.IsLE n) (h' : C.IsLE n) : B.IsLE n := by
  rw [isLE_iff]
  intro i hi
  exact s.exactAt₂ i (A.exactAt_of_isLE n _ (by omega))
    (C.exactAt_of_isLE n _ (by omega))

lemma isGE₂ (n) (h : A.IsGE n) (h' : C.IsGE n) : B.IsGE n := by
  rw [isGE_iff]
  intro i hi
  exact s.exactAt₂ i (A.exactAt_of_isGE n _ (by omega))
    (C.exactAt_of_isGE n _ (by omega))

lemma isLE₃ (n) (h : B.IsLE n) (h' : A.IsLE (n+1)) : C.IsLE n := by
  rw [isLE_iff]
  intro i hi
  exact s.exactAt₃ i (B.exactAt_of_isLE n _ (by omega))
    (A.exactAt_of_isLE (n+1) _ (by omega))

lemma isGE₃ (n) (h : B.IsGE n) (h' : A.IsGE (n+1)) : C.IsGE n := by
  rw [isGE_iff]
  intro i hi
  exact s.exactAt₃ i (B.exactAt_of_isGE n _ (by omega))
    (A.exactAt_of_isGE (n+1) _ (by omega))

variable {f' : A' ⟶ B'} {g' : B' ⟶ C'}

/-- Morphism given by complex maps. -/
abbrev ComplexLadder (t : ComplexLES f' g') (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') :=
  s.Ladder t (fun i => homologyMap a i) (fun i => homologyMap b i) (fun i => homologyMap c i)

namespace Ladder

variable {s} {t : ComplexLES f' g'} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
  (h : s.ComplexLadder t a b c)

include h

lemma quasiIsoAt₁ (i) (h₁ : QuasiIsoAt b (i-1)) (h₂ : QuasiIsoAt c (i-1))
    (h₃ : QuasiIsoAt b i) (h₄ : QuasiIsoAt c i) : QuasiIsoAt a i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact h.isIso₁ i inferInstance inferInstance inferInstance inferInstance

lemma quasiIso₁ (h₁ : QuasiIso c) (h₂ : QuasiIso b) : QuasiIso a :=
  ⟨fun i => h.quasiIsoAt₁ i inferInstance inferInstance inferInstance inferInstance⟩

lemma quasiIsoAt₂ (i) (h₁ : QuasiIsoAt c (i-1)) (h₂ : QuasiIsoAt a i)
    (h₃ : QuasiIsoAt c i) (h₄ : QuasiIsoAt a (i+1)) : QuasiIsoAt b i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact h.isIso₂ i inferInstance inferInstance inferInstance inferInstance

lemma quasiIso₂ (h₁ : QuasiIso a) (h₂ : QuasiIso c) : QuasiIso b :=
  ⟨fun i => h.quasiIsoAt₂ i inferInstance inferInstance inferInstance inferInstance⟩

lemma quasiIsoAt₃ (i) (h₁ : QuasiIsoAt a i) (h₂ : QuasiIsoAt b i)
    (h₃ : QuasiIsoAt a (i+1)) (h₄ : QuasiIsoAt b (i+1)) : QuasiIsoAt c i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact h.isIso₃ i inferInstance inferInstance inferInstance inferInstance

lemma quasiIso₃ (h₁ : QuasiIso b) (h₂ : QuasiIso a) : QuasiIso c :=
  ⟨fun i => h.quasiIsoAt₃ i inferInstance inferInstance inferInstance inferInstance⟩

end Ladder
end LES

variable {f : A ⟶ B} {g : B ⟶ C}

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.les (h : IsSES f g) : ComplexLES f g where
  δ' := h.shortExact.δ
  exact₁' i j h' := (h.shortExact.homology_exact₁ i j h').pair
  exact₂ i := (h.shortExact.homology_exact₂ i).pair
  exact₃' i j h' := (h.shortExact.homology_exact₃ i j h').pair

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ladder (h : IsSES f g)
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (h' : IsSES f' g')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) :
    h.les.ComplexLadder h'.les a b c where
  comm₁ i := by rw [← homologyMap_comp, ← homologyMap_comp, hf]
  comm₂ i := by rw [← homologyMap_comp, ← homologyMap_comp, hg]
  comm₃' i j hij := (HomologySequence.δ_naturality
    (ShortComplex.homMk a b c hf hg : h.sc ⟶ h'.sc) h.shortExact h'.shortExact i j hij).symm

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
