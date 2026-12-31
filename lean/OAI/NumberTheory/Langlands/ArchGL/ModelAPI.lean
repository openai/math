module

public import OAI.NumberTheory.Langlands.ArchGLBasic

/-!
# Theorems on model representations: interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

/-- Operations on tempered representations, without irreducibility or independence of order. -/
class Operations : Prop where
  block {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      (b : ArchBlock) (hd : b.degree = absDegree K) (hu : b.Unitary) :
    Of (b.rep K) {b}
  unitary {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} {A} :
    Of π A → π.Unitary
  conj {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} {A} :
    Of π A → Of π.conj (A.map ArchBlock.dual)
  ind {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
      {π : ∀ i, HilbRep (MGL (s.size i) K)} {A : ι → Multiset ArchBlock} :
    (∀ i, Of (π i) (A i)) → Of (s.lowerInd (HilbRep.tensor π)) (∑ i, A i)

/-- Irreducibility of tempered representations. -/
class Irreducibility : Prop where
  irred {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} {A} :
    Of π A → π.Irred

/-- The tempered rep corresponding to given parameter is unique
(in particular, independent of order). -/
class WellDefined : Prop where
  isIso {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π σ : HilbRep (MGL n K)} {A} :
    Of π A → Of σ A → π.IsIso σ

/-- Uniqueness of parameter. -/
class Injectivity : Prop where
  unique {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} {A B} :
    Of π A → Of π B → A = B

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {n : ℕ} {π σ : HilbRep (MGL n K)} {A B : Multiset ArchBlock}

namespace Of

export Operations (unitary conj)
export Irreducibility (irred)
export WellDefined (isIso)
export Injectivity (unique)

lemma archBlocks [Injectivity] {p : HilbDual (MGL n K)} (h : Of p.rep A) : p.archBlocks = A :=
  (HilbDual.ArchTempered.of h.archTempered).unique h

end Of

end OAI.NumberTheory.Langlands.ArchGL
