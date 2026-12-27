module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
public import Mathlib.Algebra.Homology.QuasiIso


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits BSD.SharedCat

namespace BSD.P4.Snake

open Log
variable {ι R : Type*} [LinearOrder ι] [Ring R]
variable {L B J : Finset ι} {S : Subring R}

/-- Complex on a sublist. -/
abbrev part (d : ℤ) (l : L ⊆ J) (X : Faces J ⥤ RawOver S) :=
  ((simplex L).offset d).cochain ((simplexFaceMap l).functor ⋙ X)

/-- Restriction. -/
abbrev restr (d : ℤ) (l : L ⊆ J) (X : Faces J ⥤ RawOver S) :
    ((simplex J).offset d).cochain X ⟶ part d l X :=
  ((simplexFaceMap l).offset d).res X

/-- The additive group of sums with ordered double support:
`p` in `U` acting second, `q` in `V` acting first. -/
def orderedSpan (U V : Subring R) : AddSubgroup R :=
  AddSubgroup.closure {r | ∃ p ∈ U, ∃ q ∈ V, r = p * q}

lemma mul_mem_orderedSpan {U V : Subring R} {p q} (hp : p ∈ U) (hq : q ∈ V) :
    p * q ∈ orderedSpan U V :=
  AddSubgroup.subset_closure ⟨_, hp, _, hq, rfl⟩

lemma orderedSpan_mono {U V U' V' : Subring R} (u : U ≤ U') (v : V ≤ V') :
    orderedSpan U V ≤ orderedSpan U' V' :=
  AddSubgroup.closure_mono (by rintro _ ⟨_,hp,_,hq,rfl⟩; exact ⟨_, u hp, _, v hq, rfl⟩)

structure Factorization (d : ℤ) (l : L ⊆ J) (b : B ⊆ J)
    (X : Faces J ⥤ RawOver S) (U V : Subring R) where
  P : part d l X ⟶ part d b X
  homotopy : Homotopy (restr d l X ≫ P) (restr d b X)
  factor (i) (s : Faces L) (t : Faces B) (k m) :
    (((simplex L).offset d).ι _ i s ≫ P.f i ≫
      ((simplex B).offset d).π _ i t).raw.matrix k m ∈ orderedSpan U V

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
