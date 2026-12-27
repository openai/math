module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series

/-!
# Rectangular algebra over supported noncommuting entries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open Matrix

namespace Factor

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {s t : Set I}
variable {ι κ μ : Type}

/-- Entrywise support. -/
def Supp (σ : Supports I R) (s : Set I) (X : Matrix ι κ R) : Prop :=
  ∀ i j, X i j ∈ σ.R s

lemma Supp.mono {X : Matrix ι κ R} (h : Supp σ s X) (hst : s ⊆ t) : Supp σ t X :=
  fun i j ↦ σ.mono hst (h i j)

/-! ## Two ends of a rectangle

We use the factorization
`E*C : Matrix source target R`, with the two axes viewed contravariantly
and covariantly respectively as follows:
`pre A` precomposes the source end; `post B` postcomposes the target end.
-/

/-- Precompose at source (first index; right multiplication). -/
def pre [Fintype ι] (A : Matrix ι κ R) (X : Matrix ι μ R) : Matrix κ μ R := (Xᵀ * A)ᵀ

/-- Postcompose at target (second index; left multiplication). -/
def post [Fintype κ] (A : Matrix μ κ R) (X : Matrix ι κ R) : Matrix ι μ R := (A * Xᵀ)ᵀ

lemma pre_apply [Fintype ι] (A : Matrix ι κ R) (X : Matrix ι μ R) (k m) :
    pre A X k m = ∑ i, X i m * A i k := rfl

lemma post_apply [Fintype κ] (A : Matrix μ κ R) (X : Matrix ι κ R) (i m) :
    post A X i m = ∑ k, A m k * X i k := rfl

end Factor

namespace Series

open Factor
variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable (S : Series σ) (a b c : Block I)

/-- Matrix complex extended to ambient ring. -/
abbrev ambient : CochainComplex (Mat R) ℤ :=
  ((Mat.prolong (σ.R a.s).subtype).mapHomologicalComplex _).obj (S.K a)

/-- Shape of a column in degree j. -/
abbrev col (j : ℤ) : Mat R := (S.ambient a).X j

/-- Ambient differential. -/
def md (i j : ℤ) : Matrix (S.col a j) (S.col a i) R :=
  ((S.ambient a).d i j).mat

@[simp] lemma md_md (i j k : ℤ) : S.md a j k * S.md a i j = 0 :=
  congrArg Mat.Hom.mat ((S.ambient a).d_comp_d i j k)

lemma md_supp (i j) : Supp σ a.s (S.md a i j) :=
  fun u v ↦ (((S.K a).d i j).mat u v).2

/-- Carrier of a transfer. -/
def Move := S.ambient a ⟶ S.ambient b

def hop (hab : Disjoint a.s b.s) : S.Move a b :=
  ((Mat.prolong (σ.R (a.s ∪ b.s)).subtype).mapHomologicalComplex _).map (S.trans a b hab)

namespace Move

variable {S a b c}

abbrev map (T : S.Move a b) : S.ambient a ⟶ S.ambient b := T

def mat (T : S.Move a b) (j : ℤ) : Matrix (S.col b j) (S.col a j) R :=
  (T.map.f j).mat

def tensor (T : S.Move a b) (j : ℤ) := (T.mat j)ᵀ

def trans (T : S.Move a b) (U : S.Move b c) : S.Move a c :=
  T.map ≫ U.map

lemma comm (T : S.Move a b) (i j) :
    S.md b i j * T.mat i = T.mat j * S.md a i j :=
  congrArg Mat.Hom.mat (T.map.comm i j)

end Move

lemma hop_supp (hab : Disjoint a.s b.s) (j) :
    Supp σ (a.s ∪ b.s) ((S.hop a b hab).mat j) :=
  fun u v ↦ (((S.trans a b hab).f j).mat u v).2

end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
