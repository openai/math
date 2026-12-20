module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Biprod

/-! # Koszul pencil sequence for bundles -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG
namespace Mat

variable {R : Type*} [CommRing R] (ι : Type) [DecidableEq ι]

def koszulLeft (p q : R) : Matrix (ι ⊕ ι) ι R :=
  Matrix.fromRows (q • 1) ((-p) • 1)

def koszulRight (p q : R) : Matrix ι (ι ⊕ ι) R :=
  Matrix.fromCols (p • 1) (q • 1)

theorem koszul_split [Fintype ι] {p q : R} (h : IsCoprime p q) :
    Split (koszulLeft ι p q) (koszulRight ι p q) := by
  obtain ⟨a,b,h⟩ := h
  unfold koszulLeft koszulRight
  apply Split.of_card
  · rw [Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul, mul_neg, mul_comm p,
      neg_smul, add_neg_cancel]
  · refine ⟨Matrix.fromCols (b • 1) ((-a) • 1), ?_⟩
    rw [Matrix.fromCols_mul_fromRows, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul, neg_mul_neg,
      ← add_smul, add_comm (b*q), h, one_smul]
  · refine ⟨Matrix.fromRows (a • 1) (b • 1), ?_⟩
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · exact Fintype.card_sum

end Mat

variable {A : Type} [CommRing A] {X : Space A}
  {H : Line X} {p q : X.Fn}
  {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Bundle
variable (V : Bundle X ι)

theorem smul_mem_left {κ : Type} [Fintype κ] [DecidableEq κ] {V : Bundle X ι}
    {W : Bundle X κ} (hp : p ∈ H.sects) {f : Matrix κ ι X.Fn} (hf : f ∈ V.hom W) :
    p • f ∈ (V.twist (-H)).hom W := by
  rw [twist_left, neg_neg]
  exact smul_mem hp hf

theorem koszul_left (hp : p ∈ H.sects) (hq : q ∈ H.sects) :
    Mat.koszulLeft ι p q ∈ (V.twist (-H)).hom (V.biprod V) :=
  fromRows_mem (smul_mem_left hq V.one_mem) (smul_mem_left (H.sects.neg_mem hp) V.one_mem)

theorem koszul_right (hp : p ∈ H.sects) (hq : q ∈ H.sects) :
    Mat.koszulRight ι p q ∈ (V.biprod V).hom (V.twist H) :=
  fromCols_mem (smul_mem hp V.one_mem) (smul_mem hq V.one_mem)

end Bundle

namespace Line
variable (L : Line X)

theorem koszul_left (hp : p ∈ H.sects) (hq : q ∈ H.sects) :
    Mat.koszulLeft Unit p q ∈ (L-H).bundle.hom (L.bundle.biprod L.bundle) := by
  rw [sub_eq_add_neg, add_comm]
  exact L.bundle.koszul_left hp hq

theorem koszul_right (hp : p ∈ H.sects) (hq : q ∈ H.sects) :
    Mat.koszulRight Unit p q ∈ (L.bundle.biprod L.bundle).hom (L+H).bundle := by
  rw [add_comm]
  exact L.bundle.koszul_right hp hq

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
