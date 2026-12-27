module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Skim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff

/-!
Betti realization of an elliptic curve in cycle coordinates.

* `skim` (from OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/GS/Skim.lean): evaluates in dual cycle coordinates.
* `fetch`: read in cycle coordinates via the alternating form.
* `port`: inverse (lands in degree one).

Additive maps with abelian group coefficients. Also linear and
restricted versions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing
open scoped BSD.Common.Analytic
open _root_.Matrix Matrix

public noncomputable section

namespace BSD.Common.EC
open GS
variable (E : EC ℚ) (b : ℚ →+* ℂ)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R : Type} [CommRing R]

variable (M) in
private def rotate : (E.cofShape → M) →+ (E.cofShape → M) :=
  AddMonoidHom.mk' (fun x i ↦ ∑ j, E.luff i j • x j) fun x y ↦ by
    ext i; simp [smul_add, Finset.sum_add_distrib]

private lemma rotate_rotate (x : E.cofShape → M) :
    rotate E M (rotate E M x) = -x := by
  ext i
  change ∑ j, E.luff i j • (∑ k, E.luff j k • x k) = -(x i)
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  change ∑ k, (E.luff * E.luff) i k • x k = _
  rw [E.luff_mul_self]
  simp [Matrix.one_apply, ite_smul]

private lemma rotate_apply (x : E.cofShape → R) :
    rotate E R x = E.luff.castInt R *ᵥ x := by
  ext i
  change ∑ j, E.luff i j • x j = _
  simp [mulVec,dotProduct]

private lemma rotate_comp (f : M →+ N) (x) :
    rotate E N (f ∘ x) = f ∘ rotate E M x := by
  ext i
  change ∑ j, E.luff i j • f (x j) = f (∑ j, E.luff i j • x j)
  simp only [map_sum, map_zsmul]

variable (M) in
/-- Read a class on the elliptic curve in cycle coordinates. -/
def fetch : Betti (E.pt b) M →+ (E.cofShape → M) :=
  (rotate E M).comp (E.skim b M)

variable (M) in
/-- The Poincaré dual of a cycle. -/
def port : (E.cofShape → M) →+ Betti (E.pt b) M :=
  (E.unskim b M).comp (-rotate E M)

lemma fetch_apply (a) :
    E.fetch b R a = E.luff.castInt R *ᵥ E.skim b R a :=
  rotate_apply ..

lemma fetch_part (j) (a) :
    E.fetch b M ((Betti (E.pt b) M).part j a) = if j = 1 then E.fetch b M a else 0 := by
  simp [fetch,skim_part, apply_ite (rotate E M)]

lemma fetch_bCoeff (f : M →+ N) (a) :
    E.fetch b N (bCoeff _ f a) = f ∘ E.fetch b M a := by
  simp only [fetch, AddMonoidHom.comp_apply,skim_bCoeff, rotate_comp]

lemma fetch_smul [Module R M] (r : R) (a) :
    E.fetch b M (r • a) = r • E.fetch b M a := by
  rw [← bCoeff_scale, fetch_bCoeff]
  rfl

lemma deg_port (x) :
    (Betti (E.pt b) M).Deg 1 (E.port b M x) :=
  E.deg_unskim ..

lemma fetch_port (x) : E.fetch b M (E.port b M x) = x := by
  simp [fetch,port,skim_unskim,rotate_rotate]

lemma port_fetch (a) : E.port b M (E.fetch b M a) = (Betti (E.pt b) M).part 1 a := by
  simp [fetch,port,unskim_skim,rotate_rotate]

lemma fetch_ext {a a' : Betti (E.pt b) M} (ha : (Betti (E.pt b) M).Deg 1 a)
    (ha' : (Betti (E.pt b) M).Deg 1 a') (h : E.fetch b M a = E.fetch b M a') :
    a = a' := by
  rw [← ha.eq, ← ha'.eq, ← port_fetch, ← port_fetch, h]

lemma bCoeff_port (f : M →+ N) (x) :
    bCoeff _ f (E.port b M x) = E.port b N (f ∘ x) :=
  E.fetch_ext b ((bCoeff _ f).deg₀ (E.deg_port ..)) (E.deg_port ..)
    (by rw [fetch_bCoeff, fetch_port, fetch_port])

lemma port_smul [Module R M] (r : R) (x) :
    E.port b M (r • x) = r • E.port b M x := by
  rw [← bCoeff_scale, bCoeff_port]
  rfl

lemma transpose_luff_cast : (E.luff.castInt R)ᵀ = -E.luff.castInt R := by
  rw [← castInt_transpose, E.luff_transpose, castInt_neg]

lemma mul_self_luff_cast : E.luff.castInt R * E.luff.castInt R = -1 := by
  rw [← castInt_mul, E.luff_mul_self, castInt_neg, castInt_one]

lemma skim_eq_fetch (a) :
    E.skim b R a = E.fetch b R a ᵥ* E.luff.castInt R := by
  rw [fetch_apply, ← mulVec_transpose, transpose_luff_cast,
    mulVec_mulVec, Matrix.neg_mul, mul_self_luff_cast, neg_neg, one_mulVec]

lemma skim_port (x) :
    E.skim b R (E.port b R x) = x ᵥ* E.luff.castInt R := by
  rw [skim_eq_fetch,fetch_port]

lemma evalLoop_eq_fetch (x) (a) :
    evalLoop (E.perLoop b x) a =
      E.fetch b R a ⬝ᵥ E.luff.castInt R *ᵥ (Int.castRingHom R ∘ x) := by
  rw [evalLoop_perLoop', skim_eq_fetch, dotProduct_comm, ← dotProduct_mulVec]

lemma evalLoop_port (x y) :
    evalLoop (E.perLoop b x) (E.port b R y) =
      y ⬝ᵥ E.luff.castInt R *ᵥ (Int.castRingHom R ∘ x) := by
  rw [evalLoop_eq_fetch, fetch_port]

lemma evalLoop_port_int (x y) :
    evalLoop (E.perLoop b x) (E.port b ℤ y) = y ⬝ᵥ E.luff *ᵥ x := by
  have hh : Int.castRingHom ℤ ∘ x = x := by ext i; simp
  rw [evalLoop_port, hh]
  rw [show E.luff.castInt ℤ = E.luff by ext; simp]

lemma fetch_bPull_conj (b' : ℚ →+* ℂ)
    (h : Complex.conjAe.toRingHom.comp b = b') (a) :
    E.fetch b R (bPull (E.continuous_map _ h Complex.continuous_conj) R a) =
      -(E.cof.conj.castInt R *ᵥ E.fetch b' R a) := by
  have rel : E.luff * E.cof.conjᵀ = -(E.cof.conj * E.luff) := by
    have h₁ := congrArg (· * E.cof.conj) E.luff_conj
    rw [Matrix.mul_assoc, E.cof.conj_mul_conj, Matrix.mul_one, Matrix.neg_mul] at h₁
    have h₂ := congrArg (fun x ↦ E.luff * x * E.luff) h₁
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, E.luff_mul_self, Matrix.mul_neg,
      Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, E.luff_mul_self,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg] at h₂
    rw [← h₂, neg_neg]
  rw [fetch_apply,fetch_apply,skim_bPull_conj,mulVec_mulVec, mulVec_mulVec,
    ← castInt_transpose, ← castInt_mul, rel, castInt_neg, neg_mulVec, castInt_mul]

variable (R)

/-- Linear map version. -/
@[expose] def fetchL : Betti (E.pt b) R →ₗ[R] (E.cofShape → R) where
  __ := E.fetch b R
  map_smul' := E.fetch_smul b

lemma fetchL_apply (a) : E.fetchL b R a = E.fetch b R a := rfl

/-- Fetch on degree one. -/
@[expose] def fetchEquiv : (Betti (E.pt b) R).slice 1 ≃ₗ[R] (E.cofShape → R) where
  toFun a := E.fetch b R a
  map_add' _ _ := map_add (E.fetch b R) _ _
  map_smul' _ _ := E.fetch_smul ..
  invFun x := ⟨E.port b R x, E.deg_port b x⟩
  left_inv a := Subtype.ext ((E.port_fetch b _).trans a.2)
  right_inv := E.fetch_port b

lemma fetchEquiv_apply (a) : E.fetchEquiv b R a = E.fetch b R a := rfl

lemma fetchEquiv_symm_val (x) : ((E.fetchEquiv b R).symm x).val = E.port b R x := rfl

end BSD.Common.EC

end
end OAI.NumberTheory.BirchSwinnertonDyer
