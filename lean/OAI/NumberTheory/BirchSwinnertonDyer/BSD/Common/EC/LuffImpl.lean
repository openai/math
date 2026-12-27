module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Skim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
Orientation and Poincaré duality on an elliptic curve. Backend for
the low definitions of `Luff.lean`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing _root_.Matrix Matrix
public noncomputable section

namespace BSD.Common.EC
open scoped Analytic
open GS
variable (E : EC ℚ) (b : ℚ →+* ℂ) {R : Type} [CommRing R]

private lemma reDim (x) : (E.space.scene b).dim x = 2 := by
  have : AlgebraicGeometry.SmoothOfRelativeDimension E.dim E.space.scheme.hom := E.smooth_dim
  rw [← Scene.two_cdim, Sch.scene_cdim, Sch.finrank_tangent _ E.dim,
    E.dim_eq_one, mul_one]

variable (R) in
private def ip : Betti (E.pt b) R →ₗ[R] Betti (E.pt b) R →ₗ[R] R :=
  (bCup_bilinear _ _).map.compr₂
    ((E.space.scene b).orientation.classicL (X := E.pt b) R)

private lemma ip_eq (x y) :
    ip E b R x y = (E.space.scene b).orientation.classic (X := E.pt b) R (bCup _ R x y) := rfl

private lemma ip_part (x y) :
    ip E b R ((Betti (E.pt b) R).part 1 x) y = ip E b R x ((Betti (E.pt b) R).part 1 y) := by
  rw [ip_eq,ip_eq, ← Stage.Orientation.pd_compactFull, ← Stage.Orientation.pd_compactFull,
    DG.Hom.map_part, add_zero]
  exact ((E.space.scene b).orientation.pairAt_pd (reDim E b) R).parts (by norm_num) _ _

/-- Intersection matrix of the dual classes. -/
def luffImpl : Matrix E.cofShape E.cofShape ℤ :=
  .of fun i j ↦ ip E (algebraMap ℚ ℂ) ℤ
    (E.perDual _ ℤ i) (E.perDual _ ℤ j)

private lemma luffImpl_apply (i j) :
    E.luffImpl i j = ip E b ℤ (E.perDual b ℤ i) (E.perDual b ℤ j) := by
  obtain rfl := Subsingleton.elim b (algebraMap ℚ ℂ)
  rfl

private lemma ip_perDual (i j) :
    ip E b R (E.perDual b R i) (E.perDual b R j) = E.luffImpl.castInt R i j := by
  rw [castInt_apply, luffImpl_apply E b, ip_eq, ip_eq,
    ← bCoeff_perDual _ _ (Int.castRingHom R),
    ← bCoeff_perDual _ _ (Int.castRingHom R),
    ← bCoeff_bCup, Stage.Orientation.classic_bCoeff]
  rfl

theorem luffImpl_transpose : E.luffImplᵀ = -E.luffImpl := by
  ext i j
  simp only [transpose_apply, neg_apply, luffImpl_apply E (algebraMap ℚ ℂ), ip_eq]
  rw [bCup_comm (E.deg_perDual ..) (E.deg_perDual ..), mul_one, tw_one, map_neg]

private lemma ip_row (i) (y : E.cofShape → R) :
    ip E b R (E.perDual b R i) (E.unskim b R y) = (E.luffImpl.castInt R *ᵥ y) i := by
  rw [← sum_smul_perDual, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ip_perDual]
  exact mul_comm ..

lemma classic_unskim (a) (y : E.cofShape → R) :
    (E.space.scene b).orientation.classic (X := E.pt b) R (bCup _ R a (E.unskim b R y)) =
      E.skim b R a ⬝ᵥ E.luffImpl.castInt R *ᵥ y := by
  rw [← ip_eq, ← (E.deg_unskim ..).eq, ← ip_part, ← sum_skim_perDual,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, ip_row]
  rfl

include b in
private lemma exists_unit (i) :
    ∃ y, (E.luffImpl *ᵥ y) i = 1 := by
  let u : CompactBetti (E.pt b) ℤ →+ ℤ :=
    (evalLoop (E.perLoop b (Pi.single i 1))).comp
      (kι _ ℤ).H.toAddMonoidHom
  have hu (a) : u ((CompactBetti (E.pt b) ℤ).part 1 a) = u a := by
    change evalLoop _ ((kι _ ℤ).H _) = evalLoop _ ((kι _ ℤ).H a)
    rw [DG.Hom.map_part, add_zero, evalLoop_part, _root_.ite_eq_left rfl]
  obtain ⟨a,ha,e⟩ := (E.space.scene b).orientation.pd_int_one_lift
    (X := E.pt b) (reDim E b) u hu
  refine ⟨E.skim b ℤ a, ?_⟩
  rw [← show E.luffImpl.castInt ℤ = E.luffImpl by ext; simp,
    ← ip_row, unskim_skim,ha.eq,ip_eq, ← Stage.Orientation.pd_compactFull]
  refine (e _).trans ?_
  change evalLoop _ ((kι _ ℤ).H _) = _
  rw [kι_kFull_H, evalLoop_perDual]
  simp

section Two
variable {ι : Type} [Fintype ι]

private lemma two_sum (e : Fin 2 ≃ ι) (f : ι → R) :
    ∑ i, f i = f (e 0) + f (e 1) := by
  rw [← e.sum_comp f, Fin.sum_univ_two]

variable [DecidableEq ι]

private lemma two_det (e : Fin 2 ≃ ι) (X : Matrix ι ι R) :
    X.det = X (e 0) (e 0) * X (e 1) (e 1) - X (e 0) (e 1) * X (e 1) (e 0) := by
  rw [← det_submatrix_equiv_self e, det_fin_two]
  rfl

private lemma scale_alt (e : Fin 2 ≃ ι) (X J : Matrix ι ι R)
    (hs : ∀ i j, J j i = -J i j) (hd : ∀ i, J i i = 0) :
    Xᵀ * J * X = X.det • J := by
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Matrix.mul_apply, two_sum e, transpose_apply, two_det e, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [hd,hs (e 0) (e 1)] <;> ring

end Two

private def ix : Fin 2 ≃ E.cofShape := (Fintype.equivFinOfCardEq E.card_cof).symm

private lemma luffImpl_flip (i j) : E.luffImpl j i = -E.luffImpl i j :=
  congrArg (fun J : Matrix _ _ _ ↦ J i j) E.luffImpl_transpose

private lemma luffImpl_diag (i) : E.luffImpl i i = 0 := by
  have := E.luffImpl_flip i i
  omega

private lemma offdiag (e : Fin 2 ≃ E.cofShape) :
    E.luffImpl (e 0) (e 1) = 1 ∨ E.luffImpl (e 0) (e 1) = -1 := by
  obtain ⟨y,h⟩ := E.exists_unit (algebraMap ℚ ℂ) (e 0)
  rw [mulVec,dotProduct,two_sum e,luffImpl_diag,zero_mul,zero_add] at h
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,h.symm⟩)

theorem det_luffImpl : E.luffImpl.det = 1 := by
  rw [two_det E.ix,luffImpl_diag,zero_mul,E.luffImpl_flip (E.ix 0) (E.ix 1)]
  rcases E.offdiag E.ix with h|h <;> simp [h]

theorem luffImpl_mul_self : E.luffImpl * E.luffImpl = -1 := by
  let e := E.ix
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [Matrix.mul_apply, two_sum e, neg_apply, one_apply]
  rcases E.offdiag e with h|h <;> fin_cases i <;> fin_cases j <;>
    simp [luffImpl_diag,E.luffImpl_flip (e 0) (e 1),h]

theorem luffImpl_act (p : Nat.Primes) (g : GalAbs ℚ) :
    (E.cof.act p g)ᵀ * E.luffImpl.castInt ℤ_[p] * E.cof.act p g =
      (cyc ℚ p g : ℤ_[p]) • E.luffImpl.castInt ℤ_[p] := by
  rw [← E.det_cof_act]
  exact scale_alt E.ix _ _
    (fun i j ↦ by rw [castInt_apply,castInt_apply,E.luffImpl_flip i j,Int.cast_neg])
    (fun i ↦ by rw [castInt_apply,E.luffImpl_diag,Int.cast_zero])

theorem luffImpl_conj :
    E.cof.conjᵀ * E.luffImpl * E.cof.conj = -E.luffImpl := by
  obtain ⟨p⟩ : Nonempty Nat.Primes := inferInstance
  have h := E.luffImpl_act p qbarConj
  rw [E.cof.act_conj,cyc_qbarConj,Units.val_neg,Units.val_one,neg_one_smul,
    ← castInt_transpose, ← castInt_mul, ← castInt_mul, ← castInt_neg] at h
  ext i j
  apply Int.cast_injective (α := ℤ_[p])
  rw [← castInt_apply, ← castInt_apply, h]

end BSD.Common.EC

end
end OAI.NumberTheory.BirchSwinnertonDyer
