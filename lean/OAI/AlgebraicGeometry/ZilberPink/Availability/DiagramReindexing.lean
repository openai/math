module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramMaps
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

/-! Canonical maps of snapshots. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

namespace ComparisonFamily
variable {R : Diagram}
variable {i j k l : Type} [DecidableEq i] [Fintype i]
  [DecidableEq j] [Fintype j]
  [DecidableEq k] [Fintype k]
  [DecidableEq l] [Fintype l]
variable (X : ComparisonFamily R i) (Y : ComparisonFamily R j) (Z : ComparisonFamily R k)

lemma realizes_Inl : X.Realizes (X.sum Y) (matInl i j R.K)
    (fun _ => matInl i j ℚ) (matInl i j R.D) := by
  constructor <;> intros <;> simp only [map_matInl, sum, glSum_val] <;> apply msq_matInl

lemma goodMap_Inl : X.GoodMap (X.sum Y) (matInl i j R.K) :=
  (realizes_Inl X Y).goodMap

lemma realizes_Inr : Y.Realizes (X.sum Y) (matInr i j R.K)
    (fun _ => matInr i j ℚ) (matInr i j R.D) := by
  constructor <;> intros <;> simp only [map_matInr, sum, glSum_val] <;> apply msq_matInr

lemma goodMap_Inr : Y.GoodMap (X.sum Y) (matInr i j R.K) :=
  (realizes_Inr X Y).goodMap

lemma realizes_Fst : (X.sum Y).Realizes X (matFst i j R.K)
    (fun _ => matFst i j ℚ) (matFst i j R.D) := by
  constructor <;> intros <;> simp only [map_matFst, sum, glSum_val] <;> apply msq_matFst

lemma goodMap_Fst : (X.sum Y).GoodMap X (matFst i j R.K) :=
  (realizes_Fst X Y).goodMap

lemma realizes_Snd : (X.sum Y).Realizes Y (matSnd i j R.K)
    (fun _ => matSnd i j ℚ) (matSnd i j R.D) := by
  constructor <;> intros <;> simp only [map_matSnd, sum, glSum_val] <;> apply msq_matSnd

lemma goodMap_Snd : (X.sum Y).GoodMap Y (matSnd i j R.K) :=
  (realizes_Snd X Y).goodMap

lemma realizes_ev : (X.tensor X.dual).Realizes (unit R) (matEv i R.K)
    (fun _ => matEv i ℚ) (matEv i R.D) := by
  constructor <;> intros <;> simp only [map_matEv, tensor, dual, unit, Pi.one_apply,
    Units.val_one, Matrix.one_mul, matEv_mul_iff]

lemma goodMap_ev : (X.tensor X.dual).GoodMap (unit R) (matEv i R.K) :=
  (realizes_ev X).goodMap

open MatrixApprox (basisMap basisMap_map)

def reindex (e : i ≃ j) : ComparisonFamily R j where
  P p := glReindex e (X.P p)
  H p := glReindex e (X.H p)
  spin p τ := glReindex e (X.spin p τ)
  move p n := glReindex e (X.move p n)

lemma realizes_reindex (e : i ≃ j) : X.Realizes (X.reindex e) (basisMap R.K e)
    (fun _ => basisMap ℚ e) (basisMap R.D e) := by
  constructor <;> intros <;> simp only [basisMap_map, reindex] <;> apply msq_glReindex

lemma goodMap_reindex (e : i ≃ j) : X.GoodMap (X.reindex e) (basisMap R.K e) :=
  (realizes_reindex X e).goodMap

lemma reindex_punitProd :
    ((unit R).tensor X).reindex (Equiv.punitProd _) = X := by
  apply ComparisonFamily.ext <;> funext <;> apply glReindex_punitProd

lemma reindex_prodPUnit :
    (X.tensor (unit R)).reindex (Equiv.prodPUnit _) = X := by
  apply ComparisonFamily.ext <;> funext <;> apply glReindex_prodPUnit

lemma reindex_sumProdDistrib :
    ((X.sum Y).tensor Z).reindex (Equiv.sumProdDistrib ..) =
      (X.tensor Z).sum (Y.tensor Z) := by
  apply ComparisonFamily.ext <;> funext <;> apply glReindex_sumProdDistrib

lemma reindex_prodSumDistrib :
    (X.tensor (Y.sum Z)).reindex (Equiv.prodSumDistrib ..) =
      (X.tensor Y).sum (X.tensor Z) := by
  apply ComparisonFamily.ext <;> funext <;> apply glReindex_prodSumDistrib

lemma dual_sum : (X.sum Y).dual = X.dual.sum Y.dual := by
  apply ComparisonFamily.ext <;> funext <;> apply glDual_glSum

end ComparisonFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
