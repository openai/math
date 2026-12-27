module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel

/-!
# Normalized de Rham volume
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open Module _root_.Matrix Matrix Common Common.Hodge
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : MatRep ℤ_[p] (Gp p) ι)

local notation "K" => base p
local notation "k" => ℚ_[p]
local notation "B" => BDR p
local notation "t" => BDR.t p
local notation "i₀" => algebraMap k B

lemma columns_det (d : Basis ι k (DR K X.V)) (c : ι → DR K X.V) :
    (X.columns .dr K c).det = (X.columns .dr K d).det * i₀ (d.det c) := by
  have h : X.columns .dr K c =
      X.columns .dr K d * (i₀).mapMatrix (d.toMatrix c) :=
    Matrix.ext_col fun _ => X.col_repr .dr K d _
  rw [h, det_mul, ← RingHom.map_det, Basis.det_apply]

variable {n : ℤ} (P : CRep.Pair X.V X.V (tateQ ℚ_[p] p n))
    (J : Matrix ι ι ℚ_[p])
    (hJ : ∀ x y, P.map x y = x ⬝ᵥ J *ᵥ y)
include hJ

lemma per_coordinates (x y : Periods p X.V) :
    P.per K x y = Periods.col p x ⬝ᵥ (i₀).mapMatrix J *ᵥ Periods.col p y := by
  induction x using Periods.induction with
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_dotProduct]
  | term c x =>
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_dotProduct]
    congr 1
    induction y using Periods.induction with
    | add a b ha hb =>
      rw [map_add, ha, hb, map_add, mulVec_add, dotProduct_add]
    | term d y =>
      rw [map_smul, map_smul, mulVec_smul, dotProduct_smul]
      rw [P.per_pure_left K, Periods.pure_apply, hJ, (i₀).map_dotProduct]
      have h : i₀ ∘ (J *ᵥ y) = (i₀).mapMatrix J *ᵥ (i₀ ∘ y) :=
        funext ((i₀).map_mulVec _ _)
      rw [Periods.col_pure x, Periods.col_pure y, h]

lemma dr_gram (d : ι → DR K X.V) :
    i₀ (Matrix.of fun a b => P.dr K (d a) (d b)).det =
      (t ^ n)^Fintype.card ι * i₀ J.det * (X.columns .dr K d).det ^ 2 := by
  let C := X.columns .dr K d
  have h : (i₀).mapMatrix (Matrix.of fun a b => P.dr K (d a) (d b)) =
      (t ^ n) • (Cᵀ * ((i₀).mapMatrix J * C)) := by
    ext a b
    change i₀ (P.dr K (d a) (d b)) = (t ^ n) * _
    rw [P.algebraMap_dr K, X.per_coordinates P J hJ, mul_comm]
    rfl
  rw [RingHom.map_det, h, det_smul, det_mul, det_mul, det_transpose, ← RingHom.map_det]
  dsimp only [C]
  ring

omit hJ
open _root_.CategoryTheory CategoryTheory

/-- Twisting respects determinant-normalized bases. -/
lemma det_twisted (Y : MatRep ℤ_[p] (Gp p) ι)
    (m : ℕ) (e : X.V.tateTwist p m ≅ Y.V)
    (he : ∀ x, e.hom x = x)
    (b : Basis ι k (DR K X.V)) (d : Basis ι k (DR K Y.V)) (s : ℕ)
    (hb : (X.columns .dr K b).det * t ^ s = 1)
    (hd : (Y.columns .dr K d).det * t ^ (Fintype.card ι * m + s) = 1) :
    ((b.map (DR.twist K X.V m)).map (D.mapIso .dr K e)).det d = 1 := by
  let c := (b.map (DR.twist K X.V m)).map (D.mapIso .dr K e)
  have h : Y.columns .dr K c = (t ^ (-(m : ℤ))) • X.columns .dr K b := by
    have move x : (D.mapIso .dr K e x).val = x.val := by
      ext l
      change x.val (l.comp e.hom.hom) = x.val l
      rw [show l.comp e.hom.hom = l from LinearMap.ext fun y => congrArg l (he y)]
    apply Matrix.ext_col
    intro j
    change Periods.col p (c j).val = (t ^ (-(m : ℤ))) • Periods.col p (b j).val
    dsimp only [c]
    rw [Basis.map_apply, Basis.map_apply]
    rw [move, DR.twist, D.val_twist, map_smul]
  have hc : (Y.columns .dr K c).det * t ^ (Fintype.card ι * m + s) = 1 := by
    rw [h, det_smul, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm m, pow_add,
      mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero _ (BDR.t_ne_zero p)), hb, one_mul]
  rw [Y.columns_det c d, mul_right_comm, hc, one_mul] at hd
  exact (i₀).injective (hd.trans (map_one _).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
