module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CabinSing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Flight

/-!
# Cycle coordinates for chips of H¹(E)(n+1)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Plate Mesh Sing
open scoped TensorProduct

variable (E : EC ℚ)

open scoped Analytic

local notation "here" => arch (placeQ ())

private theorem coord_map (K : Type) [Field K] [CharZero K] (x) :
    BC.col ℚ K E.cofShape ((E.fetchEquiv here ℚ).toLinearMap.baseChange K x) =
      E.fetch here K (inflateN (E.pt here) K 1 x).val := by
  induction x with
  | add x y hx hy => simp [hx,hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, inflateN_tmul]
    change _ = E.fetch here K (a • bCoeff _ _ x.val)
    rw [fetch_smul,fetch_bCoeff]
    funext i
    rw [BC.col_tmul]
    rfl

private theorem shift_eq (A : P4.Coeff) (n : ℕ) (ℓ g) :
    (A.shift n).actQ ℓ g = Mesh.cycl ℓ g ^ n • A.actQ ℓ g := by
  rw [P4.Coeff.actQ_apply,P4.Coeff.shift_act,P4.Coeff.actQ_apply]
  ext
  simp [Mesh.cycl_apply]

/-- Cycle coordinates of H¹(n+1). -/
def coordinates (n : ℕ) :
    (E.qp.cordOne.twist (↑(n+1 : ℕ))).Coordinates (E.cof.shift n) where
  coord := E.fetchEquiv here ℚ
  equivariant ℓ g x := by
    let K := ℚ_[ℓ]
    have hy : Mesh.cycl ℓ g ^ (↑(n+1 : ℕ) : ℤ) *
        ((Plate.cycl K g)⁻¹).val = Mesh.cycl ℓ g ^ n := by
      rw [Units.val_inv_eq_inv_val]
      change _ * (Mesh.cycl ℓ g)⁻¹ = _
      rw [zpow_natCast,pow_succ,mul_inv_cancel_right₀ (Mesh.cycl_ne_zero ℓ g)]

    erw [coord_map E,coord_map E, shift_eq, Matrix.smul_mulVec,
      (((E.qp.cordNQ_honest 1).flight ℓ g).twist (↑(n+1 : ℕ))).eq,
      LinearMap.smul_apply, map_smul, E.qp.inflateN_cordNQ_gal]
    erw [fetch_smul, fetch_gact (f := algebraMap ℤ_[ℓ] K),
      smul_smul,hy]
    rfl

theorem coordinates_send (n : ℕ) (K : Type) [Field K] [CharZero K] (x) :
    (E.coordinates n).send K x = E.fetch here K (inflateN (E.pt here) K 1 x).val := by
  rw [Cord.Coordinates.send_def]
  exact E.coord_map K x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
