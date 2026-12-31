module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.Analysis.AsymptoticField.Periodic

/-!
# Rail chart tangents and flux geometry

In the stationary meridian frame here is the component calculation
for the cylindrical coordinate lines and their derivatives.
In particular `g` is the meridian Jacobian and is positive
throughout the width in use.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.EmissionCurve.Chart

open Analysis.AsymptoticField Set Filter FiberEquations
open scoped Matrix FastCol

variable [Scale]

def ex : AsymptoticVector3 := Pi.single 0 1
def ea : AsymptoticVector3 := Pi.single 1 1
def eh : AsymptoticVector3 := Pi.single 2 1

/-- Component on a line of fixed meridian and angle. -/
def line (r n : 𝓡 → 𝓡) (y : AsymptoticVector3) := r (y 0) + y 2 * n (y 0)

/-- Corresponding meridian derivative. -/
def slope (r n : 𝓡 → 𝓡) := line (dirDerivWithin univ 1 r) (dirDerivWithin univ 1 n)

variable [EmissionCurve] (y v : AsymptoticVector3)

def R := line r nr y
def Z := line z nz y
def er := slope r nr y
def ez := slope z nz y
def g := nr (y 0) * ez y - nz (y 0) * er y

theorem eq : chart y = ![R y * ccos (y 1), R y * csin (y 1), Z y] := rfl

omit [EmissionCurve] in
private theorem cd_line {r n : 𝓡 → 𝓡} (hr : Regular r) (hn : Regular n) :
    HasRegularDerivAlongAt y v (line r n) (v 0 * slope r n y + v 2 * n (y 0)) := by
  have h : HasRegularDerivAlongAt y v (fun y => y) v := .id
  have hx := (h.apply 0).of_eq (show v 0 = v 0 • 1 by simp)
  refine ((hx.after _ hr.atPoint).add
    ((h.apply 2).mul (hx.after _ hn.atPoint))).of_eq ?_
  unfold slope line
  rw [dirDerivWithin_smul_dir, dirDerivWithin_smul_dir, smul_eq_mul, smul_eq_mul]
  ring

variable [Params] [Props]

theorem R_bound {y : AsymptoticVector3} (hy : ‖y 2‖ < 1) :
    0 < R y ∧ ‖R y‖ = ‖r (y 0)‖ :=
  Track.radius hy _

theorem g_bound {y : AsymptoticVector3} (hy : ‖y 2‖ < 1) : 0 < g y ∧ ‖g y‖ = 1 := by
  let x := y 0
  let b := nr x * dirDerivWithin univ 1 nz x - nz x * dirDerivWithin univ 1 nr x
  have gr : g y = EmissionCurve.g x + y 2 * b := by
    dsimp [x, b, g, EmissionCurve.g, er, ez, slope, line]
    ring
  have rj := jet_nr x
  have zj := jet_nz x
  have d : 1 ∈ cap := norm_one.le.trans one_le_span
  have hb : ‖b‖ ≤ 1 :=
    ((rj.mul (zj.cd d)).sub (zj.mul (rj.cd d))).norm.trans (by simp)
  have m : ‖y 2 * b‖ < ‖EmissionCurve.g x‖ := by
    rw [norm_mul, norm_g]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt hy
  rw [gr, add_comm, um_add_eq_right m, norm_g]
  exact ⟨neg_lt_iff_pos_add.mp (abs_lt.mp (col_abs_lt (g_pos _).le m)).1, rfl⟩

theorem deriv :
    dirDerivWithin univ v chart y =
      ![(v 0 * er y + v 2 * nr (y 0)) * ccos (y 1) + R y * (-csin (y 1) * v 1),
        (v 0 * er y + v 2 * nr (y 0)) * csin (y 1) + R y * (ccos (y 1) * v 1),
        v 0 * ez y + v 2 * nz (y 0)] := by
  have h : HasRegularDerivAlongAt y v (fun y => y 1) (v 1) := HasRegularDerivAlongAt.id.apply 1
  have hr := cd_line y v regular_r regular_nr
  have hz := cd_line y v regular_z regular_nz
  exact ((hr.mul h.ccos).vecCons ((hr.mul h.csin).vecCons (hz.vecCons .vecEmpty))).eqn

theorem dx :
    dirDerivWithin univ ex chart y = ![er y * ccos (y 1), er y * csin (y 1), ez y] := by
  rw [deriv]
  simp [ex]

theorem dh :
    dirDerivWithin univ eh chart y = ![nr (y 0) * ccos (y 1), nr (y 0) * csin (y 1), nz (y 0)] := by
  rw [deriv]
  simp [eh]

theorem da :
    dirDerivWithin univ ea chart y = ![-(R y * csin (y 1)), R y * ccos (y 1), 0] := by
  rw [deriv]
  simp [ea]

section

omit [EmissionCurve] [Params] [Props]

private theorem dotBase (a p q : 𝓡) :
    v ⬝ᵥ ![p * ccos a, p * csin a, q] =
      p * (Trip.cyl a v).r + q * (Trip.cyl a v).z := by
  simpa only [Trip.cart, Trip.mk, Trip.r, Trip.z, Trip.a, mul_zero, add_zero,
    zero_mul, sub_zero, mul_comm _ p] using Trip.cart_dot a (.mk p q 0) v

private theorem dotArea (a p q r : 𝓡) :
    v ⬝ᵥ ![p * ccos a, p * csin a, q] ⨯₃ ![-(r * csin a), r * ccos a, 0] =
      r * (p * (Trip.cyl a v).z - q * (Trip.cyl a v).r) := by
  rw [cross_apply]
  simp [dotProduct, Fin.sum_univ_succ, Trip.r, Trip.z, Trip.cyl, Trip.mk]
  linear_combination v 2 * p * r * csin_sq_add_ccos_sq a

end

theorem dotX :
    v ⬝ᵥ dirDerivWithin univ ex chart y =
      er y * (Trip.cyl (y 1) v).r + ez y * (Trip.cyl (y 1) v).z := by
  rw [dx, dotBase]

theorem dotH :
    v ⬝ᵥ dirDerivWithin univ eh chart y =
      nr (y 0) * (Trip.cyl (y 1) v).r + nz (y 0) * (Trip.cyl (y 1) v).z := by
  rw [dh, dotBase]

theorem dotA :
    v ⬝ᵥ dirDerivWithin univ ea chart y = R y * (Trip.cyl (y 1) v).a := by
  rw [da]
  simpa only [Trip.cart, Trip.mk, Trip.r, Trip.z, Trip.a, mul_zero, zero_mul,
    zero_add, zero_sub, mul_comm _ (R y)] using Trip.cart_dot (y 1) (.mk 0 0 (R y)) v

theorem crossX :
    v ⬝ᵥ dirDerivWithin univ eh chart y ⨯₃ dirDerivWithin univ ea chart y =
      R y * (nr (y 0) * (Trip.cyl (y 1) v).z - nz (y 0) * (Trip.cyl (y 1) v).r) := by
  rw [dh, da, dotArea]

theorem crossH :
    v ⬝ᵥ dirDerivWithin univ ea chart y ⨯₃ dirDerivWithin univ ex chart y =
      R y * (ez y * (Trip.cyl (y 1) v).r - er y * (Trip.cyl (y 1) v).z) := by
  rw [← cross_anticomm, dotProduct_neg, dx, da, dotArea, ← mul_neg, neg_sub]

theorem crossA :
    v ⬝ᵥ dirDerivWithin univ ex chart y ⨯₃ dirDerivWithin univ eh chart y =
      g y * (Trip.cyl (y 1) v).a := by
  rw [dx, dh, cross_apply]
  simp [g, dotProduct, Fin.sum_univ_succ, Trip.a, Trip.cyl, Trip.mk]
  ring

end HarmonicTransfer.EmissionCurve.Chart

end

end OAI.MathematicalPhysics.NavierStokes
