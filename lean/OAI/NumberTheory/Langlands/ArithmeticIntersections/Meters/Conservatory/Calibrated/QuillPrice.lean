module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Breath

/-!
# Vertical old price for resonating ports at every finite station
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Patchwork
open scoped Ac PF.PrimeCentral

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {c : Conservatory B} {p : Nat.Primes}
variable [BFSingAPI (B.prime p).Tors] [LMS.RevalueAPI.{0}]

namespace Conservatory.Calibrated

open Analysis.Langlands Probability.Langlands

theorem vertical (cal : c.Calibrated) (s) (u : c.space p s)
    (A : Row B.R.B) (a b : Crate (B.prime p) A.bdl)
    {i o} (hi : a.Rings i) (ho : b.Hears o) {J : ℝ} (hJ : 0 < J) :
    ((c.X s).localD p u).through (scale s * J) (i.f ≫ₐ o.f) =
      ↑(scale s * (J * Real.log
        (A.dim * thermalZ (breath (((c.X s).world p).eval u) a.x b.x) J))) := by
  let e := ((c.X s).world p).eval u
  have h : ((c.X s).localD p u).through (scale s * J) (i.f ≫ₐ o.f) =
      wExtend (↑(scale s) * thermal ((B.prime p).singLaw e (i.f ≫ₐ o.f)) J) := by
    have t := ((cal.prices s).loc (PF.post B p) u hi.ok ho.ok 0 0 (i.f ≫ₐ o.f)).cost
      (mul_pos (scale_pos s) hJ).le
    rw [sub_zero, mul_div_cancel_left₀ _ (scale_pos s).ne'] at t
    exact congrArg wExtend t
  have near (x : (B.prime p).Lat A.bdl) : IsScalarBound 0 x :=
    let ⟨_, _, l, r⟩ := x.near
    .of_le l r
  obtain ⟨_, l, r⟩ := (near b.x).symm.trans (near a.x)
  rw [h, breath_crate _ _ _ hi ho,
    (breath_boxed e l r).thermal_smul A.dim_pos hJ,
    ← WithBot.coe_mul, wExtend_coe]

end Conservatory.Calibrated
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
