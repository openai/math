module

public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
import OAI.ArithmeticGeometry.Langlands.CpUnram
import OAI.NumberTheory.Langlands.ResidueGal

/-!
# Charts over the tilt of Cp
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

open ArithmeticGeometry.Langlands NumberTheory.Langlands

theorem curves_tilt [CurvesAPI] (p : ℕ) [Fact p.Prime] : Curves (Tilt p (Cp p)) := by
  let K := Tilt p (Cp p)
  let k := resField K
  let : Algebra k K := ((unitBall K).subtype.comp (CpUnram.resLift p)).toAlgebra
  have h : Stability.Represents k K := by
    refine ⟨fun _ hx => CpUnram.norm_resLift p hx, fun x hx => ?_⟩
    let y : unitBall K := ⟨x, hx⟩
    refine ⟨unitBall.residue K y, ?_⟩
    change ‖y - CpUnram.resLift p (unitBall.residue K y)‖ < 1
    rw [← unitBall.residue_eq_zero, map_sub, CpUnram.residue_resLift, sub_self]
  exact (CurvesAPI.both (p := p) h (CpUnram.periodic p)).1

end OAI.AlgebraicGeometry.Langlands.Berk
