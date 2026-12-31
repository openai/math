module

public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.AlgebraicGeometry.Langlands.Berk.Punctured
import OAI.AlgebraicGeometry.Langlands.Berk.Complete
import OAI.AlgebraicGeometry.Langlands.Stability.AffinoidClosure
import OAI.ArithmeticGeometry.Langlands.CpUnram
import OAI.NumberTheory.Langlands.ResidueGal

/-!
# Punctured charts over the tilt of Cp

Like `Cp` for the stronger chart theorem; also closing dependencies here.
-/

public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

open ArithmeticGeometry.Langlands NumberTheory.Langlands

theorem punctured_tilt (p : ℕ) [Fact p.Prime] :
    PuncturedCurves (Tilt p (Cp p)) := by
  let K := Tilt p (Cp p)
  let k := resField K
  let : Algebra k K := ((unitBall K).subtype.comp (CpUnram.resLift p)).toAlgebra
  have h : Stability.Represents k K := by
    refine ⟨fun _ hx => CpUnram.norm_resLift p hx, fun x hx => ?_⟩
    let y : unitBall K := ⟨x, hx⟩
    refine ⟨unitBall.residue K y, ?_⟩
    change ‖y - CpUnram.resLift p (unitBall.residue K y)‖ < 1
    rw [← unitBall.residue_eq_zero, map_sub, CpUnram.residue_resLift, sub_self]
  intro A _ _ _ _ _ x c
  exact punctured_of_stability p Stability.curveThm h (CpUnram.periodic p) c

end OAI.AlgebraicGeometry.Langlands.Berk
