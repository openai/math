module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.InkRaw

/-!
# Smooth periods of regular forms on affines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open Sing
open scoped BSD.Common.Analytic

variable {d : ℕ}
local notation "q" => qbarComplex.toRingHom

/-- Every Betti class is a period, over ℂ. -/
theorem exists_period_ink (X : QP ℂ) [X.space.Aff]
    (w : Betti (X.pt (.id ℂ)) ℂ) (hw : (Betti (X.pt (.id ℂ)) ℂ).Deg d w) :
    ∃ e : X.space.DExpr d, e.Closed ∧
      (X.scene (.id ℂ)).period (X.ink (.id ℂ) e) = w := by
  exact X.exists_period_ink' w hw

/-- For a variety over algebraic numbers, the classes defined over algebraic numbers
on the de Rham side of the comparison: exactly periods of regular forms.  -/
theorem period_ink_Qbar (X : QP Qbar) [X.space.Aff]
    (w : Betti (X.pt q) ℂ) :
    (∃ e : X.space.DExpr d, e.Closed ∧ (X.scene q).period (X.ink q e) = w) ↔
      ∃ x ∈ (X.realizeN (.id Qbar) d).D, (Sing.inflateN (X.pt q) ℂ d x).val = w := by
  exact X.period_ink_Qbar' w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
