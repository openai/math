module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Motion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HodgeActual
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalHodge
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ComponentTrace
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Spread
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Mobile
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Specialization
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Frobenius
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Component
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.FiniteField
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Good
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Panels
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.EtaleAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Period
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine.SpineGlobal

/-!
# Global étale closure

Assembly from upstream inputs.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Actual

open NumberTheory.Langlands

open scoped Period.Canonical
attribute [local instance] etaleCohomology deRhamHodgeTrace

set_option autoImplicit false

section

open scoped ArithmeticGeometry.Langlands.FF.Canonical

attribute [local instance]
  concrete
  Spine.properBC Spine.properAdic Spine.wheelLaws RAdic.existsLaws
  Spine.affineSpreadLaw Spine.spreadProper Spine.lefschetzAPI
  Spine.concert Spine.upperWeights Spine.cmpAPI
  deRhamHodge

set_option backward.isDefEq.respectTransparency.types false in
private theorem panelComparison : PanelComparison where
  compare p _ X i := by
    obtain ⟨B⟩ := Period.CmpAPI.bridge p
    let h := HTheory.sp_var X
    obtain ⟨P,e⟩ := panel_of_extended p (DR.layers X.obj i)
      (Cohomology.space p i X.obj.left) (B.cmp h i)
      (B.bijective h i) (B.finite h i) (DR.Fil X.obj i)
      (fun n => by simp [DR.layers]) (B.filtered_iff h i)
    refine ⟨P, fun g f w x => ?_⟩
    rw [e,e]
    exact B.natural h h g f w i x

attribute [local instance] panelComparison

public theorem spread : Var.Spread := by
  exact Var.spread

public theorem finiteDimensionality : FiniteDimensionality := by
  exact Var.finiteDimensionality

attribute [local instance] spread finiteDimensionality

public theorem componentTrace : ComponentTrace := by
  exact componentTraceOf

public theorem mobile : Var.Mobile := by
  exact Var.mobile

attribute [local instance] mobile

public theorem geometricBC : Var.GeometricBC := by
  exact Var.geometricBC

attribute [local instance] geometricBC

attribute [local instance]
  Var.hasSpecializations
  Var.semilinearLefschetz Var.weilDual Var.weilUpper Var.weilPure
  Var.weilAlternating Var.weilTrace

public theorem globalPure : GlobalPure := by
  exact Var.globalPure

public theorem globalTrace : GlobalTrace := by
  exact Var.globalTrace

public theorem hodgeFinite {F : Type} [Field F] [CharZero F]
    (X : Var F) (i : ℕ) (p : ℕ) [Fact p.Prime] (τ : F →+* QpBar p) :
    FiniteDimensional F (DR.layers X.obj i).V := by
  exact X.finite_hodge p i τ

public theorem globalHodge : GlobalHodge := by
  exact Var.globalHodge

public theorem globalGeometric : GlobalGeometric := by
  exact Var.globalGeometric (fun X l _ i => X.finitely_ramified l i)

public theorem localGeo {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (X : Var K)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (X.rep p n).LocalGeometric := by
  exact X.local_geo p n

end

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Actual
