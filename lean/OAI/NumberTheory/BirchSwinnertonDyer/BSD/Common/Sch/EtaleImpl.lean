module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.PowerSeries.Substitution

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Tangent

/-!
# Parameter universality and étale criterion
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open scoped PowerSeries

namespace BSD.Common.Sch

variable {K : Type} [Field K] {X Y : Sch K} [X.IsCurve] [Y.IsCurve]

attribute [local instance] smooth_dim_curve

theorem Param.existsUnique_subst_impl {x : X.pts K} (p : X.Param x) (c : X.Arc)
    (h : X.center c = x) :
    ∃! a : K⟦X⟧, ∃ ha : PowerSeries.HasSubst a,
      X.mapPts (PowerSeries.substAlgHom ha) p.arc = c := by
  exact p.solve c h

theorem NatHom.etale_iff_impl [IsAlgClosed K] (f : X ⟶ Y) {V W : Sch K}
    (g : V ⟶ W) (i : V ⟶ X) (j : W ⟶ Y)
    (hi : IsOpenImmersion i.scheme.left) (hj : IsOpenImmersion j.scheme.left)
    (h : i ≫ f = g ≫ j) :
    Etale g.scheme.left ↔ ∀ x : V.pts K, f.ramification (i.onPts K x) = 1 := by
  exact f.etale_iff_smooth g i j hi hj h

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
