module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Summing families of booth profiles

Closure under liftable summation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Atlas.Ready

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom] [GenericTheory] [IntegrationTheory]
  {b : Book} {a : Atlas b} {c : a.Cell} {n : Node b.page} {w : ℝ}

variable {A R : Type} [Reps A R] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {ι S : Type} [Reps ι S] [Tabular ι]

theorem tabInt {f : ι → Booth → A}
    (h : ∀ i, a.Ready c n w (f i)) (l : Lifts (Function.uncurry f)) :
    a.Ready c n w (fun z => ∫ᶻ i, f i z ∂tabZ ι) where
  lift := LiftsOn.tabInt
    (l.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (Set.mapsTo_univ ..))
  arc hz := arc_integralZ_finite
    (fun i _ => (h i).arc hz)
    (fun _ _ => l.comp (LiftsOn.id.pair (.const _)) (Set.mapsTo_univ ..))
  tie hz := tabInt_congr fun i => (h i).tie hz
  supp he := by
    by_contra hn
    exact he (tabInt_zero fun i => (h i).out hn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Atlas.Ready
