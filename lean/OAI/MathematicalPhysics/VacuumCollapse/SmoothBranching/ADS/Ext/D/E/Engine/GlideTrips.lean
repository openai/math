module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# Symmetry and causality in an honest office

This is the bridge from geometry and operator certificates of an
office to symmetry and causality of actual runs. We allow different
grammars on the two sides. Context: ADS `dann`, F D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

public section

open ZoomCalc Place

class TourTheory [Request] [Design] [Forecast] [E.Size] [Charter] : Prop where
  tour [Zoom] {i z o} : Office.Honest i z o → o.Tour

namespace Office.Honest
export TourTheory (tour)
end Office.Honest

namespace Office.Tour

-- This certification only sees the furnace through its oracle.

private theorem done_of_oracle [Zoom] {i : Type} [Finite i]
    {h : Hearth i} {f f' : Furnace i} {l g y}
    (d : h.Done f l g y) (e : f.oracle = f'.oracle) : h.Done f' l g y :=
  ⟨⟨d.metric.1, by rw [← e]; exact d.metric.2⟩, d.has, d.symm,
    by rw [← e]; exact d.price⟩

variable [Request] [Design] [Forecast] [E.Size] [Zoom]
variable [VentTheory] {b : Book} {o : Office b} {l : Load} {t t' : Ret}

theorem finish {A P A' P' g y g' y'} (h : o.Tour) (hw : o.rig.Warm)
    (S : o.rig.Room l A P) (d : (o.rig.hearth A P).Done (o.rig.furnace t) l g y)
    (S' : o.rig.Room l A' P') (d' : (o.rig.hearth A' P').Done (o.rig.furnace t') l g' y') :
    o.Exchange l g y (o.rig.finish l g y) g' y' (o.rig.finish l g' y') := by
  have d'' : (o.rig.hearth A' P').Done (o.rig.furnace t) l g' y' :=
    done_of_oracle d' (Eq.refl o.rig.oracle)
  exact {
    around e pos hc := hw.finish_match S S' (h.servo e pos hc l) d d''
    inside hu hw' e := hw.finish_match S S' (h.local_servo hu hw' e) d d''
  }

theorem finish_self {A P g y} (h : o.Tour) (hw : o.rig.Warm)
    (S : o.rig.Room l A P) (d : (o.rig.hearth A P).Done (o.rig.furnace t) l g y) :
    o.Exchange l g y (o.rig.finish l g y) g y (o.rig.finish l g y) :=
  h.finish hw S d S d

variable [Axis.Theory]

theorem solve {A P A' P' k k'} (h : o.Tour) (hs : o.rig.Sound)
    (S : o.rig.Place l A P t) (d : (o.rig.hearth A P).Paid (o.rig.furnace t) l k)
    (S' : o.rig.Place l A' P' t) (d' : (o.rig.hearth A' P').Paid (o.rig.furnace t) l k') :
    o.Exchange .full k.1 k.2 (o.rig.solve t l k) k'.1 k'.2 (o.rig.solve t l k') where
  around e pos hc := hs.solve_match S S' (h.servo e pos hc l)
    (Rig.check_of_opsLink ((h.turns e.axial).opsLink ..)) d d'
  inside hu hw e := hs.solve_match S S' (h.local_servo hu.of_full hw e)
    (Rig.check_of_opsLink ((h.local_turns hu hw).opsLink ..)) d d'

theorem solve_self {A P k} (h : o.Tour) (hs : o.rig.Sound)
    (S : o.rig.Place l A P t) (d : (o.rig.hearth A P).Paid (o.rig.furnace t) l k) :
    o.Exchange .full k.1 k.2 (o.rig.solve t l k) k.1 k.2 (o.rig.solve t l k) :=
  h.solve hs S d S d

end Office.Tour

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
