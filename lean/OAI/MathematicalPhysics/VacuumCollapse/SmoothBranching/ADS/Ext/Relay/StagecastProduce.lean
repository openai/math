module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber

/-!
# Producing the license

A criterion in terms of the pose and pair checks.

`Producer` assembles the checks for any weather for which
we have done the tests. These boil down to particular
criteria in the geometry before making staves. For
`Single`, `Double` see `Spark.Criteria` (for `Pledge` see
`Era`). For `Jacket` see `Tailor`. There is no need
to do pose tests separately on ordinary width probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [Press] [Head]

namespace Order
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- A valid cell actually called in this order. -/
structure Called (o : Order) (d : Bool) (a : Take) : Prop extends a.At (o.e.day d) o.toll where
  outer : a.cell ∈ (o.lot d).outer
  crop : a.crop = (o.lot d).survey.crop
  short : a.short = (o.lot d).short

/-- The tests that will license this order. -/
structure Lit (o : Order) (P : Tabs.Weather (Fin 3)) : Prop where
  token {d a} : o.Called d a → a.role = .fly → ∀ e,
    Passport.Token o.toll (Passport.ruling (a.booth o.toll).stave e)
  single {d a} : o.Called d a → Spark.Covers P o.toll.charge
    (fun v x => Spark.Single o.toll.wide ((a.booth o.toll).pull v) x)
  lining {d a} : o.Called d a → a.Dummy ∨
    ((∀ v, a.Clad o.toll v) ∧ o.toll.cap ≠ 0 ∧ Spark.Covers P o.toll.charge
      (fun v x => Jacket o.toll.wide ((a.booth o.toll).pull v) x))
  double {d a d' b} : o.Called d a → o.Called d' b →
    Versus o.e d a d' b →
      ∀ i, ∃ B,
        Pledge (a.costume o.toll) (b.costume o.toll) i B ∧
        Spark.Covers P o.toll.charge (fun v x =>
          Spark.Double o.toll.wide ((a.booth o.toll).pull v) ((b.booth o.toll).pull v)
            i (B.pull (fun u => v u 2)) x)

end Order

class Producer : Prop where
  cast [AlmanacTables] [Zoom] [Desk] [Calendar] [D.Geo.Widget] [T.Disk.Engine]
      {p : Province} {o : Order} {d x} :
    p.OK → o.OK p → x ∈ (o.lot d).outer → ∃ a, o.Called d a ∧ x = a.cell ∧
      (o.e.day d).b.stave (o.lot d).survey x = a.stave
  give [AlmanacTables] [Zoom] [Desk] [Calendar] [D.Geo.Widget] [T.Disk.Engine]
      {p : Province} {o : Order} {P} :
    p.OK → o.OK p → o.Lit P → o.Given p P
  treaty :
    (∀ [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {o : Order} {P},
      p.OK → o.OK p → o.Aware P → o.Lit P) → Treaty

/-- Lighting up in the sharp weather. -/
class Gaslamp : Prop where
  awake [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {o : Order} {P} :
    p.OK → o.OK p → o.Aware P → o.Lit P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
