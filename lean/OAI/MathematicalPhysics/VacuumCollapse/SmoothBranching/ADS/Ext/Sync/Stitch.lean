module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Core

/-!
# A physical correction, one wing

ADS breact neutral changes with a physical request already split.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Credit Pass

namespace Stitch

variable [Request] [Design] [Forecast] [Zoom]

/-- Width for the whole kit. -/
abbrev payday (e : Venue) (i : Fin e.y.steps) : Lease :=
  ⟨e.y.uRich, radial e.y e.j (i.val+1), i.val+1, fun _ => ∅⟩

/-- Physical task met with a kit and a soft contribution. In particular
`optic`: this has negligible optical head on the tested momenta. -/
structure Sold [Pen.Press] [Pen.Chief] (r : Tray) (e : Venue) (i : Fin e.y.steps)
    (d : ℝ) (w : e.Wings) (T : Dye) (k : WingKit e.y false) (m : Film) : Prop where
  issued : e.Issued (payday e i) i d false w k
  screened (v) : e.Screened w v {x | (v, x) ∉ r.safe} k
  idles {v x} : r.waste (v, x) ≤ 0.1 → e.Idles w v x k
  soft : Soft e.group (payday e i).S (softWage e.y d) m
  safe {v x} : m v x ≠ 0 → (v, x) ∈ r.safe
  physical {v x} : r.waste (v, x) ≤ 0.1 → Price (d + 2*e.y.x)
    ((e.wingHead i false w k + e.linear m).1 v x - T.mean.cx v x)
  optic {v x P} : ((v, x), P) ∈ r.query → Price (d + 2*e.y.x)
    ((e.wingHead i false w k + e.linear m).2 v (x, ray e v x P))

end Stitch

class StitchTheory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] : Prop where
  sell : ∀ [Zoom] {r : Tray} {e : Venue} {i d w} {F : Spool} {T : Dye},
    r.OK e → e.OK → 52 * e.y.p e.j ≤ d →
    F.Works r e w → T.Good r e i d w F →
    ∃ k m, Stitch.Sold r e i d w T k m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync
