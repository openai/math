module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSlotBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Criteria for ordinary checkpoint programs

Two criteria at a brochure:

* Essentially regularity, price and symmetry. Can also test against
  a specially selected ledger slice (e.g., all the data specialized
  at spectator zero). The program has the indicated admissibility
  and periods in its own parameter.
* The extra criterion for starting correction passes: reserved
  batches and an exact silence condition on solo drives. Stated here
  only for ordinary photos of the current year; we use blank programs
  on the faster packets (next preparation).

Both are for use at `full` packet placement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Zoom]

variable (b : Brochure)

local notation "lanes" => Pen.Print.staff b.slip.page
local notation "here" => cells b.hall.lane Survey.full

/-- Regularity and cost, conjugation, tiling and periods. -/
structure PreClasp (ν : K → K) (f : K → Coat K KC) : Prop where
  ready (i) (hi : i ∈ here) (v : K) :
    Coat.Ready lanes b.slip.year (b.stave .full i (ν v)).tiled (fun u => f u i)
  round (i) (hi : i ∈ here) (v dv t) :
    Round b.slip.time.inherited b.slip.time.slow dv t →
    Coat.Moves lanes (f v i) (f (v+dv) i) (· + Pi.single 0 t)
  spin (i) (hi : i ∈ here) (v θ) :
    IntK (b.hall.mz * θ / (2*K.pi)) →
    Coat.Moves lanes (f v i) (f v i) (AxK.rot θ)

omit [Relay.Loom] in
theorem PreClasp.zero (ν : K → K) : PreClasp b ν 0 where
  ready _ _ _ := .zero _ _ _
  round _ _ _ _ _ _ := .zero _ _
  spin _ _ _ _ _ := .zero _ _

/-- Additional criterion for use in the passes. -/
structure PreDrive (f : K → Coat K KC) : Prop where
  reserve (i) (hi : i ∈ here) (v : K) (l : (lanes).Lane) :
    15 * b.slip.year.steps ≤ ((lanes).batch l).2.val →
    ((lanes).batch l).2.val < 30 * b.slip.year.steps →
    f v i l = 0
  silent (i) (hi : i ∈ here) (v : K) (e z q) :
    let stave := b.stave .full i v
    let w := stave.wing e
    let x := w.hit z q
    stave.Face e z q →
    b.hall.Scan b.slip.X 0.03 x →
    b.through ((i.rank.val : ℤ) - 1) v x ≤ 0.96 →
    0.45 ≤ w.canvas q →
    ∀ (l : (lanes).Lane), (lanes).solo l = true → ∀ σ,
      difZ (fun t => f v i l e σ (z, w.chart.pos (q.1,t))) q.2 1 = 0

theorem PreDrive.zero : PreDrive b 0 where
  reserve _ _ _ _ _ _ := rfl
  silent _ _ _ _ _ q := by
    intros
    exact difZ_const 0 _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
