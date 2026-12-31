module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm

/-!
# Bridge kinematics

Angular estimates used for crossing and for scanning.

The bridge launches (including on each mating strip)
give rays whose axial inclinations can be described quite
simply: each cell has a particular fixed target, honored
with high precision, for the ratio of axial to temporal
momentum. These inclinations are also significantly
separated between cells. This criterion is used at every
visible portion of a wing; the phase symbol is controlled
there as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL Silo
open scoped Matrix

variable [Grain]

/-- Pointwise test. -/
structure Bodkin [Zoom] (s : K) (x : KV 4) (g : Geod.Mat4 K)
    (v k : KV 4) (target : ℝ) : Prop where
  frame : Heng.Frame s x g
  ray : Heng.Ray g v
  time : |v 0| ∈ Set.Icc 4 6
  peg : |Heng.peg x g v - K.real target| ≤ K.real (Grain.p ^ 20)
  radial : |AxK.dr x ⬝ᵥ Heng.dir v| ≤ 1e9 * s
  symbol : Cart.size ((-9 / v 0) • k - g *ᵥ Heng.dir v) ≤ K.real (Grain.p ^ 20)

variable [Request] [Design] [Forecast] [PiecerAll]

/-- On the wing. -/
def Aimed [Zoom] (a : Take) (target : ℝ) : Prop :=
  ∀ ⦃v e b⦄,
    let f := a.half e v
    let x := f.win.pos b
    0 < f.ink b →
      Bodkin a.b.hall.s x (a.b.nom v x) (f.guide.heading b) (f.grad b) target

variable [Block] [Aperture] [Vista] [Bell] [Rider]

class Kinematics : Prop where
  ray [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → a.role = .bridge ∨ a.role = .mate →
    ∃ t ∈ Set.Icc 2.5 2.7, Aimed a t
  pair [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a b : Take} :
    p.OK → a.Valid p → a.role = .bridge ∨ a.role = .mate →
    b.Valid p → b.role = .bridge ∨ b.role = .mate →
    a.cell ≠ b.cell →
    ∃ t u, Aimed a t ∧ Aimed b u ∧ Grain.p ^ 7 ≤ |t - u|

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
