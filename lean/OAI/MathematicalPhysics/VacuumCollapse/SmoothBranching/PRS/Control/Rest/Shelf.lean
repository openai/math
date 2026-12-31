module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.RimSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteBeaconReply

/-!
# Closing on the patched metric

We take the patched oscillatory fields in global Cartesian variables.
They are priced and solve the Bank acceleration equation *outside*
the exterior (viz. explicitly on the pieces through foci). We also
take finished histories, evaluated to all orders. From these we can
invoke Rim's closing at the decoded metric. In the case of linear
jobs this gives a soft reply.

The missing equation on the exterior piece is recovered using
the WKB deletion identity and its variation as in PRS III. The rest
involves gauge, stress and linearized conversions for the solver of IV.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl WJ House Optic Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

def strip (s : Site) (y : V 4) : Prop :=
  rad (sp y) ≤ 0.125 ∧ y 0 ∈ Icc 0 s.period

def stage (s : Site) (b : Bool) (y : V 4) (x : Film) (u : Fabric) :=
  (s.mint.param b x.β (-x.j) y, j2 (u ∘ putAt b) y)

def dstage (b : Bool) (y : V 4) (x : Film) (u : Fabric) :=
  (Bank.dp b x.β (-x.j) y, j2 (u ∘ putAt b) y)

/-- Patched oscillatory field in Bank variables. -/
structure Item (w : Theater) (d : Hy Games.Gain) (x : Hy Film) (u : Hy Fabric) : Prop where
  proper : Proper w .run d
  rate (n : ℕ) : Rate w .run d n 0 (fun _ => x)
  cam : Ev (EqOn u (cam w.site x) w.site.exterior)
  echo : Ev (Echo w.site.ticks u)
  smooth : Ev (IsCd ∞ u)
  poly : CdPoly w.site.K u
  small (z : Hy (V 4)) : ‖u z‖ ≺[w.scale.sub] 1
  weather : ∃ R, w.desk.WeightOK R ∧ Brick.Cuff w.box R ∧ w.desk.Gust (w.site.mint.metric u) R
  interior (b : Bool) (y : Hy (V 4)) : Ev (strip w.site y ∧ putAt b y ∉ w.site.exterior) →
    ‖Bank.form.resid (stage w.site b y x u)‖ ≺[w.scale.poly] 1

/-- Patched linear variation. -/
structure Service (w : Theater) (d : Hy Games.Gain) (x : Hy Film) (u : Hy Fabric)
    (j : Job) (v : Hy (Duo Film)) (h : Hy (Duo Fabric)) : Prop where
  valid : j.Valid w d
  rate (n : ℕ) : Rate w (.reply j) d n x v
  cam (i : Bool) : Ev (EqOn (h i) (dcam w.site x (v i)) w.site.exterior)
  twist : Ev (Twist w.site j.z X h)
  shape : j.pin → Ev (∀ i z, z ∉ zone j.side 0.12 → h i z = 0)
  smooth (i : Bool) : Ev (IsCd ∞ (h i))
  jets (i b : Bool) (y : Hy (V 4)) : Ev (strip w.site y) → CJ w.scale.poly 1 (h i) (putAt b y)
  poly (i : Bool) : ¬j.pin → CdPoly w.site.K (h i)
  interior (i b : Bool) (y : Hy (V 4)) : (j.pin → b = j.side) →
    Ev (strip w.site y ∧ putAt b y ∉ w.site.exterior) →
      ‖fderiv ℝ Bank.form.resid (stage w.site b y x u) (dstage b y (v i) (h i)) -
        ((w.scale.a^4 • j.f + w.site.post j.side j.z j.band (knob v)) i (putAt b y))‖ ≺[w.scale.poly] 1

class ShelfAPI : Prop where
  last {w : Theater} {d : Hy Games.Gain} {x : Hy Film} {u : Hy Fabric} :
    Item w d x u → Rim.Last w d (w.site.mint.metric u) x
  dealt {w : Theater} {d : Hy Games.Gain} {x : Hy Film} {u : Hy Fabric}
      {j : Job} {v : Hy (Duo Film)} {h : Hy (Duo Fabric)} :
    Item w d x u → Service w d x u j v h → j.Dealt w (w.site.mint.metric u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest
