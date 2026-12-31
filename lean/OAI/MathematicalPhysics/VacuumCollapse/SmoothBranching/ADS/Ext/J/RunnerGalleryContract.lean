module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Operations

/-!
# Setting and welding the station charts

Construction interface for the junction geometry.

* After training of a stationary pilot in rig coordinates, build the room at
  the station. Its unscaled chart will agree with the last rig, with a new
  deployment in the chart of the final glider geometry.
* Pull in a quiet vacuum metric (stationary continuation for the next junction).
  Prepare a version in Gaussian gauge with the beacon, together with a version
  sewing back to that continuation.

All the coordinates in these constructions are over the zoom field. See
ADS `jbelt` / `janchor`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open Trainer (Mask)
open Anchor (Rack ceiling)

namespace Gallery

variable [Zoom] [Request] [Design] [Forecast]

/-- Room based on a rig after training. -/
def room (b : Rack) (m : Mask) (ann : Ann K) : Room where
  ann := ann
  pJ := b.spot.pJ
  len := b.spine.len
  deploy y := b.spine.transfer ann.toSpine (b.forward m y)
  fold q := b.backward m (ann.toSpine.transfer b.spine q)

/-- The stationary witness data needed to build a room. -/
structure Seed (b : Rack) (m : Mask) (ann : Ann K) (G : Rest) (w : ℝ) : Prop where
  rack : b.Valid
  trains : b.stage.Trains G w
  width : w ≤ ceiling b.p
  roads : b.Roads m (ceiling b.p)
  cold : Set.EqOn (b.importMetric m ann.gCart) G.g b.stage.Y
  regular : ann.Regular b.stage.seam
  x_lo : mon (b.p.fy b.p.w) / 2 ≤ ann.x b.spot.pJ
  x_hi : ann.x b.spot.pJ ≤ 2 * mon (b.p.fy b.p.w)
  chart : Anchor.Match b.p b.spot.pJ ann.toSpine b.spine
  close : Anchor.Close (b.Z (ceiling b.p)) (b.p.fy (1.6 * b.p.cost)) ann.gCart b.spine.gCart

/-- Report after building the room. -/
structure Built (b : Rack) (m : Mask) (ann : Ann K) (G : Rest) : Prop where
  proper : (room b m ann).Proper b.stage G
  hatched : (room b m ann).Hatched b.stage b.spine
  via : Set.EqOn (room b m ann).φ (b.via m) b.stage.Y
  jac : Set.EqOn (T.Glide.jac (room b m ann).φ) (T.Glide.jac (b.via m)) b.stage.Y

/-- Quiet metric weld. The price of agreement is in the *next* stage's units.
`ga` here is from that next stage. -/
structure Weld (r : Room) (s : Stage) (G : Rest) (z : Params) (ga b shh : Metric) : Prop where
  whisper : Room.Whisper s G b shh
  lamp : Soft.Lamp s G (z.fy (z.v 234)) (s.edge / s.α) b
  through {u : K4} : High (s.fy (0.31 * s.w)) (s.α * u 2) →
    Low (s.fy (1.04 * s.w)) (s.α * u 2) →
    Price (z.fy (z.v 233.99)) (dilate s.α shh u - r.pullG s ga u)

end Gallery

/-- Build rooms and weld quiet metrics at junction stations. -/
class GalleryTheory [Request] [Design] [Forecast] : Prop where
  build [Zoom] {b m ann G w} : Gallery.Seed b m ann G w → Gallery.Built b m ann G
  quiet [Zoom] {r : Room} {s : Stage} {G : Rest} {w : ℝ} {z : Params} {Λ : K} {ga : Metric} :
    r.Proper s G → s.Trains G w → w ≤ ceiling s.toParams →
    s.m.Next z.m → z.weight = s.fy (z.v 240) →
    Anchor.Charged z r.ann Λ ga → r.len ^ 2 * Λ = G.lam →
    ∃ b shh, Gallery.Weld r s G z ga b shh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
