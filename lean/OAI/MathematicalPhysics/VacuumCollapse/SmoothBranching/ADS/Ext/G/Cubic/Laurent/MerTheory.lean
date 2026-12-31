module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain

/-!
# Laurent: Meromorphic propagation interface

The cavity between samples is filled analytically. In the construction
of a `Packet`, we already know we have solutions *at the samples*. We
use uniqueness there (in a narrow width) and existence between them
(wide width) to prove the continuation property. No prolongation of an
arbitrary hyperfinite family of solutions is required.

This file specifies the results, including:
* meromorphic orders in the dilation variable (`sings_*`);
* exact and priced Bianchi effects for the pure leg sources;
* optical cancellation given improved metric order.

The estimates below are deliberately loose. In particular our
propagation doesn't need any advantageous grade. The crude poles here are
the *starting point* for analyses of wall grade and gauge corrections.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc
open scoped FastInstances Matrix
sb_fix_matrix
open scoped FastAdd

namespace Packet

open Probe Tint

variable [Zoom] {d : Day} (p : Packet d)

/-- Leg obstruction tensor before gauge adjustments. -/
def current (s : Bool) (j : K) (x : KV 4) :=
  Feed.triple (fun g => WAction.B omega g x) d.g
    (fun i => ((p.r j).leg i s).g) (fun i => ((p.r j).pair i s s).g)

def divergence (s : Bool) (j : K) :=
  resDiv omega (wash d.g) (p.current s j)

/-- A conditional input for optical cancellation. On the ordinary
metric legs evaluated at the optical seats, we ask for order zero. -/
def RegularSeats : Prop :=
  ∀ w : Word, w.Pure → Sings p.S p.reel.pad 0 (fun j x => p.phase w j (d.booth.seat x))
    (fun j x => (p.reply w j).g (d.booth.seat x))

structure Mer : Prop where
  sings_y (w) : Sings p.S p.yard.pad (-100) (p.phase w) (fun j => (p.reply w j).y)
  sings_m (w) : Sings p.S p.yard.pad (-100) (p.phase w) (fun j => (p.reply w j).m)
  sings_g (w : Word) (hw : w.Pure ∨ w = .soft) :
    Sings p.S p.ice.pad (-100) (p.phase w) (fun j => (p.reply w j).g)

  E_zero {j} (hj : j ∈ p.S.set) (w : Word) (hw : w.Pure) {x} (hx : x ∈ Yard) :
    (p.reply w j).E x = 0
  div_zero {j} (hj : j ∈ p.S.set) (s) {x} (hx : x ∈ Yard) :
    p.divergence s j x = 0
  div_price {j} (hj : j ∈ p.S.set) (s) {x} (hx : x ∈ p.ice.s) :
    Price (0.85 * (d.k : ℝ)) (p.divergence s j x)

  optical (h : p.RegularSeats) {x} (hx : x ∈ p.reel.s) :
    peek p.S (-2) (fun j => (p.r j).soft.O x) = 0

end Packet

class MerTheory : Prop where
  mer [Zoom] {d : Day} (p : Packet d) : p.Mer

namespace Packet
export MerTheory (mer)
end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
