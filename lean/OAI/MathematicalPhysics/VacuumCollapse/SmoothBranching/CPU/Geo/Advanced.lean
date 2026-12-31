module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP

/-!
# Endpoint variations and relative spin on through legs

Additional through-flight conclusions for two calibration uses
(Hb4.3, Hb6.4 and Ci4). Here the two cuts are appointed, not
just any incident cuts: we can restrict to exact set-up
(in particular, at the ends, no shift of the mark).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
@[expose] public section
noncomputable section

open Hb Bichar Pass Ultra Param

local notation "ly" => Budget.level YY

/-- A bow certificate, here in the case of zero displacement of labels
(after accounting for slip). Our use is on appointed sashes. -/
structure CenteredBow [Scale] (r : Hy Reel) (b : Hy Bow) (x y : Hy Sash) : Prop where
  metric : Ev (b.g = r.clamp)
  src : Ev (b.src = x.face)
  dst : Ev (b.dst = y.face)
  duration : b.r 0 - b.l 0 - t * L ≲[ly] 1
  cross : Cross r x y
  delta : Ev (x.delta y r = 0)
  zero_src : Ev (x.face.phase x.face.center = 0)
  zero_dst : Ev (y.face.phase y.face.center = 0)
  full : FullBVP b 0 (hh ^ (t * r.rate))
  inner : Bow.Inner b 0.1289
  ratio : Bow.Ratio b

namespace Ripple

def left (x : ℝ) : Aim :=
  (tx 0 (x • Pi.single 0 1), 0)

def right (x : ℝ) : Aim :=
  (0, tx 0 (tx 0 (x • Pi.single 0 1)))

end Ripple

/-- First lateral variations at the ends. Their influence on
the ray decays into the leg; moreover, at the varied end,
the phase-space point looks like the wavefront data
also to first order. -/
structure Ripple (b : Hy Bow) : Prop where
  path_left (s : Hy ℝ) : Ev (s ∈ b.times 0) →
    ‖deriv (fun x => b.path (Ripple.left x) s) 0‖ ≲[ly] Real.exp (-0.4 * Λ * (s - b.l 0))
  path_right (s : Hy ℝ) : Ev (s ∈ b.times 0) →
    ‖deriv (fun x => b.path (Ripple.right x) s) 0‖ ≲[ly] Real.exp (-0.4 * Λ * (b.r 0 - s))
  label : deriv (fun x => b.u (Ripple.left x)) 0 ≺[ly] 1
  momentum_left : ‖deriv (fun x =>
    let e := b.start (Ripple.left x)
    e.2 - covGrad b.src (b.l 0) e.1) 0‖ ≺[ly] 1
  momentum_right : ‖deriv (fun x =>
    let e := b.finish (Ripple.right x)
    e.2 - covGrad b.dst (b.r 0) e.1) 0‖ ≺[ly] 1

/-- Peeling two sashes on a common seam, with small wing coordinates. -/
structure PeelPair (r : Hy Reel) (s : End) (x y : Hy Sash) (a d : Hy Address)
    (ρ : Hy ℝ) : Prop where
  fst : Peeler r s x a
  snd : Peeler r s y d
  size_fst : Ev (‖a.x.2‖ ≤ ρ)
  size_snd : Ev (‖d.x.2‖ ≤ ρ)
  seam : Ev (a.i = d.i)

/-- Reading rotation through a leg between the indicated frames,
adjusted at the endpoints if necessary because the exact ray slightly
misses the address. -/
def Captured (b : Hy Bow) (g : Hy Met) (e f : Hy Spin.Pair) (z : Hy ℂ) : Prop :=
  ∀ e' f' : Hy Spin.Pair, ‖e' - e‖ ≺[ly] 1 → ‖f' - f‖ ≺[ly] 1 →
    Ev (Spin.Pos (g (tx (b.l 0) (b.start 0).1)) (b.start 0).2 e') →
    Ev (Spin.Pos (g (tx (b.r 0) (b.finish 0).1)) (b.finish 0).2 f') →
    ‖Spin.ratio (g (tx (b.r 0) (b.finish 0).1)) f'
        (Spin.moved g (b.l 0) (b.start 0) (b.r 0) e') - z‖ ≺[ly] 1

class AdvancedAPI : Prop where
  ripple [Scale] {r : Hy Reel} {b : Hy Bow} {x y : Hy Sash} :
    Raw r → CenteredBow r b x y → Ripple b
  /-- Comparing two legs on the same bridge. At each end both labels
  agree and peelers are presented at a common depth. Measured against
  these peeler frames, the rotation through the leg must be common
  (up to infinitesimals). -/
  spin [Scale] {r : Hy Reel} {b b' : Hy Bow} {x y x' y' : Hy Sash} :
    Raw r → Ev (r.cell.Spins r.P r.g) →
    CenteredBow r b x y → CenteredBow r b' x' y' →
    Ev (x.val = x'.val) → Ev (y.val = y'.val) →
    ∃ ρ : Hy ℝ, Std YY ρ ∧ Ev (0 < ρ) ∧
      ∀ {a d a' d' : Hy Address},
      PeelPair r .stable x x' a a' ρ →
      PeelPair r .unstable y y' d d' ρ →
      ∃ z : Hy ℂ, Ev (‖z‖ = 1) ∧
        Captured b r.g (r.screen .stable a) (r.screen .unstable d) z ∧
        Captured b' r.g (r.screen .stable a') (r.screen .unstable d') z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
