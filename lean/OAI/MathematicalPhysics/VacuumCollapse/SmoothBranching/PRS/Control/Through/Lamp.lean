module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Lobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint.ControlThroughFlint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.ReefEngineAPI

/-!
# Through-focus seed in a zoom patch

A lamp is specified by just a few parameters. Placed in a patch it gives the
first-harmonic datum on the dome (via `Flint`), then the leading amplitude
on both sides by stream propagation.

Here also: `Sharp`, some properties of the resulting wave on the overlap,
useful for exterior play. The interior player will also have access to
the structure *through* the focus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stab.Laser
open Stab.Port.Control
open Stab.Laser.GlobalK Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef
open EAlg WJ Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

structure Lamp where
  width : ℝ
  zeta : ℝ
  amp : ℝ
  color : Bool

def axisPair (c : Cove) (t : ℝ) : Quart.Frame :=
  (c.base (c.center t), jacmat c.chart (tx t 0))

/-- Left/right convention for the screen wave given a complex amplitude.
On the incoming side use the amplitude itself; outgoing, its negative. -/
def film (s : Half) (a : SkyPt → Ten ℂ) : Screen :=
  fun p => carrier 1 ((-s.sign) • a p.1) p.2

namespace Lamp

variable (l : Lamp)

def strength (d : Games.Gain) : ℝ := d l.color * l.amp

/-- Duty time in the zoom coordinates. -/
def δ : ℝ := l.width / l.zeta

variable (i : Inlet)

/-- Unscaled incident amplitude on the dome. -/
def wick (p : SkyPt) : Ten ℂ :=
  Flint.work l.width l.δ (axisPair i.c p.1, p)

def flame (d : Games.Gain) : SkyPt → Ten ℂ :=
  l.strength d • l.wick i

/-- Unscaled wave, one side. -/
def white (s : Half) : WaveFn :=
  i.c.waveE (i.c.stream s (film s (l.wick i)))

def beam (d : Games.Gain) (s : Half) : WaveFn :=
  l.strength d • l.white i s

/-- Combined wave in Eulerian zoom coordinates. -/
def seed (d : Games.Gain) : WaveFn :=
  l.beam i d .back + l.beam i d .out

theorem seed_eq (d : Games.Gain) :
    l.seed i d = l.strength d • (l.white i .back + l.white i .out) :=
  (smul_add ..).symm

theorem seed_add (d d' : Games.Gain) :
    l.seed i (d + d') = l.seed i d + l.seed i d' := by
  rw [seed_eq, seed_eq, seed_eq, strength, Pi.add_apply, add_mul, add_smul]
  rfl

theorem seed_smul (a : ℝ) (d : Games.Gain) :
    l.seed i (a • d) = a • l.seed i d := by
  rw [seed_eq, seed_eq, strength, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul]
  rfl

end Lamp

structure Ready (h : Harbor) (l : Hy Lamp) : Prop where
  width : Narrow h.ω.sub l.width
  thin : l.width ≺ h.q.spread
  scale : Narrow h.ω.sub l.δ
  amp : l.amp ≲[h.ω.sub] 1

lemma Ready.strength {h : Harbor} {l : Hy Lamp} (hl : Ready h l)
    {d : Hy Games.Gain} (hd : Limited d) :
    l.strength d ≲[h.ω.sub] 1 := by
  have s : |d l.color| ≲ 1 :=
    Bound.trans (.of_le (.of_forall (abs_nonneg _)) (.of_forall (norm_le_pi_norm d _))) hd
  unfold Lamp.strength
  ugrow [hl.amp, s]

/-- Properties on the overlap needed to propel the seed outside. -/
structure Sharp (h : Harbor) (w : Hy WaveFn) : Prop where
  regular {T} : h.Range T → Games.TameOn h.ω.sub {z | z.1 ∈ h.q.overlap T} w
  musical {T} : h.Range T → Ev (∀ x ∈ h.q.overlap T, Musical 1 1 (fun t => w (x, t)))
  support {T} : h.Range T → ∀ z : Hy (V 4 × ℝ),
    Ev (z.1 ∈ h.q.overlap T) → Ev (w z ≠ 0) →
    ∃ (s : Half) (l : Hy Label), Near (𝓝 0) (h.q.size l) ∧ Ev (h.q.On s l z.1)
  equation {T} : h.Range T → Ev (∀ x ∈ h.q.overlap T, ∀ s l, h.q.On s l x →
    circular (h.q.c.base x) (h.q.c.k s x) (firstHarmonic w x) ∧
    ∀ θ, (h.q.c.lc x).transport (jCov (h.q.c.φ s) x)
      (j1 (fun y => w (y, θ)) x) = 0 ∧
      h.q.c.W (h.q.c.φ s) w (x, θ) = 0)

class Light : Prop where
  sharp {h : Harbor} {l : Hy Lamp} {d : Hy Games.Gain} :
    h.Core → h.FluxOK → Ready h l → Limited d → Sharp h (l.seed h.q d)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Through
