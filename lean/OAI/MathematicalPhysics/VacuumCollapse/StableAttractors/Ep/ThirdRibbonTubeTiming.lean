module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCasing

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Moor

-- internal

/-!
# Timing of X rails

Time of a nominal ruling point, in several parameterizations.

* On the inner cylinder: absolute cylinder time.
* On the outer cylinder: that cylinder's time (orientation convention
  of the layout; see `Kit.Lens.lineTimes`).
* In master coordinates: a parameter obtained by pairing velocity
  with `mix`. This is the reading `stamp`, centered, and the parameter
  of `Rail.line`.

See `Anchor`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Cyl
open Set

/-- Stamp: mixed clock reading on the ruling, both charts. -/
def stamp [Epoch] [Cur] (_l : Kit.Lens) (_s : Side) (_t : ℝ) : ℝ := /-impl-/
  Moor.stamp _l _s _t

@[expose] section

variable [Epoch]

/-- Reading master events in charts. -/
def readCylinder : Side → X 4 → X 4
  | .inner => id
  | .outer => cross .inner

def inCylinder : Side → X 4 → Prop
  | .inner, x => rad x ≤ 1
  | .outer, x => 0.5 ≤ rad x

/-- Uniform bi-Lipschitz stamp, covering up to both endpoints. -/
structure OnSchedule [Cur] (l : Kit.Lens) (C : ℝ) : Prop where
  increasing (s : Side) (t t' : ℝ)
      (ht : t ∈ l.lineTimes s) (ht' : t' ∈ l.lineTimes s) (hts : t ≤ t') :
    stamp l s t' - stamp l s t ∈ Icc (C⁻¹ * (t' - t)) (C * (t' - t))
  early (t : ℝ) (ht : t ≤ (album l).hi + l.t) :
    t ∈ l.lineTimes .inner ∧ stamp l .inner t = t - l.t
  entry : (album l).hi + C⁻¹ ≤ stamp l .outer l.entry
  finish : stamp l .inner l.finish + C⁻¹ ≤ (xAlbum l).hi
  stop : stamp l .outer l.stop = (xAlbum l).hi
  trace (s : Side) (t : ℝ) (ht : t ∈ l.lineTimes s)
      (hu : (album l).s.lo ≤ stamp l s t) :
    stamp l s t ≤ (xAlbum l).hi ∧
    inCylinder s ((rail l).line (stamp l s t)) ∧
    readCylinder s ((rail l).line (stamp l s t)) = Ray.event t (l.line s t)
  cover (u : ℝ) (hu : u ∈ Icc (album l).s.lo (xAlbum l).hi)
      (s : Side) (hs : inCylinder s ((rail l).line u)) :
    ∃ t ∈ l.lineTimes s, stamp l s t = u
  compact (u : ℝ) (hu : u ∈ Icc (album l).s.lo (xAlbum l).hi) :
    rad ((rail l).line u) ≤ 1.3
  lip (t u : ℝ) (ht : t ∈ Icc (album l).s.lo (xAlbum l).hi)
      (hu : u ∈ Icc (album l).s.lo (xAlbum l).hi) :
    dist ((rail l).line t) ((rail l).line u) ≤ C * dist t u

def Scheduled : Prop :=
  ∃ C : ℝ, 0 < C ∧ Ev (∀ l : Kit.Lens, l.Ok → OnSchedule l C)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
