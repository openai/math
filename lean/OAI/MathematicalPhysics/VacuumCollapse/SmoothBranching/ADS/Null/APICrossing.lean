module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ

/-!
# Crossing condition on a wave slot

Compare ADS Xflat (dispersed slots). We quantify packet dispersion at
the scale of the shells.

* Measure the labels which visit a short ray tube, in a vector path
  norm. We test two tube radii (with different gains).
* For higher frequencies, ask also for weak control of a full derivative,
  after a small error.

These are local in the sense that we restrict to labels relevant near the
shell point. The shells tested here are in the **base** range; in particular
if near a marked event we test at a small radius.

This file defines the condition. As with the other wave-slot estimates, use
it after dividing out an amplitude bound. The condition itself doesn't require
the rest of the estimates (X-norm or H¹ bound on the wave).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra RM Years Front

/-! ## Radius and center -/

structure LocalScale where
  c : ESU
  R : ℝ

namespace LocalScale

def time (s : LocalScale) : Set ℝ := {t | |t - s.c.1| ≤ 0.001 * s.R}

def cutoff (s : LocalScale) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - (2000 * (t - s.c.1) / s.R) ^ 2)

/-- Labels near the shell point. -/
def relevant (s : LocalScale) (r : Rake) : Set r.Label :=
  {l | ∃ t ∈ s.time, dist (r.pos t l.2.1 l.1) s.c.2 ≤ 0.001 * s.R}

/-- Analyze and keep a set of labels. -/
def packet [Period] (s : LocalScale) (r : Rake) (a : Wave)
    (L : Set r.Label) (t : ℝ) : r.Fiber :=
  s.cutoff t • WithLp.toLp 2 (L.indicator (r.coeff a t).ofLp)

abbrev frame [RakePt] (s : LocalScale) (p : ℝ) : Rake := rake p s.R s.c.1

variable [Request] [Design] [Moment]

def crossings (s : LocalScale) (r : Rake) (q : ℝ → S3) (δ : ℝ) : Set r.Label :=
  s.relevant r ∩ {l | ∃ t ∈ s.time, dist (r.pos t l.2.1 l.1) (q t) ≤ s.R * N ^ (-δ)}

/-- Speed test on the tube path. Speed 1 at small scales, up to the width. -/
def Speed (s : LocalScale) (q : ℝ → S3) (δ : ℝ) : Prop :=
  ∀ t ∈ s.time, ∀ t' ∈ s.time, rad ((q t).1 - (q t').1) ≤
    (if s.R ≤ N⁻¹ then 1 else 100) * |t - t'| + s.R * N ^ (-δ)

end LocalScale

variable [Request] [Design] [Scene] [Pace] [Span]

/-- Radii and centers in a window at pane i. -/
structure Visit (i : HPane) (s : Hy LocalScale) : Prop where
  radius : Ev (0 < s.R ∧ s.R ≤ 1)
  halo : arc (mark i) s.c.1 ≲ d ^ (-2 : ℝ)
  low : N ≲[faint] s.R * P (mark i)
  place : Ev (Leak.width s.c ≤ 8 * s.R)

/-- A crossing session uses base scales and appropriate frequencies. -/
structure Session (i : HPane) (s : Hy LocalScale) (p : Hy ℝ) : Prop extends Visit i s where
  base : (s.R * P (mark i) ≲[faint] N) ∨ Ev (0.08 * s.R ≤ Leak.width s.c)
  p_low : Ev (N ^ (zed / 2000) ≤ p * s.R)
  p_high : p ≲[faint] P (mark i)

variable [RakeData]

open MeasureTheory

/-- Packet dispersion test. The C¹ domain condition for T on
the packet of a tested wave follows separately. -/
structure Dispersed (i : HPane) (a : Hy Wave) : Prop where
  cross (s : Hy LocalScale) (p : Hy ℝ) (hs : Session i s p)
    (q : Hy (ℝ → S3)) (δ : ℝ) (hδ : δ = cross₁ ∨ δ = cross₂)
    (hq : Ev (s.Speed q δ)) :
    T s.R (s.packet (s.frame p) a (s.crossings (s.frame p) q δ)) ≲[faint]
      N ^ (-δ / 10^8)
  driver (s : Hy LocalScale) (p : Hy ℝ) (hs : Session i s p)
    (hp : Ev (N ^ (dFlat / 2) ≤ p * s.R)) :
    ∃ β : [UIdx] → ℝ → (s.frame p).Fiber, Ev (Tpath β) ∧
      (T s.R (s.packet (s.frame p) a (s.relevant (s.frame p)) - β) ≲[faint]
        N ^ (-cross₁ / 10^8)) ∧
      (Real.sqrt s.R * lpNorm (deriv β) 2 volume ≲[faint] (p * s.R) ^ (0.1 : ℝ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
