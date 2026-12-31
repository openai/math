module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Pillow
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement


open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter

variable [Scale]

/-- Program time on which regularity holds. -/
def clock : Set 𝓡 := {t | t ≼ₐ clogN}

/-- Program time on which the geometry holds. -/
def run : Set 𝓡 := clock ∩ Ici 0

/-- Nonnegative integral steps. -/
def stages : Set 𝓡 := run ∩ cInt

/-- In a winding, horizontal motion is forward and controls the
length element. -/
def speed (w : 𝓡 → Plane) (s : 𝓡) := (deriv w s).1

/-- A regular slope field extending the tangent direction to the whole torus. -/
structure Slope (b : Plane → 𝓡) (w : 𝓡 → Plane) : Prop where
  tangent (s) : (deriv w s).2 = b (w s) * speed w s
  reg : Regular b
  periodic : LatticePeriodic b
  even (x) : b (-x) = b x
  bound (x) : |b x| ≤ 3 / 2
  deriv (x v) : fderiv 𝓡 b x v ≼ₚ rad v

/-- Horizontal 1-form with mild bounds on size and curl. -/
structure Observable (f : Plane → 𝓡) : Prop where
  reg : Regular f
  periodic : LatticePeriodic f
  bound (x) : f x ≼ₚ 1
  curl (x) : fderiv 𝓡 f x (0, 1) ≼ₚ 1

structure Winding (w : 𝓡 → Plane) (j : 𝓡) : Prop where
  reg : Regular w
  clearance (s c) : Center c → clogN⁻¹ ≤ rad (w s - c)
  slope : ∃ b, Slope b w
  circuit : ∃ k, Deck k ∧ ∀ s, w (s + 1) = w s + k
  speed_pos (s) : 0 < speed w s
  length :
    ((w 1).1 - (w 0).1) ≼ₐ advance j ∧ advance j ≼ₐ ((w 1).1 - (w 0).1)
  jet (s) : VJetOffset .poly {v | v * speed w s ≼ₚ 1} w s 1
  discrepancy {f} (hf : Observable f)
    (hz : intervalIntegral 0 1 (fun s => f (w s) * speed w s) = 0) (s t) :
    intervalIntegral s t (fun x => f (w x) * speed w x) ≼ₚ 1

/-- Winding placement data needed also in the packing stage. -/
structure Atlas where
  pillow : Pillow
  place : Plane → Plane
  unplace : Plane → Plane
  scale : 𝓡

structure Atlas.Good (a : Atlas) : Prop where
  pillow : a.pillow.Good
  place_avr : AvReg a.place
  unplace_avr : AvReg a.unplace
  left_inv {x} : Limited x → a.unplace (a.place x) = x
  right_inv {x} : Limited x → a.place (a.unplace x) = x
  jac_place {x} : Limited x → jac a.place x = a.scale ^ 2
  scale_bounds : a.scale ∈ Ioo 0 (1 / 10)
  scale_fat : 1 ≼ₐ a.scale
  outside {x} : Limited x → 4 ≤ rsq x → a.place x = (1, 1) + a.scale • x

structure Loop where
  /-- Effective meridian position. -/
  path : 𝓡 → 𝓡 → Plane
  /-- Bounded-time transitions from stroboscopic instants. -/
  step : 𝓡 → Plane → Plane
  unstep : 𝓡 → Plane → Plane
  atlas : Atlas
  /-- Torus lift at stroboscopic instants. -/
  wire : 𝓡 → 𝓡 → Plane

structure Geometry {b} (p : Avg.Program b) (short : 𝓡 → Plane) (d : Loop) : Prop where
  start : d.path 0 = short
  reg : RegularOn (Function.uncurry d.path) (clock ×ˢ univ)
  period {t} : t ∈ clock → Function.Periodic (d.path t) 1
  motion {t} (ht : t ∈ run) (s) :
    deriv (fun x => d.path x s) t = p.drift t (d.path t s)

  position {t} (ht : t ∈ run) (s) :
    d.path t s ∈ Icc (1 / 2) (3 / 2) ×ˢ Icc (1 / 2) (3 / 2)

  step_avr : AvReg (Function.uncurry d.step)
  unstep_avr : AvReg (Function.uncurry d.unstep)
  step_left_inv {t x} : Limited t → Limited x → d.unstep t (d.step t x) = x
  step_right_inv {t x} : Limited t → Limited x → d.step t (d.unstep t x) = x
  transition {j} (hj : j ∈ stages) {t} (ht : Limited t) (s) :
    d.path (j + t) s = d.step t (d.path j s)

  atlas : d.atlas.Good
  placed {j} (hj : j ∈ stages) (s) :
    d.path j s = d.atlas.place (d.atlas.pillow.proj (d.wire j s))
  winding {j} : j ∈ stages → Winding (d.wire j) j
  initial_rate (s) : speed (d.wire 0) s ≼ₐ 1 ∧ 1 ≼ₐ speed (d.wire 0) s
  expansion_lo {i j} (hi : i ∈ stages) (hj : j ∈ stages) (h : i ≤ j) (s) :
    speed (d.wire i) s ≼ₐ speed (d.wire j) s
  expansion_hi {i j} (hi : i ∈ stages) (hj : j ∈ stages) (h : i ≤ j) (s) :
    speed (d.wire j) s ≼ₐ speed (d.wire i) s * advance (1.000001 * (j - i))

/-- Perturbations for the quiet ripple construction. We require
infinitesimal C¹ error against the baseline short loop. -/
structure Admissible (r : 𝓡) (short : 𝓡 → Plane) : Prop where
  reg : Regular short
  periodic : Function.Periodic short 1
  jet (s) : VJet .poly {v | v ≼ₚ 1} short s 1
  close (s) : short s ≈ₛ roundShort r s
  c1 (s) : deriv short s ≈ₛ deriv (roundShort r) s

/-- Desired property of the polynomial mean target, robust under
averaging and under admissible changes in the initial loop. -/
def Successful {b} (r : 𝓡) (m : 𝓡 → PolyB b 𝓡) : Prop :=
  ∀ {N : 𝓡}, 0 < N → clogN ^ 5 ≼ₐ N ^ 6 →
    ∀ {p : Avg.Program b}, Avg.Works p N 0 m →
      ∃ a : Atlas, a.Good ∧
        ∀ {short}, Admissible r short → ∃ d, Geometry p short d ∧ d.atlas = a

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
