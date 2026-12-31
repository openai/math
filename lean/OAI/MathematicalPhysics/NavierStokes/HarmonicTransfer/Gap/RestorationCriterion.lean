module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar

/-!
# Restoration criterion

## Reference collar

Before displacement, we can isolate collars in the charging layer.
In the disk the meridian becomes long and the gaps can be small.
The collar here shrinks like the reciprocal metric density there.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField Set MovingLoop

variable [Scale]

section
variable [MovingLoop] [Wind]

def width (q : 𝓡 × 𝓡) : 𝓡 := cpowN (-0.1) / (g q * r q)

def broad (q : 𝓡 × 𝓡) : 𝓡 := cpowN (-0.05) * r q

def chart (s : Spot) : AsymptoticVector3 :=
  rev (s.2 1) (MovingLoop.chart ((s.1.1, s.2 0), s.2 2))

def reference (B : Set Panel) : Collar where
  base := B
  per := 1
  center := 0
  width s := width (s.1.1, s.2.1)
  chart := chart

/-- Larger region for branch continuation; not globally injective in general. -/
def wide (B : Set Panel) : Set Spot :=
  {s | s.1 ∈ B ∧ |s.2 2| < broad (s.1.1, s.2 0)}

end

/-!
## Restoring vacuum after the layers move

Paper II A4.9. The two vacuum branches used for solving the
free-boundary problem need to describe actual exterior vacuum
when the solution is realized in physical space. This is not
immediate as, in the disk motion, we need to allow displacements
bigger than gap scales.

This file gives the criterion guaranteeing the geometry and the
restoration of vacuum. It uses kinematics and estimates for one
bank; vacuum estimates need only be at the *reference* geometry
(with its branch continuations).
-/

abbrev fee := scalePowerNorm (-0.99)

/-- Disk vacuum spatial caps are at the unit scale.
Parameters can have much costlier derivatives. -/
def prism (ε : ℝ) : Set Spot :=
  {d | ‖d.1‖ ≤ ε ∧ ‖d.2‖ ≤ 1}

/-- Joint estimates: the potential can be larger than the velocity. -/
structure Tame (cap : Set Spot) (v : Water) (s : Spot) : Prop where
  pair : JetBound cap v s (scalePowerNorm 1)
  vel : JetBound cap (Prod.snd ∘ v) s fee

/-- Window for restoration (can always be smaller than for the
reference estimates). -/
structure Window (B : Set Panel) : Prop where
  op : OpenRep B
  size {p} : p ∈ B → ‖p.1‖ ≤ 1
  adjust {p} : p ∈ B → ∀ t ∈ uIcc p.1 ChargingGeometry.join, (t, p.2) ∈ B

variable [MovingLoop] [Wind]

def chartPrism (ε : ℝ) (s : Spot) : Set Spot :=
  {d | ‖d.1‖ ≤ ε ∧ ‖d.2‖ ≤ 1 ∧ ‖d.2 0‖ ≤ ‖g (s.1.1, s.2 0)‖⁻¹}

/-- Reference vacuum with collar extensions and disk estimates.
Additional properties such as decay are not needed as input
to the restoration argument itself. -/
structure Store (B : Set Panel) (V : Vacuum) (ε : ℝ) : Prop where
  pos : 0 < ε
  good : (reference B).Good V
  physical {s} : s ∈ (reference B).outside 0 →
    JetBound (Metric.closedBall 0 ε) V.1 s (scalePowerNorm 1)
  physical_disk {s} : s ∈ (reference B).outside 0 → s.1.1 ≤ ChargingGeometry.join →
    Tame (prism ε) V.1 s
  branch (i) : Fluid chart (wide B) (V.2 i)
  branch_disk (i) {s} : s ∈ wide B → s.1.1 ≤ ChargingGeometry.join →
    Tame (chartPrism ε s) (V.2 i) s
  per (i) {p x y} : (p, x) ∈ wide B → (p, y) ∈ wide B →
    Like 1 (label x) (label y) → x 2 = y 2 → V.2 i (p, x) = V.2 i (p, y)
  jump {p} : p ∈ B → p.1 ≤ ChargingGeometry.join → ∀ z,
    ‖(V.2 .outer (p, coord z 0)).2 - (V.2 .inner (p, coord z 0)).2‖ ≤
      fee / ‖g (p.1, z.1)‖

abbrev Offset := Panel × 𝓡 → 𝓡

def position (H : Offset) (q : Panel × 𝓡) : 𝓡 × 𝓡 :=
  MovingLoop.chart ((q.1.1, q.2), H q)

def restrictMeridian (v : AsymptoticVector3) : 𝓡 × 𝓡 := (v 0, v 2)

/-- A moving inner bank, in meridian coordinates. Kinematics only
at angle zero; derivatives use the joint family but only along
time and meridian label. -/
structure Drift (B : Set Panel) (V : Vacuum) (H : Offset) : Prop where
  reg : RegularOn H (B ×ˢ univ)
  period {p} : p ∈ B → Function.Periodic (fun x => H (p, x)) 1
  initial {p} : p ∈ B → p.1 = ChargingGeometry.join → ∀ x, H (p, x) = 0
  small {p} : p ∈ B → p.1 ≤ ChargingGeometry.join → ∀ x, ‖H (p, x)‖ ≤ scalePowerNorm (-0.8)
  time {p} : p ∈ B → p.1 ≤ ChargingGeometry.join → ∀ x,
    ‖dirDerivWithin univ ((1, 0), 0) H (p, x)‖ ≤ scalePowerNorm (-0.8)
  space {p} : p ∈ B → p.1 ≤ ChargingGeometry.join → ∀ x,
    ‖dirDerivWithin univ (0, 1) H (p, x)‖ ≤ scalePowerNorm (-0.8) * ‖g (p.1, x)‖
  kin {p} : p ∈ B → p.1 ≤ ChargingGeometry.join → ∀ x, ∃ b : 𝓡,
    dirDerivWithin univ ((1, 0), 0) (position H)
      (p, x) + b • dirDerivWithin univ (0, 1) (position H) (p, x) =
      u (p.1, position H (p, x)) +
      restrictMeridian (V.2 .inner (p, coord (x, 0) (H (p, x)))).2

/-- Height used to recenter the collar. With `Drift`, this agrees with the inner
bank during disk motion, then stays at zero (rather than following through
the neck motion too). -/
def tie (H : Offset) : Height := fun s =>
  H ((min s.1.1 ChargingGeometry.join, s.1.2), s.2.1)

/-- Same chart and widths as `reference`, new center; the new tube is not
assumed contained in the original. -/
def moved (B : Set Panel) (H : Offset) : Collar :=
  {reference B with center := tie H}

/-- The output of `restore` (file Shadow): after moving the collar we can
again fill the vacuum, this time obtaining genuine physical data adjacent to
the displaced cut with *the same two branches*. Thus, once the cut is moved
into an inlaid layer, boundary equations already proved using the
branches can be read in physical space at the layer faces.
Also supplies a quantitative spacing bound for other uses. -/
structure Restored (B : Set Panel) (V : Vacuum) (H : Offset) (v : Water) : Prop where
  drift : Drift B V H
  valid : (moved B H).Valid
  good : (moved B H).Good (v, V.2)
  neck {p} : p ∈ B → ChargingGeometry.join ≤ p.1 → ∀ x, v (p, x) = V.1 (p, x)
  far {p x} : p ∈ B → p.1 ≤ ChargingGeometry.join →
    (∀ z, Real.exp (-0.1) < ‖x - chart (p, coord z 0)‖) → v (p, x) = V.1 (p, x)
  disk {p x} : (p, x) ∈ (moved B H).outside (tie H) → p.1 ≤ ChargingGeometry.join →
    JetBound (prism 0) (Prod.snd ∘ v) (p, x) fee
  lip {p} : p ∈ B → p.1 ≤ ChargingGeometry.join → ∀ x y,
    ‖H (p, x) • nu (p.1, x) - H (p, y) • nu (p.1, y)‖ ≤
      scalePowerNorm (-0.35) * ‖MovingLoop.Y (p.1, x) - MovingLoop.Y (p.1, y)‖

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
