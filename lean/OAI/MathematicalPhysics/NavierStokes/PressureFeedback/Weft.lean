module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Scenery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Oculus

/-!
# Wall weave assets (III RW, RZ.n1)

Chart coordinates and pasted walls for the solver. `Weft` supplies
common data across all weight and depth assignments. In the chosen
scenery we still have the alignment and residual prices (`Portico`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Cage

open Analysis.AsymptoticField ChamberPackets IV

/-- Single raw weave. -/
structure Fabric where
  e : R3 → R3
  h : R3 → R3
  edge : R3 → ℝ
  Y : ℝ → World → R3
  Yt : ℝ → World → R3
  Yo : ℝ → World → R3
  Yot : ℝ → World → R3
  launch : R3 → R3

/-- Our weave assets. -/
class Weft where
  pieces : RepresentativeSequence Fabric

variable [Scale] [Params] [ReelClock] [RawSet] [Weft]

namespace Weft

/-- Camera on the Weft chart. The wall radius is that of the D-seal
through parking. -/
def camera (i : ℕ) (w : Fin 6 → Weight) :=
  (RawSet.v i).camera (bills i) (pieces i).e (pieces i).h (pieces i).edge (PhysicalCascade.dRad i) w

/-- Woven staff. -/
def staff (i : ℕ) (R : ℝ → ℝ) :=
  (RawSet.v i).staff (ReelClock.a i) (ReelClock.b i)
    (pieces i).Y (pieces i).Yt (pieces i).Yo (pieces i).Yot (pieces i).launch R

end Weft

/-- These assets work for the solver. -/
class Threads : Prop where
  ok : Ev i, ∀ w R, (Weft.staff i R).Woven (Weft.camera i w)

end PressureFeedback.Cage

namespace PressureFeedback.ChamberPackets.Scenery
open Analysis.AsymptoticField Cage

variable [Params] [Scale] [Scenery] [ReelClock] [RawSet] [Weft]

/-- Scenery uses Weft geometry. -/
class Stitched : Prop where
  camera (i) : c i = Weft.camera i (c i).w
  staff (i) : f i = Weft.staff i (f i).R

end PressureFeedback.ChamberPackets.Scenery

namespace PressureFeedback.Cage

open Analysis.AsymptoticField Set ChamberPackets IV PhysicalCascade
open scoped FastVector

variable [Scale] [Params] [Castle] [Cloud] [Almanac]

/-- Alignment at zero offset in a cage:
* location at high seal
* exact sheet vorticity
* nearly volume-preserving in work ball
* small speed residual against the nominal real velocity
  (with the **unperiodized** self velocity).
-/
structure Suitable (i : ℕ) (c : Camera (bills i)) (f : Staff) : Prop where
  radius : c.radius = PhysicalCascade.dRad i
  work {t x} : t ∈ f.period → x ∈ c.work → 0.17 ≤ D i t (f.Y₀ t x)
  core {t x} : t ∈ f.period → x ∈ c.C 1000 → 0.98 ≤ D i t (f.Y₀ t (c.e x))
  vorticity (t) : carry (f.Y₀ t) f.launch = Castle.ω i t
  initial : f.launch = Castle.ω i f.a
  det (t) {x} : x ∈ c.work →
    |(f.F₀ t x).det - 1| ≤ ((bills i).big 5000)⁻¹
  speed {t x} : t ∈ f.period → x ∈ c.work →
    ‖Cloud.sky i t (f.Y₀ t x) + Castle.wind i t (f.Y₀ t x) - f.Yt₀ t x‖ ≤ ((bills i).big 5000)⁻¹

/-- All cameras stitched through Weft will be suitable. -/
class Dress [ReelClock] [RawSet] [Weft] : Prop where
  fits : Ev i, ∀ w R, Suitable i (Weft.camera i w) (Weft.staff i R)

/-- Suitable on chosen solver scenery. -/
class Portico [Scenery] : Prop where
  good : Ev i, Suitable i (Scenery.c i) (Scenery.f i)

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes
