module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Reel

/-!
# Rentals

Raw parameters shared by the memory chamber programs. Two phases:
`.late` = minus, `.early` = main, as elsewhere.
Both packages can be pinned to exact powers as shown here;
no need for managing equalities of e.g. the tori.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField LocalizedVorticity
open ResponseSwitch (Phase)

namespace Root

variable (x : Root)

abbrev spacing : Phase → ℝ
  | .late => x.N
  | .early => x.N'

abbrev outer : Phase → ℝ
  | .late => 2 * x.ρ
  | .early => x.e 235

abbrev payP : Phase → ℝ
  | .late => x.e 145.5
  | .early => x.e 213.5

abbrev proxyRad : Phase → ℝ
  | .late => (x.e 145)⁻¹
  | .early => (x.e 210.6)⁻¹

abbrev margin := x.w ^ (-1e-6 : ℝ)

end Root

/-- Rental data (excluding parameters pegged in the following definitions). -/
structure Capstan where
  depth : ℕ
  payBase : Phase → ControlBudget
  reelBase : Phase → Reel

namespace Capstan

variable (s : Capstan) (x : Root) (p : Phase)

abbrev caps : Caps where
  L := x.L
  V := x.V
  N := x.spacing p
  M := x.M
  E0 := x.E0
  depth := s.depth
  outer := x.outer p
  proxyRad := x.proxyRad p
  pay :=
    { s.payBase p with
      L := x.L
      P := x.payP p
      seat := Metric.closedBall 0 (x.outer p) }

abbrev reel := { s.reelBase p with m := x.margin }

end Capstan

class Rental where
  load : RepresentativeSequence Capstan

namespace Rental

variable [Scale] [Params] [Rental]

abbrev caps (p : Phase) (i : ℕ) := (load i).caps (Root.system i) p
abbrev reel (p : Phase) (i : ℕ) := (load i).reel (Root.system i) p

/-- Applied through both phases at selected depth. A user-requested
lease can be exported downstream e.g. by a WStep class with a single
field of this type. The request must be lodged up front at saturation;
for that supply `ForReels P`. -/
def Grants (P : Caps → Reel → Prop) : Prop :=
  Ev i, ∀ p, P (caps p i) (reel p i)

class Sound : Prop where
  funds : Grants fun c _ => c.Funds
  good : Grants fun c l => l.Good c
  depth (k : ℕ) : Ev i, k ≤ (load i).depth
  rapid (p : Phase) : Rapid fun i => (caps p i).pay.ε

end Rental
end StableCascade.MemoryGeometry

/-!
## Score record for the two packet chambers

Paper IV §GM. Chamber-wide command scores carry prescribed velocities
for *memory only*. In the main chamber this goes up
to writing handoff. The record is a platform-independent handle; we
can put detailed licenses in other classes rather than requiring all
users of the scores to depend on the whole packet architecture.
-/

namespace StableCascade

open Analysis.AsymptoticField LocalizedVorticity MemoryGeometry

class Overture where
  minus : RepresentativeSequence MotionSchedule
  main : RepresentativeSequence MotionSchedule

namespace Overture

/-- Certification consumed by the command assembly (flare extraction). -/
class Ready [Scale] [Params] [Rental] [Overture] : Prop where
  neg : Ev i, (minus i).a = 0.020 ∧ (minus i).b = 0.055 ∧
    (minus i).Performs (Rental.caps .late i).pay
  pos : Ev i, (main i).a = 0.130 ∧ (main i).b = 0.180 ∧
    (main i).Performs (Rental.caps .early i).pay

end Overture
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
