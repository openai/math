module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Backdrop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Sunup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tape
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pose

/-!
# Choosing appointment parameters at world level

Only syntax; purchased apertures, lamps and receipts require
further qualifications. Designed so the same origin can be used at
all stations of the telemetry itinerary, including a common generic
station before varying the second prime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply Anchor

variable (W) in
structure Preamble extends Backdrop g W.T.K where
  cradle : Cradle (W.scope pole.d pole.good) (g.slot (W.scope pole.d pole.good))
  ρ : ℝ

namespace Preamble

variable (α : Preamble W)

abbrev l := W.scope α.q α.pole.good

def origin (j : ℚ) : UV.Origin α.l (g.slot α.l) :=
  ⟨α.cradle, α.ρ, j, (α.b.tablet.shift 0).speed⟩

lemma speed (j) : (α.origin j).w = g.clock.speed α.b.center := by
  change g.clock.speed (α.b.tablet.shift 0).hub = _
  rw [Spark.tablet_shift_zero, Spark.tablet_hub]

abbrev Pose := UV.Origin.Pose α.l

abbrev Poses (j : ℚ) := {v : α.Pose // (α.origin j).Valid v}

abbrev base := Sunup.base α.q.p

abbrev depth := Sunup.depth α.q.p

lemma depth_limit : Tendsto α.depth atTop atTop := Sunup.depth_limit α.q.p


abbrev s (_ : Preamble W) := Stage.last g.N_pos

variable [VelocityKit.{0}] [Reamp.{0}]

abbrev G := W.G g.S₀ α.s
abbrev traffic := W.traffic g.S₀ α.s
abbrev hall := foyer α.G α.b

/-- With this appointment we can illuminate at an afterglow.
The eligibility assertion can e.g. be `x.Good U α.b`,
`x.Illumination α.b f h`, or `Seated α.b N x i`. -/
abbrev Glow := Afterglow g α.s α.q

abbrev Roll (U : UFrame I) (V : UFrame J) := Tape W.Rgov α.s α.q α.b U V

/-- Also usable for the second half of the pickup triangle
when the stronger ward at both ends supports a direct
flight with the same endpoint pad. -/
abbrev Route {I : Type} {U : UFrame I} (x : α.Glow I)
    (f : mainU.Branch U) (h : I → α.s.Packet → TimeGroup W.T.K)
    (i : W.Rgov.Pad U) : Prop :=
  Journey α.b α.traffic x f h i

end Preamble
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
