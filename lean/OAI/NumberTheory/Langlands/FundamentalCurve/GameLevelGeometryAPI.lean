module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Marginal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry

/-!
# Geometry API for games
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K] (L : T.Level)

instance : L.ground.Places := ⟨CompactPt.label (L := L)⟩

theorem place_def (x : L.CompactPt) : L.ground.place x = x.label := rfl

end Tower.Level

/-- Geometry at the full level. -/
class Ground.Geometry (G : Ground) [G.Places] : Prop where
  orbits : G.OrbitRules
  intersection : G.IntersectionRules
  calibration : G.CalibrationRules
  marginal : G.Marginal
  shrinking : G.Shrinking

namespace Ground.Geometry
attribute [instance] orbits intersection calibration marginal shrinking
end Ground.Geometry

/-- Global geometry API. -/
class HaveGeometry : Prop extends HaveCompact where
  contact {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    (L : T.Level) : L.ground.LambdaRules
  geometry {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] :
    (Tower.Level.full (T := T)).ground.Geometry

attribute [instance] HaveGeometry.contact HaveGeometry.geometry

end OAI.NumberTheory.Langlands.FundamentalCurve
