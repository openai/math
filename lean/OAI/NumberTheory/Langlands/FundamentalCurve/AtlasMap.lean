module

public import OAI.NumberTheory.Langlands.LevelMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.TapeMapLabel

/-!
# Mapping an atlas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Arith
variable {B : Base} {T : Tower B}

/-- Atlas mapped along a base extension. -/
@[instance_reducible] def Atlas.map (A : T.Atlas) (B' : Base) (m : Map B.R B'.R) :
    (T.map B' m).Atlas where
  tape := A.tape.map m B'.P
  label := A.label.map m B'.P

instance (A : T.Atlas) [A.Unit] (B' : Base) (m : Map B.R B'.R) : (A.map B' m).Unit :=
  ⟨A.mult⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Atlas transport laws. -/
class AtlasMapAPI : Prop where
  atlas_valid {B B' : Base} [B.Valid] [B'.Valid] {T : Tower B} [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] {m : Map B.R B'.R} :
    m.Strong → B.Preserves B' m → (A.map B' m).Valid
  atlas_kernel {B B' : Base} [B.Valid] [B'.Valid] {T : Tower B} [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] {m : Map B.R B'.R} :
    m.Strong → B.Preserves B' m → ∀ w f,
    (A.map B' m).label.kernel w f = m.g.sub (A.label.kernel w f)

end OAI.NumberTheory.Langlands.FundamentalCurve
