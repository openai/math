module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System

/-!
# Existence of simultaneous markings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


variable {B : Base} {T : Tower B}

/-- Weaker conditions sufficing to check validity: after each projection,
it suffices to have a phase with some motion such that the horizontal cut
action extends the given one. -/
structure Atlas.Ample [B.R.NeutralTensor] (A : T.Atlas) : Prop where
  uses : A.tape.uses = Set.univ
  tape : A.tape.Valid
  full : A.tape.Full
  label : A.label.Valid
  phase (q : LieQuotient T.K) :
    ∃ m, (A.proj (.lie q)).Phase m ∧ (T.motion q).D ≤ m.D

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Existence of an atlas. -/
class HaveAtlas : Prop where
  valid {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ∃ A : T.Atlas, A.Valid ∧ A.Unit

end OAI.NumberTheory.Langlands.FundamentalCurve
