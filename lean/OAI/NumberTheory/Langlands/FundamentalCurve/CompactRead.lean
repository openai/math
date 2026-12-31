module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WindowUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Calendar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Clear

/-!
# Compact window readings

On unary wires at any level.

`CompactPt.read` is a chamber reading using the point's representative.
`CompactPt.residue` is defined via `wsp`. Their numerical meanings use
no representative choice, via `WireTrialLaws`.
`HaveCompactRead` asserts also short-window matching
(`WinRead.Tangent`) with this residue, landing in
the constant subsystem. Thus one can project both predicates
and lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {X : B.R.N}

/-- Compact residue of a wire cut. -/
def CompactPt.residue (x : L.CompactPt) (b : L.unary.pred X) : L.unary.pred X :=
  L.takeCut ((L.D.sub.stage false).wsp x.point (L.D.sub.incl b))

variable [RankQuotients.{0}]

/-- A reading using an evaluation at a compact place. -/
@[instance_reducible] def evalRead (L : T.Level) (v : Option Nat.Primes)
    (e : (B.compact v).Eval) (d : ℝ) : WinRead L.unary :=
  WinRead.chamber e (B.compact v).canSpec (F := B.R.nInclT) L.D.sub.incl d

/-- A choice of reading at a compact point. -/
@[instance_reducible] def CompactPt.read (x : L.CompactPt) (d : ℝ) : WinRead L.unary :=
  L.evalRead x.label x.eval d

theorem CompactPt.read_val (x : L.CompactPt) {V : B.R.N → Type} {I : Type} (d)
    (t : PPTrial V I X) (b : ∀ {Y}, V Y → L.unary.pred Y) (a : I → ℝ) :
    (x.read d).val t b a = x.wireTrialLen d t b a :=
  WinRead.chamber_val _ _ _ _ _ _ _

theorem evalRead_same (L : T.Level) [L.CompactLaws] [L.WireTrialLaws]
    (v) (e) (d) :
    (L.evalRead v e d).Same ((L.compactPt v e).read d) := by
  intro _ _ _ t b a
  rw [CompactPt.read_val, wireTrialLen_compactPt]
  exact WinRead.chamber_val _ _ _ _ _ _ _

class CompactReadLaws (L : T.Level) [L.CompactLaws] : Prop where
  incl_residue (x : L.CompactPt) {X} (b : L.unary.pred X) :
    L.D.sub.incl (x.residue b) = (L.D.sub.stage false).wsp x.point (L.D.sub.incl b)
  compactCalendar :
    WinRead.Calendar (fun x : L.CompactPt => x.read) L.constants (fun x => x.residue)
  evalRead_tangent (v e) :
    WinRead.Tangent (L.evalRead v e) L.constants (L.compactPt v e).residue
  residue_act (x : L.CompactPt) (z : L.Z) {X} (b : L.unary.pred X) :
    x.residue (L.D.action.act z b) = (z • x).residue b

export CompactReadLaws (compactCalendar evalRead_tangent)
namespace CompactPt
export CompactReadLaws (incl_residue residue_act)
end CompactPt

end Tower.Level

class HaveCompactRead : Prop extends HaveWindow, RankQuotients.{0} where
  lawsRead {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] (L : T.Level) : L.CompactReadLaws

attribute [instance] HaveCompactRead.lawsRead

end OAI.NumberTheory.Langlands.FundamentalCurve
