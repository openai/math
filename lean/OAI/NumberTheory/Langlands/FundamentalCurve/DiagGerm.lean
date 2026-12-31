module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
# Diagonal lengths and the horizontal germ

Realize a subproduct with axis i active; take any return germ there.
For a predicate on this subproduct, horizontal for y, keep it fixed.
An input `T.axis y b`, instead, gets replaced by a translate in axis i.
Unified prescription: replace by `T.residue y i u x`, where
u=z θ⁻¹ τ(n). Here θ denotes any approximation tending to the θ of
the germ, n the time shift of the germ index.

This computes diagonal lengths at address z from the horizontal lengths at
the germ; scale durations, markers and lengths by δₚ R(z).

For `unaryGermLaw`, use just axis i on the horizontal side, and the
original base arithmetic there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter TimeGroup ArithmeticIntersections
open scoped Topology

namespace Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
variable {J : Type} [Finite J]
variable {R : Arith} {P : PrimePlaces R}

/-- Germ computes diagonal lengths for generator inputs.
`j` embeds the system used for germ realization.
-/
def GermLaw (y i : J)
    {S : WireSys B.R.N}
    (j : S.Emb (T.prod J))
    (σ : Sample P T.K)
    (p : PPoint P → ℝ → WinRead S) : Prop :=
  ∀ (γ : ReturnGerm P) (θ : PIndex P → T.Z), Tendsto θ γ.filter (𝓝 (γ.theta σ)) →
  ∀ (z : T.Z) (s : ℝ) {X} {V : B.R.N → Type} {I : Type}
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → (T.prod J).pred Y)
    (xs : PIndex P → ∀ {Y}, V Y → S.pred Y) (a : I → ℝ),
    (∀ {Y} (k : V Y), (T.const y).mem (x k) ∨ (T.axis y).range.mem (x k)) →
    (∀ h {Y} (k : V Y), j (xs h k) =
      T.residue y i (z * (θ h)⁻¹ * tauBack h.1) (x k)) →
    Tendsto (fun h : PIndex P =>
      let m := deltaPrime h.2.1 * scale z
      (p h.2 (m*s)).val t (xs h) (fun k => m * a k) / m)
      γ.filter (𝓝 ((T.diagRead y i z s).val t x a))

variable [RankQuotients.{0}]

/-- Reading at a prime evaluation in the original base arithmetic. -/
@[instance_reducible]
def unaryPrimeRead (q : PPoint B.P) (s : ℝ) : WinRead T.unary :=
  WinRead.chamber (v := B.prime q.1) q.2 (B.prime q.1).canSpec (F := B.R.nInclT) T.D.sub.incl s

end Tower

class HaveUnaryGerm : Prop extends HaveDiagLength, RankQuotients.{0} where
  unaryGermLaw {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] {y i : J} (hi : i ≠ y) :
    T.GermLaw y i (T.axis i) T.sample T.unaryPrimeRead

namespace Tower
export HaveUnaryGerm (unaryGermLaw)
end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
