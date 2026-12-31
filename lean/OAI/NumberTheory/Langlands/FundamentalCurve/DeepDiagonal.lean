module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# A deeper crossing principle on the diagonal

This will use a stronger evaluation-law assertion, derived from the DL
germ formula over the primes, not just the direct construction of
the diagonal places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower

open ArithmeticIntersections Arith TimeGroup _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {y : J} {r : ℝ} {t : Tape B.P r}

namespace Level

namespace IsTape

variable {L : T.Level} {l : t.Label L.K} (hl : L.IsTape l) {w : ℝ}

/-- The tape kernel placed on a product axis. -/
def prodKernel (j : J) (hw : 0 ≤ w) (x : Profile L.K) :
    (T.prod J).pred (hl.tape.neutral hw).inN :=
  T.enter j (l.kernel w x)

end IsTape

/-- Triangle inequality hypothesis. Read: the cost on the horizontal
profile `x` can pay for reaching `g` vertically and depth `b` on the diagonal. -/
def CoversDiagonal (L : T.Level) (x g : Profile L.K) (b : Profile T.K) : Prop :=
  ∀ᵐ z ∂kappa T.K, 0 < b z → ∀ a, 0 < g a →
    b z ≤ TimeGroup.scale a * (x (a * TimeGroup.map L.proj z) - g a)

end Level

namespace Active.Diagonal

/-- Stronger through-barrier estimate than `Good`'s leakage axiom, here
stated at Lie levels. -/
structure Deep {e : T.Active y} (d : e.Diagonal) : Prop where
  through (i : J) (hi : i ≠ y) {r : ℝ} {t : Tape B.P r} {q : LieQuotient T.K}
    {l : t.Label q.G} (hl : (Level.lie q).IsTape l)
    {x g : Profile q.G} {b : Profile T.K}
    (h : (Level.lie q).CoversDiagonal x g b) {w : ℝ} (hw : 0 ≤ w) :
    let U := e.F.bundle (hl.tape.neutral hw).inN
    let k := e.cut (hl.prodKernel y hw g)
    U.Rational k →
      U.sat (e.cut (hl.prodKernel i hw x)) ≤
        U.sat k ⊔ U.shadow (d.negative i hi b +ᵥ U.form)

end Active.Diagonal

end Tower

open ArithmeticIntersections Arith

class DeepDiagonalAPI : Prop where
  deep {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] {J : Type} [Finite J]
    {y : J} {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good] : d.Deep

namespace Tower.Active.Diagonal

variable [DeepDiagonalAPI] {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] {J : Type} [Finite J]
    {y : J} {e : T.Active y} [e.Valid]

theorem deep (d : e.Diagonal) [d.Good] : d.Deep := DeepDiagonalAPI.deep d

end Tower.Active.Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve
