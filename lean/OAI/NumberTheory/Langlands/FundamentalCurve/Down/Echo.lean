module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cam

/-!
# Echo principle

Stable realization of an event endomorphism across horizontal displays,
regardless of the arithmetic data used. Application to uniform lift of
spectator labels under moves.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith ED
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {T : Arith}
variable {C D : Ac.{0}} [Abel C] [Abel D] [Tensor D] [Measured D]
variable (j : AF C D) (g : TFun T.G D)

/-- Per-width camera lens around an arithmetic lift of a fixed family. -/
abbrev EchoSeat (X : Diagram d C) (A : Diagram d T.B) :=
  ∀ W, Lens g.toAF (T.gen (A W)) (j (X W))

variable {j g} {X : Diagram d C} {A : Diagram d T.B}

def EchoSeat.Respects (i : EchoSeat j g X A) : Prop :=
  ∀ {W V} (a : Division.Arrow W V),
    (i W).send (i V) (T.gen.map (A.map a)) = j.map (X.map a)

open scoped Classical in
/-- Extension of a base endomorphism to all widths; zero if nonexistent. -/
def echo (X : Diagram d C) (f : Mor (X 0) (X 0)) : ∀ W, Mor (X W) (X W) :=
  if h : ∃ u, X.Natural X Set.univ u ∧ u 0 = f then h.choose else fun _ => 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ArithmeticIntersections Arith ED
open scoped Ac

/-- Uniform across arithmetic lifts. -/
class EchoAPI [Division] : Prop where
  fixed {T : Arith} {s : Scalar T} (hs : s.Valid)
    {d : Type} [Fintype d]
    {C D : Ac.{0}} [Abel C] [Abel D] [Tensor D] [Measured D]
    {j : AF C D} (hj : j.Exact) (inj : j.Faithful)
    {g : TFun T.G D} (tight : g.toAF.Scales 1)
    {X : Diagram d C} {A : Diagram d T.B}
    (hA : s.Horizontal A) {i : EchoSeat j g X A} (hi : i.Respects)
    (f : Mor (X 0) (X 0)) (u) (hu : A.Natural A Set.univ u)
    (h0 : (i 0).send (i 0) (T.gen.map (u 0)) = j.map f) :
    ∀ W, (i W).send (i W) (T.gen.map (u W)) = j.map (echo X f W)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
