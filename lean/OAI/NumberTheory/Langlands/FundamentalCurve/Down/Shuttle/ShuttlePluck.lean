module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleSignal
import OAI.NumberTheory.Langlands.ED.Code.Axes
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Signature via row substitution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

open ArithmeticIntersections Torsion Code

variable [Division] [TorsionData] [Phases]
  {T : Arith} {s : Scalar T}
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] {g : TFun T.G C}
  {d e : Type} [Fintype d] [Fintype e]

variable [TorsionLaws]

omit [Phases] in
lemma by_eval {D : Ac.{0}} (B : Diagram d D)
    {W V W' V'} (h : W = W') (k : V = V')
    {a : Division.Arrow W V} {b : Division.Arrow W' V'} (e : arEval a = arEval b) :
    Fits (.ofEq (congrArg B h)) (.ofEq (congrArg B k)) (B.map a) (B.map b) := by
  subst W' V'
  rw [TorsionLaws.injective _ _ e]
  exact Fits.refl _

variable [InfiniteLaws]

lemma tuned (p : d → P) (t : P) :
    arEval (arrowOf 0 (0 + Width.sq p) (thetaAlong p t)) = thetaAlong p t :=
  arEval_arrowOf (by rw [add_sub_cancel_left]; exact thetaAlong_mem ..)

lemma row {D : Ac.{0}} {B : Diagram e D} {M : Matrix d e P}
    [DecidableEq d] (i : d) {X : D} {v : Mor (B 0) X} {F}
    (h : Needle B v (M i) F) :
    Signal (tune (B.subst M) (Pi.single i 1)) ((rowBase B M).hom ≫ₐ v) F := by
  have w : (0 + Width.sq (Pi.single i 1)).pull M = 0 + Width.sq (M i) := by
    rw [zero_add, Width.sq_pull, Matrix.single_one_vecMul, zero_add]; rfl
  refine (needle_iff.mp h).iso fun t => by_eval B (Width.zero_pull M) w ?_
  funext x
  rw [TorsionLaws.eval_pull, tuned, tuned, thetaAlong, thetaAlong, single_dotProduct, one_mul]
  rfl

lemma pluck [PencilExtension.{0}] (hs : s.Valid) (tight : g.toAF.Scales 1)
    {A : Diagram d T.B} (hA : s.Horizontal A)
    {B : Diagram e C} {M : Matrix d e P}
    (u) (hu : (A.post (fiber g)).Natural (B.subst M) Set.univ u)
    (mono : ∀ W, (u W).Monic)
    {X : C} (v : Mor (B 0) X) {F : d → P → Mor X X}
    (hF : ∀ i, Needle B v (M i) (F i)) :
    Beacon (A.post (fiber g)) (u 0 ≫ₐ (rowBase B M).hom ≫ₐ v) F := by
  classical
  intro i
  apply needle_iff.mpr
  have h t : tune (A.post (fiber g)) (Pi.single i 1) t ≫ₐ u _ =
      u 0 ≫ₐ tune (B.subst M) (Pi.single i 1) t := hu trivial trivial _
  refine (row i (hF i)).pull h fun he => ?_
  have m := (mono 0).seq he.monic
  rw [← h] at m
  have m := Mor.Monic.of_seq m
  exact m.isIso ((balance hs tight hA).mp m)

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
