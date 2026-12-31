module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Extension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar

/-!
# Arithmetic wide markets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Arith
open scoped PrimeCentral

variable [VerticalSystem] {B : Base} {N : Type} [Nontrivial N]
    [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

/-- Market with arithmetic licenses for plays, wide sensors and background charges. -/
structure Licensed (S : Station X) (M : Market S.samples) : Prop extends
    HasPlayLaw S M where
  widen : M.Widen
  settle {L} [Finite L] (x : Play B N L)
      {E} (h : Finset.Nonempty E) (y : Settlement X (.standard h) L) (e : ℝ) :
    x.Integral →
    X.generic.ofTrial (x.paint 0) ≤ y.voucher.shift (e / E.card : ℝ) →
    M.Compare E (fun _ => S.render x) (y.payment S) e

class LicenseTheorem [VerticalSystem] : Prop where
  license {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [B.Regular] [Full B.R] {N : Type} [Nontrivial N]
    {X : Roster B N} (S : Station X) :
    ∃ M : Market S.samples, M.Law ∧ Licensed S M

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

