module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofCover
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofStable
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rank

/-! Bridge jet inputs. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open AG

theorem unaryStableInput [JetDivision] [CubeLaw] [Unary] : UnaryStableInput where
  eval {_ _} _ _ {_ _ _} h _ {_} _ hι x hi hx := h.eval_bijective x hi hι.symm hx

theorem unaryDivide [JetDivision] : UnaryDivide where
  divide {E F} _ _ {L s} hs {ι} _ x hi hx := by
    simpa using Curve.divide_many_field (fun i => (x i).toProj)
      ((E.project F).injective.comp hi) (fun _ => 1) Finset.univ hs
      (fun i _ => (Curve.van_one_iff_eval _ hs).mpr (hx i))

end OAI.NumberTheory.BSD.RADCOM
