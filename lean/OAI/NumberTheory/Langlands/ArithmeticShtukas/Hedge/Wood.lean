module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.WoodRaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Oak
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reflex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalN
public import OAI.NumberTheory.Langlands.OpSb
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Reversal square on arithmetic windows

For any two reversed arithmetics as in Hedge, use the opposite of
the emitter window category as a presentation of the primal window
category with its tail products and evaluation lengths. The
identification is the arithmetic reversal, with its `windowFlip`
isos for all reductions, and the comparison preserves tail structure
and actual reduction tensorators (not just tensor products of
objects) even though the emitter prefix product need not be
defined from this reversal. Specialization of all cuts corresponds.

This is *raw*, before repetition. Thus we can also do the prescription
for repetition using this very presentation of the primal raw windows.
Relevant not just to passive coefficients, but also to width ingredients
across general coefficient calculations in this presentation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Wood

open CategoryTheory.Langlands
open ArithmeticIntersections Arith Reforest
open scoped Ac WindowOp

variable {R S : Arith} [SlopeTensor R] [SlopeTensor S]
  {v : R.Place} {w : S.Place} [v.Central] [w.Central] [Abel v.Tors.op]
  [StarTensor v.Tors] [WindowTensor v.Tors]
  {r : Reversal R S} (h : r.Reflects v w)
  [EvalSimplex] (a : h.Agrees)

@[implicit_reducible] def value : Oak v.Tors.op w.Tors :=
  wood (h.mirror a)

theorem underlying : (value h a).toAF = h.flipT.op := rfl

theorem length (e : v.Eval) (f : w.Eval) (m : h.Matches e f) (X : v.Tors.op) :
    evlen f.asLocal (value h a X) = evlen e.asLocal X.unop :=
  m.len (v.forget X.unop)

theorem length_raw (X : v.Tors.op) :
    len w.Tors (value h a X) = len v.Tors X.unop :=
  h.len_tor (v.forget X.unop)

@[implicit_reducible] def forest :
    (value h a).Bark (Low.flip v.formalT) (r.bundleT.seq w.formalT) :=
  woodBark (h.mirror a)

variable [R.NeutralTensor] [S.NeutralTensor]

@[implicit_reducible] def grove :
    (value h a).Bark (Low.flip v.formalN) ((anode r).seq w.formalN) where
  via d X := (forest h a).via d (R.nIncl X.unop).op
  nat d _ _ f := (forest h a).nat d (R.nIncl.map f.unop).op
  drop h' A := (forest h a).drop h' (R.nIncl A.unop).op
  tensor d A B := (forest h a).tensor d (R.nIncl A.unop).op (R.nIncl B.unop).op
  unit := (forest h a).unit

theorem via (d : ℝ) (X : R.N) :
    (grove h a).via d X.op =
      (w.torsSub.liftIso (h.windowFlip d (R.ofN X))).symm := rfl

variable [IsDense R] [IsDense S] [v.canSpec.Good] [w.canSpec.Good]

/-- All the way into actual primal raw reductions. -/
theorem specializes (X : R.N) (u : R.wires.pred X) (d : ℝ) :
    ((grove h a).via d X.op).hom.push
      ((value h a).sub (v.canSpec.spT (R.ofN X) u d).op) =
        w.canSpec.spT (S.ofN (anode r X.op)) (starCut r u) d := by
  rw [IsoA.push_eq_pull, via]
  rw [← (v.canSpec.spT (R.ofN X) u d).range_incl, Sb.op_range]
  erw [(value h a).equiv.exact.sub_ker, ← Mor.ker_seq]
  exact raw h (s := v.canSpec) (t := w.canSpec) (R.ofN X) d u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Wood
