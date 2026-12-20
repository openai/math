module
public import OAI.NumberTheory.EllipticRank.Arrow.Solo
public import OAI.NumberTheory.EllipticRank.Arrow.Genre

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

@[internal] abbrev Tune := z.input.Genre z.padWire

/-- Price echo at a world: report entropy ≤ four capacities plus
target rate there plus `e`. -/
@[internal] def Echo (w : Oracle.Worlds) (l : z.Tune) (x y : z.Mark)
    (a b c d : z.Table) (e : ℝˢ) :=
  ℙᵖ(l.Echo (P.db w) e x y (.gate a) (.gate b) (.gate c) (.gate d))

@[internal] abbrev tune (L : Chime (z.hall m)) : z.Tune := z.input.tune L

abbrev choir := z.input.choir z.padWire

@[internal] abbrev chord (l : z.Tune) := z.input.chord l

theorem tune_chord (L : Chime (z.hall m)) :
    L.matrix = z.chord (z.tune m L) := z.input.tune_chord L

end OAI.NumberTheory.EllipticRank.Casting.Performance
