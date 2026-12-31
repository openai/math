module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Align
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# Alignment over a diagonal thread
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Spindle

open Arith
open scoped Ac

variable {R S : Arith} {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S} {m : Map R S}

/-- Renders diagonal persistence of a spindle as an actual alignment.
In particular, given `Thread` and a postcomposition identifying a strong-extension
map `m`, we have all carrier isos comparing the extended spindle with the designated one. -/
@[implicit_reducible]
def Thread.align {s : Spindle R} {t : Spindle S} {K : Set GField}
    (l : Thread p (fun _ => s) t K) (d : Diagonal p m) :
    Align m s t K where
  iso _ hw := (d.bridge _).comp (l.bridge _ hw)
  L {w} hw e he := by
    have x := ((d.cut (s.X w) ((s.node w).L e)).via ((d.bridge _).comp (l.bridge _ hw)))
    rw [Bridge.via_comp] at x
    exact x.unique ((l.trace hw).L he)
  slot {w} hw F hF f := by
    have x := ((d.cut (s.X w) (s.slot w F f)).via ((d.bridge _).comp (l.bridge _ hw)))
    rw [Bridge.via_comp] at x
    exact x.unique ((l.trace hw).slot hF f)
  rad h := by
    rw [← l.rad h, ← d.mor, Bridge.comp_hom, Bridge.comp_hom]
    rw [← Bridge.mor_seq, ← Bridge.mor_seq]
    simp

end Spindle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
