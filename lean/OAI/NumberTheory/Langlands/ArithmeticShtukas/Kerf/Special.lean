module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
# Through specialization

Criterion on a year of the Career.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications

variable {B : Backdrop} {W : WireSys B.N}

def SpecialSend (x : Tailor W) {u v : x.a.View}
    (s : (x.a.eye u).Slide (x.a.eye v)) : Prop :=
  ∀ (X : B.N.op) (p : W.op.pred X),
    (s.down (x.wire X)).push ((x.special v).sp p) ≤
    s.incl.sub ((x.special u).sp p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
