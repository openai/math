module
public import OAI.NumberTheory.BSD.C05.TensorWall.Frame
public import OAI.NumberTheory.BSD.C05.Env.Ext

/-!
# Rank-ultraproduct realization goal

Here is the existence version needed by the curve construction:
a rational tensor wall with triangle and marker payload.
In the implementation we'll have a richer statement also identifying
the links to the ultraproduct, and allowing real widths instead, to
deduce the rational → real extension principle.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.TensorWall

open C05

class RealizeGap : Prop where
  realize {I : Type} {u : Ultrafilter I} {A B : Env}
      (e : A.Ext B u)
      {Y : I → Frame ℚ A.C}
      (h : Approach u Y) (ht : ApproxTriangle u Y)
      {M : MarkAlg} {m : ∀ i, (Y i).Mark M}
      (hm : MarkApproach u Y A.scalars m) :
    ∃ W : TensorWall ℚ B.C, W.Triangle ∧ Nonempty (W.Mark M B.scalars)

end OAI.NumberTheory.BSD.TensorWall
