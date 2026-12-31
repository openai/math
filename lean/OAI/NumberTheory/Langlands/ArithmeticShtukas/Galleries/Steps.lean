module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Platforms
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.OppositeUL

/-!
# Lag prescription with negative Step

Any model of the opposite of each lock system. `steps_back`:
the square into Step, using the very same placing embedding
(read oppositely on both source and target cuts).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac Topology
open FundamentalCurve WireSys Filter

variable {N : Ac.{0}} [Tensor N] {I : Type} {U : UFrame I}

def returnUL {S : WireSys N} {D : WireSys N.op}
    (r : UL U (fun _ => S.op) D) :
    UL U (fun _ => S) D.op :=
  (Hedge.opUL r).preIso (fun _ => S.opOp) (fun _ => S.surjective_opOp)

theorem returnUL_cls {S : WireSys N} {D : WireSys N.op}
    (r : UL U (fun _ => S.op) D) {X : N} (p : I → S.pred X) :
    (returnUL r).cls p = D.toOp _ (r.cls (fun i => S.toOp _ (p i))) := rfl

variable [HasWireExtensions.{0}] [Serre.Available.{0}]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
         {L : T.Lock} {J : Type} [Finite J] {z : I → J → T.Z}
  {S : WireSys B.R.N} {e : L.unary.Emb S} {f : (L.prod J).Junction (fun _ : I => S)}

set_option backward.isDefEq.respectTransparency.types false in
theorem Voyage.steps_back (h : Voyage U z e f)
    (m : (L.prod J).op.Model) (a : L.unary.op.Model) :
    ∃ s : WireSquare m.wire (a.diagonal U),
      Places U z (returnUL (a.diagonalUL U))
        ((s.cut.comp m.cut).op.comp (L.prod J).opOp) := by
  let D := (a.diagonal U).wireSys
  obtain ⟨g,hg,-⟩ := h.places (returnUL (a.diagonalUL U))
  obtain ⟨s,hs⟩ := m.lift ((D.opOp.inv D.surjective_opOp).comp g.op)
  refine ⟨s, ?_⟩
  rw [hs]
  intro j X x
  exact Eq.trans (D.opOp.app_inv D.surjective_opOp (X := X.op) (g (L.axis j x))) (hg j x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
