module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Refinable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL

/-! # Arithmetic representation of a stabilized packet UL -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

/-- Internal API for the Mega construction. The input is a frame U (small index)
and an Outcome (the arithmetic stabilization). We fit U to the Space UL,
having a Mega representation realizing its gauge.
-/
class Theory : Prop where
  model {I : Type} (U : UFrame I) [U.CI] (h : Cardinal.mk I ≤ Cardinal.continuum)
      {R : Arith} [R.Ambient] {W : Wires R} (O : Outcome W)
      (hw : ∀ t, (W.bundle t).rank = 1) :
    ∃ (M : Mega W) (Q : Space.UL U (fun _ => O.space) M.space),
      Refinable M.m ∧ M.Quality ∧ M.Realizes (Q.gauge (fun _ => O.gauge)) ∧
      ∀ {X : Word} (e : X.Placement) {a} (x : (W.obj X).arrayPP.pred a),
        M.put e x = Q.cls (fun _ => O.put e x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
