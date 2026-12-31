module

public import OAI.NumberTheory.Langlands.CloudTurn
public import OAI.NumberTheory.Langlands.Opp
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp

/-!
# Amplifying after turning a cloud
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

set_option autoImplicit false

variable (A : Cloud) [A.Central] [Abel A.C.op] [QLinear A.op.C]
  [Wires.ExtensionKit.{0,0}]
  (d : {x : ℝ // 0 < x})
  {K : Ac.{0}} [Tensor K] (G : TFun K A.N)
  {S : Store} {B : ChartBook S} {M : PackOn B K} {P : WireSys K}
  (D : P.Amplifier M ((A.R.port d.property).sys.pull G))

/-- Turn and narrow the target of an amplifier. -/
def turnAmp :
    P.op.Amplifier M.op ((A.op.armor.port d).sys.pull (A.turnWire G)) :=
  D.op.post (A.armorTurn d G)

theorem turnAmp_close (i : B.Chart) {X : K} (p : P.pred (M.bat i ⊗ₒ X)) :
    (A.turnAmp d G D).close i (X := X.op) (P.toOp (M.bat i ⊗ₒ X) p) =
      A.turnCut d (Y := G X) (D.close i p) := rfl

theorem turnAmp_base {X : K} (p : P.pred X) :
    (A.turnAmp d G D).base (P.toOp X p) = A.turnCut d (Y := G X) (D.base p) := rfl

theorem turnAmp_dances (ρ : S.Hom A.S)
    (h : D.Dances ρ (fun X => (A.R.controller d).storage (G X))) :
    (A.turnAmp d G D).Dances ρ (fun X => (A.op.armor.ctrl d).storage (A.turnWire G X)) where
  support {X} i p :=
    A.supports_turnCut d _ _ (h.support i (X := X.unop) p)
  equiv {m i j} hm {X} p := by
    let q : P.pred (M.bat i ⊗ₒ X.unop) := p
    refine (A.move_turnCut d (Y := G X.unop) (D.close i q) _).trans ?_
    refine (congrArg (A.turnCut d (Y := G X.unop)) (h.equiv hm q)).trans ?_
    exact congrArg ((A.turnAmp d G D).close j (X := X)) (M.relocate_op P hm q)

end OAI.NumberTheory.Langlands.Cloud
