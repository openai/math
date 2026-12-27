module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.BatonUnary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax

/-!
# Duality unary matrices
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped _root_.Matrix
variable {I : Type}

namespace UnaryCtrl

variable {u a b : I → ℝ} {x y : I → Wrd Unit}

lemma weave (hx : WrdCtrl u x) (hy : WrdCtrl u y)
    (w : ∀ i, WW.Weave (x i) (y i)) :
    UnaryCtrl u x y (fun i => (w i).mat) := by
  exact unaryCtrl_baton.mpr (Baton.weave hx hy w)

lemma ev (hx : WrdCtrl u x) :
    UnaryCtrl u (fun i => (x i).dual * x i) (fun _ => 1) (fun _ => Matrix.evalMat ℤ _) := by
  exact unaryCtrl_baton.mpr (Baton.ev hx)

lemma coev (hx : WrdCtrl u x) :
    UnaryCtrl u (fun _ => 1) (fun i => x i * (x i).dual) (fun _ => Matrix.coevalMat ℤ _) := by
  exact unaryCtrl_baton.mpr (Baton.coev hx)

lemma mate {f} (h : UnaryCtrl u x y f) :
    UnaryCtrl u (fun i => (y i).dual) (fun i => (x i).dual) (fun i => (f i)ᵀ) := by
  exact unaryCtrl_baton.mpr (Baton.mate (unaryCtrl_baton.mp h))

lemma reverse {l : Letter} (ha : Lin u a) (hb : Lin u b) (h : ∀ i, l.Before (a i) (b i)) :
    UnaryCtrl u (fun i => .ins l () (b i) * l.ballast.focus () (b i))
      (fun i => .ins l () (a i) * l.ballast.focus () (a i)) (fun _ => 1) := by
  exact unaryCtrl_baton.mpr (Baton.reverse ha hb h)

end UnaryCtrl

namespace Unary

variable {x y : Wrd Unit}

lemma weave (w : WW.Weave x y) : Unary x y w.mat :=
  (UnaryCtrl.weave (.const (0 : Unit → ℝ) x) (.const _ y) (fun _ => w)).unary ()

lemma ev (x : Wrd Unit) : Unary (x.dual * x) 1 (Matrix.evalMat ℤ _) :=
  (UnaryCtrl.ev (.const (0 : Unit → ℝ) x)).unary ()

lemma coev (x : Wrd Unit) : Unary 1 (x * x.dual) (Matrix.coevalMat ℤ _) :=
  (UnaryCtrl.coev (.const (0 : Unit → ℝ) x)).unary ()

lemma mate {f} (h : Unary x y f) : Unary y.dual x.dual fᵀ :=
  (h.ctrl (0 : Unit → ℝ)).mate.unary ()

lemma reverse {l : Letter} {a b} (h : l.Before a b) :
    Unary (.ins l () b * l.ballast.focus () b) (.ins l () a * l.ballast.focus () a) 1 :=
  (UnaryCtrl.reverse (.const (0 : Unit → ℝ) a) (.const _ b) (fun _ => h)).unary ()

end Unary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
