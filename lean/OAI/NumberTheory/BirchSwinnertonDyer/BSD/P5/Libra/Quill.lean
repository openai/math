module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LiftAndTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

/-!
# A zero-cost sensor operation

At one axis and common cutoff, from weights [0,1] to the
square of Tate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

lemma quill {C : Context} (V : Primary) (h : V.obj.DRWeights 0 1)
    (v : Matrix Unit V.obj.ι ℤ) (W : WX C) (x : W.I) (c : ℝ) :
    W.ZeroKeys (fun i =>
      (WAtom.coeff (W.voice V x c i) (W.voice double x c i) v).op) := by
  have hd : double.obj.DRWeights 1 2 := weight_double.mono (by decide) le_rfl
  intro s
  refine ⟨by simp, ?_, by simp⟩
  exact WOp.weights_avail (.atom (.plus V) ()) (.atom (.plus double) ()) x c h hd v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
