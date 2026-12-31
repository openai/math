module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimFactor
import OAI.NumberTheory.Langlands.LiftFrames
import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorClosure

/-!
# Universal property of trimming
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open scoped Ac


theorem lift_equiv
    {C : Ac} {D : Ac} {E : Ac} [Tensor C] [Tensor D] [Tensor E]
    (F : TFun C E) (G : TFun D E) (h : G.IsEquiv) :
    ∃ T : TFun C D, Nonempty (TI (T.seq G) F) := by
  let l : F.LiftFrames G.toAF :=
    { has := fun _ _ _ => True
      exists_has := fun X => by
        obtain ⟨Y,⟨i⟩⟩ := h.essSurj (F X)
        exact ⟨Y,i,trivial⟩
      carries := fun {_ _ i _ _ j} _ _ f => by
        obtain ⟨f',e⟩ := h.full ((i.hom ≫ₐ F.map f) ≫ₐ j.inv)
        exact ⟨f',j.seq_hom_eq_iff.mpr e⟩ }
  obtain ⟨T,i,_⟩ := l.tensor h.faithful ⟨trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  exact ⟨T,⟨i⟩⟩

public theorem factor_proved : TrimFactorAPI := by
  let := TensorFactorAPI.proved.{0}
  constructor
  intro R T L _ _ _ m s h
  obtain ⟨F,⟨i⟩⟩ := lift_equiv m.cT s.cT h
  exact factor m s F i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
