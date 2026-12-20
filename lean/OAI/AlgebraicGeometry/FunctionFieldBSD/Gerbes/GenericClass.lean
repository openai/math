module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.GenericLine
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.AbsClass
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Generic
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord


public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} [Fld.Generic]

lemma br_zero_generic (X : SchFT k) [Smooth X.π] [IsIntegral X.X]
    {z : KummerRoot.On n X.X} {g : X.X.Gerb} {x}
    (h : g.HasClass z x) (hn : (n : k) ≠ 0) (he : g.GenericLine) :
    Mu.expU z 2 x = 0 := by
  let η : Sp X.X.functionField ⟶ X.X := X.X.fromSpecStalk (genericPoint X.X)
  have : Flat η := inferInstanceAs (Flat (X.X.fromSpecStalk _))
  have : Mono η := inferInstanceAs (Mono (X.X.fromSpecStalk _))
  apply Fld.Generic.br X η hn
  · rw [← map_nsmul, (h.pow n).br_zero_iff, h.killed]
    exact ⟨1, map_one _⟩
  · rw [Mu.brPull, Mu.pullU_expU, (h.pull η).br_zero_iff]
    exact he

end OAI.AlgebraicGeometry.FunctionFieldBSD
