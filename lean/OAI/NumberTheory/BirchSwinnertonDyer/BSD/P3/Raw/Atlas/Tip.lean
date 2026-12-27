module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs

/-!
# Concentrated comparison cone (formal)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Common SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

namespace Atlas

theorem fexactDefect {C : P4.Context} {A : Atlas K S}
    {D : Sheet C} {J : Finset ℝ} (three : 3 ≤ J.card) (h : A.FComparison D J) :
    ExactDefect (A.compactFunctorC .f D J) J.card (fun N => A.alphaC .f D J N J.card) := by
  let e : Tip.source A.ref (D.PWC .f) ⟶ A.compactFunctorC .f D J :=
    ⟨A.evalC .f D J,fun _ _ f => (A.eval_naturalityC .f D J f).symm⟩
  refine Tip.defect A.ref (D.PWC .f) (by omega : 3 ≤ (J.card : ℤ))
    (A.compactFunctorC .f D J) e h.compact_eval ?_ (fun fg => A.compact_isSESC .f D J fg)
  intro N i hi
  exact Tip.high_fiber (A.locC .f D J N) (A.placesPartsC .f D J N) i
    (Tip.high_face ((A.M N).facesC .f D) i hi.le)
    (fun w => Tip.high_face ((A.L N w.val).facesC .f D) (i-1) (by omega))

end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
