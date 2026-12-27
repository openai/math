module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Water
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl.WaterImpl

/-! # Transport on slices by the scalar walk matrix -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory LegTwist

variable {I : Type} {p : Nat.Primes} {A : Primary} {x y : I}
variable {cx cy : ℝ} {E : Cut Seam} {P : Pole}
variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] (S : Sense R p I)
variable {ps : List (Cut (SBase p I))}

lemma walk_tran
    (ne : x ≠ y) (hf : Forward E.val cx cy) (hp : Pays A E.val true P)
    (hk : S.Killed (shallow ps) (edgeCut x y E))
    (mx : S.Moored (shallow ps) x) (my : S.Moored (shallow ps) y)
    (i k) {t t' : SBase p I}
    (paid : plain t + STw.ofTT p (WAtom.tran A x y cx cy E true P).cost ≤ plain t') :
    (S.lagoonAt ps t).hom ≫
      ((S.white (.ins (.plus A) y cy) none (by simp) my).ι k).app (plain t) ≫
      ((WAtom.tran A x y cx cy E true P).eval S (shallow ps)).app _ _ paid ≫
      ((S.white (.ins (.plus A) x cx) none (by simp) mx).π i).app (plain t') =
    (S.walk x y E ps (A.job p .toX cx cy) (SBase.ordPin p x ⟨P,hp.nonneg⟩) i k).app t t'
      ((paid_plain ..).mp paid) ≫ (S.lagoonAt ps t').hom := by
  exact Impl.walk_tran S ne hf hp hk mx my i k paid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
