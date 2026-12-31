module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero

/-! # Evaluating the counit on fibers -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {X Y : Spc} {S : Site}

public lemma Sh.reviewAt_fiber (A : Sh S X) (f : X ⟶ Y)
    (q : S.Pt Y) (p : S.space q.probe ⟶ X) (e : p ≫ f = q.x)
    (x) (s : (A.pull (pb.fst f q.x)).gammaObj)
    (h : A.fiber f q 0 x = (A.pull (pb.fst f q.x)).enter s) :
    A.reviewAt f ⟨_,p⟩ (show _ = q from congrArg (Pt.mk q.probe) e) x =
      s.val ⟨_, pb.lift p (𝟙 _) e⟩ := by
  obtain ⟨r,q⟩ := q
  change S.space r ⟶ X at p
  change p ≫ f = q at e
  subst q
  let z := (⟨_,p⟩ : S.Pt X)
  have w := A.review_fiberTo f z x
  let v := pb.lift p (𝟙 _) (show p ≫ f = _ ≫ (p ≫ f) from rfl)
  let B := A.pull (pb.fst f (p ≫ f))
  have e : A.probeSec z ((A.review f).pt z x) = B.gammaPull v s :=
    (A.pull p).enter_bijective.1
      (w.trans ((congrArg (B.pullH v 0) h).trans (B.pullH_enter v s)))
  exact (A.probeSec_id z _).symm.trans (congrArg (fun a => a.val ⟨_,𝟙 _⟩) e)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
