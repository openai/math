module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochLift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K : Type} [Field K] {F : Type} [NormedField F] {ι κ : Type}

namespace Biext
variable {A B C D : GS K} [A.IsAV] [B.IsAV] [C.IsAV] [D.IsAV]

theorem Adjoint.blochLog_pull [Finite ι] {P : Biext A B} {Q : Biext C D}
    {f : A ⟶ C} {g : D ⟶ B} {q : ι → B.pts K} {r : ι → D.pts K}
    (u : P.Adjoint Q f g) (e : ∀ i, g.app (algebraMap K K) (r i) = q i)
    (a : K →+* F) (x) :
    Q.blochLog r a ((u.blochPull e).app a x) = P.blochLog q a x :=
  funext fun i => (u.logNorm_eq (u.rel_blochPull e a x i)).symm

variable [Fintype ι] (P : Biext A B) (q : ι → B.pts K)

theorem logNorm_eval (a : K →+* F) (x : (P.bloch q).pt a) (m) :
    P.logNorm a (x.eval m) = ∑ i, m i • P.blochLog q a x i := by
  simp [FrameGrid.BlochPt.eval,blochLog_apply]

theorem blochLog_matrix [Finite κ] (M : Matrix κ ι ℤ) (a : K →+* F) (x j) :
    P.blochLog _ a ((P.blochMatrix q M).app a x) j =
      ∑ i, M j i • P.blochLog q a x i :=
  P.logNorm_eval q a x _

end Biext

namespace AV

@[simp] theorem blochLog_pull [Finite ι] {A B : AV K}
    (q : ι → A.dual.pts K) (r : ι → B.dual.pts K)
    (f : A.Hom B) (h) (a : K →+* F) (x) :
    B.blochLog r a ((blochPull q r f h).app a x) = A.blochLog q a x :=
  (Classical.choice (dualHom_isAdjoint f)).blochLog_pull h a x

@[simp] theorem blochLog_times [Finite ι] (A : AV K) (q : ι → A.dual.pts K)
    (n : ℕ) (a : K →+* F) (x) :
    A.blochLog q a ((A.blochTimes q n).app a x) = A.blochLog (n • q) a x :=
  blochLog_pull _ _ _ (A.blochTimes_eq q n) a x

@[simp] theorem blochLog_lift [Fintype ι] [Finite κ] {A B : AV K}
    (q : ι → A.dual.pts K) (r : κ → B.dual.pts K) (M : Matrix κ ι ℤ)
    (f : A.Hom B) (h) (a : K →+* F) (x j) :
    B.blochLog r a ((blochLift q r M f h).app a x) j =
      ∑ i, M j i • A.blochLog q a x i := by
  rw [blochLift,GS.comp_app,blochLog_pull]
  exact A.poincare.blochLog_matrix q M a x j

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
