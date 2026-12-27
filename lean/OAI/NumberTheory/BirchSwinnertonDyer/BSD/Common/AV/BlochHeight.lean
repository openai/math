module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.HeightFactsAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.RatLog

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

variable (A : AV ℚ) {ι : Type} [Finite ι] (q : ι → A.dual.pts ℚ)

theorem blochLog_localLog (x : (A.bloch q).pts ℚ) (i : ι) (v : Place ℚ) :
    A.poincare.localLog (algebraMap ℚ ℚ) v (x.frame i) =
      A.blochLog q (algebraMap ℚ v.Completion) ((A.bloch q).extend ℚ v.Completion x) i := by
  exact A.poincare.localLog_rat (x.frame i) v

theorem blochLog_finite (x : (A.bloch q).pts ℚ) (i : ι) :
    (Function.support (fun p : Nat.Primes =>
      A.blochLog q (algebraMap ℚ ℚ_[p]) ((A.bloch q).extend ℚ ℚ_[p] x) i)).Finite := by
  exact A.poincare.adicLog_finite (x.frame i)

theorem blochLog_real_eq_of_forall_eq_zero (x : (A.bloch q).pts ℚ)
    (h : ∀ p : Nat.Primes,
      A.blochLog q (algebraMap ℚ ℚ_[p]) ((A.bloch q).extend ℚ ℚ_[p] x) = 0) (i : ι) :
    A.blochLog q (algebraMap ℚ ℝ) ((A.bloch q).extend ℚ ℝ x) i =
      -A.height (algebraMap ℚ ℚ) x.base (q i) := by
  have y : (A.poincare.obj (algebraMap ℚ ℚ)).snd (x.frame i) = q i :=
    (x.snd i).trans (A.dual.map_id _)
  rw [height,← y,← x.fst i]
  exact A.poincare.real_eq_of_zero (x.frame i) (fun p => congrFun (h p) i)

theorem blochLog_complex (x : (A.bloch q).pts ℝ) :
    A.blochLog q (algebraMap ℚ ℂ) ((A.bloch q).extend ℝ ℂ x) =
      A.blochLog q (algebraMap ℚ ℝ) x :=
  A.poincare.blochLog_map q _ (IsScalarTower.algebraMap_eq ℚ ℝ ℂ).symm
    (fun a => Complex.norm_real a) x

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
