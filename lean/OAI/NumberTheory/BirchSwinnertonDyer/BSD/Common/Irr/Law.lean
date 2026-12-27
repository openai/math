module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinTrace

/-!
# Expectations in the explicit formula
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr

section

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]
    (r : Irr Gal(L/K)) {v : FPlace K} (w : FPlace L)

lemma expect_frobDist (hw : w.below K = v) (n : ℤ) :
    (w.frobDist K n).expect r.char =
      (inertiaRep r.artin.ρ v.inertia).character (v.frob false ^ n) := by
  exact r.expect_frobDist' w hw n

lemma expect_ramDist (hw : w.below K = v) (u : ℝ) :
    (w.ramDist K u).expect r.char = r.d - (r.artin.codim v u : ℂ) := by
  exact r.expect_ramDist' w hw u

end

variable {F : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
    (r : Irr Gal(F/ℚ))

lemma char_conjOver (w : IPlace F) :
    r.char (w.conjOver ℚ) = (r.artin.dPlus : ℂ) - r.artin.dMinus := by
  exact r.char_conjOver' w

lemma expect_archLaw :
    (archLaw F).expect r.char = (r.artin.dPlus : ℂ) - r.artin.dMinus := by
  let := nonempty_iPlace F
  simp [archLaw, char_conjOver]

variable (p : Nat.Primes)

lemma expect_frobLaw_zpow (n : ℤ) :
    (frobLaw F p n).expect r.char =
      (inertiaRep r.artin.ρ (ratPlace p).inertia).character ((ratPlace p).frob false ^ n) := by
  rw [frobLaw, Law.expect_bind]
  refine Eq.trans ?_ (Law.expect_const (Law.uniform (AbovePrime F p)) _)
  congr 1
  ext1 w
  exact r.expect_frobDist w.1 w.2 _

lemma expect_frobLaw (n : ℕ) :
    (frobLaw F p n).expect r.char =
      LinearMap.trace ℂ _ (frobOp false r.artin.ρ (ratPlace p) ^ n) := by
  rw [expect_frobLaw_zpow, zpow_natCast, frobOp, ← map_pow]
  rfl

lemma expect_ramLaw (u : ℝ) :
    (ramLaw F p u).expect r.char = r.d - (r.artin.codim (ratPlace p) u : ℂ) := by
  rw [ramLaw, Law.expect_bind]
  refine Eq.trans ?_ (Law.expect_const (Law.uniform (AbovePrime F p)) _)
  congr 1
  ext1 w
  exact r.expect_ramDist w.1 w.2 _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr
