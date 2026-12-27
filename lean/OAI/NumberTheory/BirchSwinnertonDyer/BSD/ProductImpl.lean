module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

/-!
# Normalized modulus expressed via valuation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open LocalFld NumberField WithZero

variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

lemma FPlace.modulus_eq (x : v.Completionˣ) :
    (Place.finite v).modulus x = (v.q : ℝ) ^ (-(ord v.Completion x).toAdd) := by
  rw [← v.card_localRes]
  exact norm_pow_finrank v.Completion v.p x

lemma FPlace.modulus_eq_toNNReal (x : v.Completion) {b : NNReal}
    (h : (v.q : NNReal) = b) (hb : b ≠ 0) :
    (Place.finite v).modulus x =
      WithZeroMulInt.toNNReal hb (val v.Completion x) := by
  subst b
  by_cases hx : x = 0
  · subst x
    rw [(Place.finite v).modulus_zero, map_zero, map_zero, NNReal.coe_zero]
  lift x to v.Completionˣ using (isUnit_iff_ne_zero.mpr hx)
  rw [v.modulus_eq, val_eq_exp_neg_ord, WithZeroMulInt.toNNReal_neg_apply hb exp_ne_zero,
    NNReal.coe_zpow, NNReal.coe_natCast]
  rfl

lemma ProductImpl.norm_pow_localDegree (x : K) :
    ‖algebraMap K v.Completion x‖ ^ v.localDegree = FinitePlace.mk v.toPrime x := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def, ← v.val_algebraMap]
  exact v.modulus_eq_toNNReal _ (congrArg Nat.cast v.q_eq) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
