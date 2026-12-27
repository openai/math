module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Action

/-!
# Test object: square of the Tate coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open CategoryTheory Module Common P4 Hodge
open scoped _root_.Matrix ComplexConjugate

@[instance_reducible] def double : Primary :=
  Primary.low_tate.shift 1 HighOn.enabled

lemma weight_double : double.obj.DRWeights 2 2 :=
  Coeff.DRWeights.tate.twist

lemma entry_double (S : Set Nat.Primes) : Entry S double :=
  fun p _ => (Coeff.GoodAt.tate p).twist

lemma double_act (p : Nat.Primes) (g : GalAbs ℚ) (i j : Unit) :
    double.obj.act p g i j = (cyc ℚ p g).val ^ 2 := by
  change (Coeff.tate.shift 1).act p g i j = _
  rw [Coeff.shift_act, pow_one, Matrix.smul_apply, Coeff.tate_act_apply, smul_eq_mul, sq]

variable (p : Nat.Primes)

@[no_expose] def doubleBasis : Basis Unit ℚ_[p] (double.dR p) :=
  P6.SampleSeed.tate.bp 1 p

def doubleCol : double.dR p := doubleBasis p ()

lemma doubleCol_per : Periods.col p (doubleCol p).val () = (BDR.t p ^ 2)⁻¹ :=
  P6.SampleSeed.cp_tate 1 p

lemma height_double : double.height = 2 := by
  refine le_antisymm (double.height_le (by decide)
    (weight_double.mono (by decide) le_rfl)) ?_
  by_contra! hn
  have h := double.height_eq_one.mp (show double.height = 1 from
    le_antisymm (by omega) double.one_le_height)
  obtain ⟨q⟩ := (inferInstance : Nonempty Nat.Primes)
  have a := ((MatRep.drWeights_iff ..).mp (weight_double.localRep q)).2.2
  have b := ((MatRep.drWeights_iff ..).mp (h.localRep q)).2.1
  have c := b.symm.trans a
  apply (doubleBasis q).ne_zero ()
  have f := SetLike.ext_iff.mp c (doubleBasis q ())
  exact f.mp trivial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
