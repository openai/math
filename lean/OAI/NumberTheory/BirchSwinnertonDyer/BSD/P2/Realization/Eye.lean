module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Prime-power eyes

Tests in the ambient category with length normalized by
`max n 1 * log p`. We allow `n=0` with trivial test.
See also `Sensors` for the measurement laws.
-/

namespace BSD.P2.Realization

open Log P3 SharedCat

variable (R : Realization)

abbrev eye (p : Nat.Primes) (n : ℕ) := R.eval.obj (CoeffMod.cyc (p.val ^ n))

def eyeUnit (p : Nat.Primes) (n : ℕ) : ℝ := (max n 1 : ℕ) * Real.log p.val

variable (p : Nat.Primes) (n : ℕ)

lemma eye_bc :
    R.eye p n = Raw.baseChange (R.reduce (p.val ^ n)) ⋙ Raw.evaluate _ := rfl

lemma eyeUnit_pos : 0 < eyeUnit p n :=
  mul_pos (by positivity) (Real.log_pos (by exact_mod_cast p.prop.one_lt))

lemma eyeUnit_log {n : ℕ} (hn : n ≠ 0) :
    eyeUnit p n = Real.log (p.val ^ n : ℕ) := by
  rw [eyeUnit, max_eq_left (Nat.pos_of_ne_zero hn), Nat.cast_pow, Real.log_pow]

lemma eye_zero (X : Raw R.A) : IsZero ((R.eye p 0).obj X) := by
  unfold eye; rw [pow_zero]
  exact (R.eval.flip.obj X).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (ZMod 1))))

@[instance_reducible]
def eyeLen : Len R.sat.RAb ENNReal where
  toFun X := elen X / ENNReal.ofReal (eyeUnit p n)
  zero' h := by
    rw [show elen _ = 0 from (LengthInf.std _).zero' h, ENNReal.zero_div]
  nonneg' _ := bot_le
  iso' e := congrArg (· / _) ((LengthInf.std _).iso' e)
  exact' h := (congrArg (· / _) ((LengthInf.std _).exact' h)).trans ENNReal.add_div

@[instance_reducible]
def eyes : SensorSystem R.A (fun _ : Nat.Primes × ℕ => R.sat.RAb) where
  len i := R.eyeLen i.1 i.2
  eval i := R.eye i.1 i.2
  additive _ := by infer_instance

lemma eyes_len (X : R.sat.RAb) :
    R.eyes.len (p,n) X = elen X / ENNReal.ofReal (eyeUnit p n) := rfl

lemma eyes_rk {X Y : R.sat.RAb} (f : X ⟶ Y) :
    (R.eyes.len (p,n)).rk f = erk f / ENNReal.ofReal (eyeUnit p n) := rfl

lemma eyes_eval : R.eyes.eval (p,n) = R.eye p n := rfl

lemma eyes_faithful : R.eyes.Faithful :=
  fun _ _ h => LengthInf.faithful
    ((ENNReal.div_eq_zero_iff.mp h).resolve_right ENNReal.ofReal_ne_top)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
