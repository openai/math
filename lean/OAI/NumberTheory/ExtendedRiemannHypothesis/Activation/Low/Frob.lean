module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Local
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Read
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob

/-!
# Frobenius tag certificate of a sensor

A sensor on a Frobenius translate of a signal supplies a tag-one
certificate for the signal, with profile given by the same tent
rescaled by the prime.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Primes
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {K : Type} [Field K] [NumberField K]
variable {L X : Type} {v : FinPlace K} {g : Gal(K/ℚ)}

/-- Convert a read of a Frobenius translate to a tag-one certificate. -/
private lemma frobTag_aux {T : Bose v.whole L X} {x : L → 𝓞 K} {f : PL}
    (hf : IsFrob v g) (hr : T.Read (Signal.C (v.toWhole ∘ (g • x))) f) :
    T.Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ x)) (f.rescale v.resPrime.val) := by
  apply Bose.Tag.frob hr
  · have h : (v.resPrime.val : L → v.whole) ∣
        (v.toWhole ∘ x) ^ v.resPrime.val - v.toWhole ∘ (g • x) := by
      have each (l : L) : (v.resPrime.val : v.whole) ∣
          v.toWhole (x l) ^ v.resPrime.val - v.toWhole (g • x l) := by
        rw [← map_pow, ← map_sub]
        apply v.resPrime_dvd_whole hf.1
        rw [v.residue_toWhole_eq_zero]
        simpa using neg_mem (hf.2 (x l))
      choose y hy using each
      exact ⟨y, funext hy⟩
    simpa only [map_natCast, map_sub, map_pow] using map_dvd (Signal.C (X := X)) h
  · intro P
    have hp : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    rw [PL.rescale_apply, mul_div_cancel₀ _ hp, Nat.cast_smul_eq_nsmul]

namespace Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.frobTag {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {t : Tent}
    (V : View Plane L) (hf : IsFrob v g) (h : S.Has (g • z) t) :
    ((S.map v.toWhole).bose V).Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ z))
      (t.mask.profile.rescale v.resPrime.val) :=
  frobTag_aux hf ((h.map _).read V)

end Activation.Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
