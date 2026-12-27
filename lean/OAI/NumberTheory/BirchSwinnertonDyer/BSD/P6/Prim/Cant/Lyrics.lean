module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Dues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Finale

/-!
# Critical law in the cyclotomic specialization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)

variable [Palette]

open Brand
open scoped PowerSeries.WithPiTopology
open Finset

variable {p : Primes}

variable (τ : Branch p) (o : Gauge)
local notation "ι" => algebraMap ℤ_[p] (Λ p)
local notation "t" => gConductor

theorem eligible : refE.Eligible p (arena p t) where
  mem := arena_self ..
  degree q hq := by
    rw [mem_arena, not_or] at hq
    exact degree_two (sound_iff.mpr hq.2)

theorem fare : refE.fare p (wind τ) (arena p t) = 1 := by
  rw [EC.fare_def]
  refine prod_eq_one fun q h => ?_
  rw [mem_erase, mem_arena] at h
  have e := degree_zero (q := q)
    (fun he => (sound_iff.mp he) (h.2.resolve_left h.1))
  simp [EC.token, EC.localPoly, EC.eulerPoly, refE.ap_of_zero e, EC.detCoeff, e]

/-- Period after removing any extra marking used for the connected calculation.
In the prime-power case take an extra inert prime. Cancel at the critical
tests (`Verse.uninsert`), not in the length calculation. -/
theorem verse_plain {d : ℤ} (hd : Cleans p d) :
    refE.Verse (vane (sign τ)) p (wind τ) (arena p t)
      (sqr (sign τ) * factor (cyclic τ) o * interval τ d) (plain τ o d t) := by
  have ha := fit hd
  by_cases ht : ∃ q : Primes, q.val ∣ t ∧ q ≠ p
  · exact verse_plain_deep τ o ha ht
  obtain ⟨q,hq,hi⟩ := exists_inert (insert p (primes (gNorm d) ∪ primes 6))
  have : NeZero (gNorm d) := ⟨gNorm_eq_zero.not.mpr hd.main.ne_zero⟩
  rw [mem_insert, mem_union, mem_primes, not_or, not_or] at hq
  have hc := (q.prop.coprime_iff_not_dvd.mpr hq.2.1).symm
  have nd := sound_iff.mp hi.sound
  have hn : q ∉ arena p t := by rw [mem_arena, not_or]; exact ⟨hq.1,nd⟩
  have h := verse_plain_deep τ o (ha.mul hc) ⟨q, dvd_mul_right .., hq.1⟩
  have eq : plain τ o d (q.val * t) = refE.token p (wind τ) q • plain τ o d t := by
    have ef : fee (cyclic τ) q = algebraMap (Λ p) _ (refE.token p (wind τ) q) := by
      rw [cyclic, wheel_fee, blue_rep, refE.wheel_token hq.1 (degree_two hi.sound)]
    funext g
    rw [Pi.smul_apply, plain, plain,
      moment_extra ι o (cyclic_sight τ t) ha hc hq.1 nd, ef,
      ← Algebra.smul_def, mul_smul_comm, map_smul]
  rw [arena_mul, eq] at h
  exact EC.Verse.uninsert (arena_self ..) hn h

private lemma interval_ne {d : ℤ} (hd : Depth p d) {j} {f : Λ p →+* ℂ}
    (hf : EC.Test p (wind τ) j f) :
    f (interval τ d) ≠ 0 := by
  rw [interval, map_sub, map_pow, map_mul, map_intCast]
  apply sub_ne_zero.mpr
  intro he
  have e := congrArg (‖·‖) he
  rw [norm_pow, norm_mul, Complex.norm_intCast] at e
  have hd' : 1 < |(d : ℝ)| := lt_of_lt_of_le
    (by exact_mod_cast (show 1 < -d from by linarith [hd.1])) (neg_le_abs _)
  nlinarith [hf.norm_le (frank d)⁻¹]

variable {τ o} {h : Λ p} {N : Γ → Gauss (Λ p)}
local notation "s" => sign τ
local notation "Y" => (fun i => (vane s i : Λ p))

theorem Record.verse (hN : Record p o (cyclic τ) h N) (hne : factor (blue p) o ≠ 0)
    (Q : Gauss (Λ p)) :
    refE.Verse (vane s) p (wind τ) (arena p t)
      (h * refE.brace (cross (Λ p) Q) Y)
      (echo s Q N) := by
  obtain ⟨d,hd⟩ := exists_depth p
  rw [brace_cross]
  have ey : alpha (Λ p) Y = gUnit s := by
    rw [alpha_int, alpha_vane, gCast_gUnit]
  rw [ey]
  let m := (sqr s : Λ p) * factor (cyclic τ) o * interval τ d
  have ne (j) (f : Λ p →+* ℂ) (hf : EC.Test p (wind τ) j f) : f m ≠ 0 := by
    unfold m
    rw [map_mul, map_mul, map_intCast, cyclic_factor, hf.comm]
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (sqr_ne (sign_cases τ)))
      ((map_ne_zero _).mpr (by simpa using hne))) (interval_ne τ hd hf)
  apply EC.Verse.unsmul (c := m) _ ne
  have eq : m • echo s Q N =
      (h * (Q * gUnit s).im) • plain τ o d t := by
    funext g
    rw [Pi.smul_apply, Pi.smul_apply, hN.mirror.echo_eq, plain, ← map_smul,
      ← map_smul]
    apply congrArg (cross (Λ p))
    have e := hN.reads hd.2 g
    have b := band_gUnit (sign_cases τ) Q
    rw [Algebra.smul_def] at b
    rw [Algebra.smul_def, Algebra.smul_def] at e
    unfold m
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, map_intCast,
      sqr_eq (sign_cases τ), interval_eq τ hd.2]
    linear_combination gUnit s ^ 2 * band s Q * e +
      (algebraMap (Λ p) (Gauss (Λ p)) h * gUnit s *
       moment ι o (cyclic τ) d t g) * b
  rw [eq, mul_comm m]
  exact (verse_plain τ o hd.2).smul _

/-- Recorded transfer gives normalized Kato interpolation. -/
theorem Record.kato {b : ℤ_[p]} (hN : Record p o (cyclic τ) (ι b) N)
    (hne : factor (blue p) o ≠ 0) (hb : b ≠ 0)
    (hrel : Relative (arena p t) (refE.gear p (wind τ))
      (echo s (gCast (Λ p) (mouth s)) N)) :
    refE.Kato (arena p t) τ (vane s) b (echo s (gCast (Λ p) (mouth s)) N) := by
  refine ⟨eligible, vane_spec (sign_cases τ), hb, hrel, EC.verse_base.mp ?_⟩
  have hv := hN.verse hne (gCast (Λ p) (mouth s))
  rwa [brace_cross, alpha_int, alpha_vane, gCast_gUnit, mouth_spec, mul_one,
    EC.verse_fare (arena_self ..), fare, one_mul] at hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
