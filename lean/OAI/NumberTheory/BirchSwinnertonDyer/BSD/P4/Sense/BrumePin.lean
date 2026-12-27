module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.NatDuration

/-! # The pin slot as a z-quotient -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps : List (Cut (STw p I))} {i : I}
variable (x : Wrd I) (m : S.Moored ps i)

lemma duration_brume_z :
    NatDuration (S.brume x m (Brume.ofMist p (Mist.z p))) (S.net.c i) := by
  rw [brume_apply, Brume.red_ofMist, Mist.red_z]
  have r := (S.sky x).reg i
  have b : ∃ N : ℕ, S.net.c i ≤ N • S.net.c i := ⟨1, by rw [one_smul]⟩
  exact slot_duration_of_testTower r b
    (fun _ => testTower_duration _ r b ((S.sky x).dur i)) (m.live _)

open Common.Hodge _root_.MeasureTheory MeasureTheory
lemma duration_brume_z_pow (N : ℕ) :
    NatDuration (S.brume x m (Brume.ofMist p (Mist.z p ^ N))) (STw.exp p i N) := by
  let h := S.zPow_duration_slot x i N (m.live x)
  rw [brume_apply, Brume.red_ofMist]
  have e : Mist.red p S.n (Mist.z p ^ N) =
      SimpleFunc.const _ (WInt.map p S.n (AInf.zPow p N)) := by
    ext
    rw [Mist.red_apply, SimpleFunc.const_apply, SimpleFunc.pow_apply, Mist.z_apply,
      ← AInf.zPow_one, ← AInf.zPow_mul_natCast, one_mul]
  rw [e]
  rw [NNRat.cast_natCast] at h
  exact h

lemma brume_mist_eq {N} (h : S.Flood ps i N)
    {a b : Mist p} (e : Mist.z p ^ N ∣ a - b) :
    S.brume x h.moored (Brume.ofMist p a) = S.brume x h.moored (Brume.ofMist p b) := by
  obtain ⟨w,e⟩ := e
  rw [← sub_eq_zero, ← map_sub, ← map_sub, e, map_mul, map_mul,
    (S.duration_brume_z_pow ..).killed_iff.mp (h x)]
  exact zero_mul _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
