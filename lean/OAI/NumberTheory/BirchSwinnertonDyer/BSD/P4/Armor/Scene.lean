module

public import OAI.NumberTheory.BirchSwinnertonDyer.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Geography
import Mathlib.NumberTheory.Ostrowski

/-! ## Finding the place at two -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open BSDSpec Ports

variable {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
variable {v w : s.W.V} {p q : Nat.Primes}

lemma place_unique (h : s.range v p) (h' : s.range w p) : v = w := by
  refine s.W.place.injective (Subtype.ext (Subtype.ext ?_))
  ext a
  have e := (h.2 a).trans (h'.2 a).symm
  simpa only [SAC.base, Rat.cast_id] using e

lemma prime_unique (h : s.range v p) (h' : s.range v q) : p = q := by
  refine Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp ?_)
  have e := Rat.cast_injective (α := ℝ) ((h.2 (q : ℕ)).symm.trans (h'.2 _))
  by_contra hn
  rw [← padicNorm.nat_eq_one_iff, e, padicNorm.nat_eq_one_iff] at hn
  exact hn dvd_rfl

lemma two_ne_three : two ≠ three := by decide

lemma mem_small (h : Guard S) (hp : (p : ℕ) ≤ 3) : p ∈ S := by
  by_contra hn
  apply (h p hn).not_ge
  apply le_trans (Real.log_le_self (by positivity))
  exact le_trans (show ((p : ℕ) : ℝ) ≤ 3 by exact_mod_cast hp) (by norm_num [horizon])

lemma two_mem (h : Guard S) : two ∈ S := mem_small h (by decide)
lemma three_mem (h : Guard S) : three ∈ S := mem_small h (by decide)

variable (s)

lemma exists_place (hp : p ∈ S) : ∃ v, s.range v p := by
  let a := Rat.AbsoluteValue.padic p
  have h : SAC.Padic p (fun x => a (Rat.cast x)) := ⟨p.2, fun _ => by beta_reduce; rw [Rat.cast_id]; rfl⟩
  let u : SAC.Place ℚ := ⟨a, Or.inr ⟨p, h⟩⟩
  obtain ⟨v, hv⟩ := s.W.place.surjective ⟨u, Or.inr ⟨p, hp, h⟩⟩
  exact ⟨v, by rw [Scene.range, hv]; exact h⟩

def twoPlace (h : Guard S) := (exists_place s (two_mem h)).choose

lemma two_range (h : Guard S) : s.range (twoPlace s h) two :=
  (exists_place s (two_mem h)).choose_spec

lemma range_two (h : Guard S) (v : s.W.V) : s.range v two ↔ v = twoPlace s h :=
  ⟨fun hv ↦ place_unique hv (two_range s h), fun e ↦ e.symm ▸ two_range s h⟩

lemma nontrivial (h : Guard S) : Nontrivial s.W.V := by
  obtain ⟨v, hv⟩ := exists_place s (two_mem h)
  obtain ⟨w, hw⟩ := exists_place s (three_mem h)
  exact ⟨v, w, fun e ↦ two_ne_three (prime_unique hv (e.symm ▸ hw))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
