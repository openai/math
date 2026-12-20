module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Band
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Gauge
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace

/-! # Conditioning estimate (signature) -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve

variable (E : Curve)

open scoped Classical in
/-- Cost, replaced by one at good primes. -/
def clip : RP → ℝ → ℝ
 | none, x => x
 | some p, x => if E.Good p then 1 else x

@[simp] lemma clip_none (x : ℝ) : E.clip none x = x := rfl

variable {p : Nat.Primes}

lemma clip_good (h : E.Good p) (x : ℝ) : E.clip (some p) x = 1 := ite_eq_left h
lemma clip_bad (h : ¬ E.Good p) (x : ℝ) : E.clip (some p) x = x := ite_eq_right h

variable (r : RP)

lemma clip_cases : E.clip r = id ∨ E.clip r = fun _ => 1 := by
  cases r with
  | none => exact .inl rfl
  | some p =>
    by_cases h : E.Good p
    · exact .inr (funext <| E.clip_good h)
    · exact .inl (funext <| E.clip_bad h)

@[simp] lemma clip_one : E.clip r 1 = 1 := by rcases E.clip_cases r with h|h <;> simp [h]

lemma clip_mono : Monotone (E.clip r) := by
  rcases E.clip_cases r with h|h <;> rw [h]
  · exact monotone_id
  · exact monotone_const

lemma clip_pos {x : ℝ} (hx : 0 < x) : 0 < E.clip r x := by
  rcases E.clip_cases r with h|h <;> simp [h,hx]

lemma one_le_clip {x : ℝ} (hx : 1 ≤ x) : 1 ≤ E.clip r x :=
  (E.clip_one r).symm.trans_le (E.clip_mono r hx)

lemma clip_le {x : ℝ} (hx : 1 ≤ x) : E.clip r x ≤ x := by
  rcases E.clip_cases r with h|h <;> simp [h,hx]

lemma archLoss_le_clip {x : ℝ} (hx : 1 ≤ x) : archLoss r x ≤ E.clip r x := by
  cases r
  · simp
  · simpa using E.one_le_clip _ hx

lemma clip_mul (x y : ℝ) : E.clip r (x*y) = E.clip r x * E.clip r y := by
  rcases E.clip_cases r with h|h <;> simp [h]

lemma clip_pow (x : ℝ) (n : ℕ) : E.clip r (x^n) = E.clip r x ^ n := by
  rcases E.clip_cases r with h|h <;> simp [h]

lemma clip_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    E.clip r (∏ i ∈ s, f i) = ∏ i ∈ s, E.clip r (f i) := by
  rcases E.clip_cases r with h|h <;> simp [h]

open Filter in
lemma clip_le_kCost (x : ℝ) : ∃ n : ℕ, 0 < n ∧ ∀ r, E.clip r x ≤ kCost r n := by
  simpa using exists_le_kCost (fun r (_ : Unit) => E.clip r x)
    (fun _ => ⟨_,fun _ => le_rfl⟩) (by
      filter_upwards [E.eventually_good] with _ hp _ using (E.clip_good hp x).le)

open AG
variable {r}

/-- Conditioning with loss factor K in both directions. -/
structure BandBound (n : ℕ) (v : Abs r) (K : ℝ) : Prop where
  upper {H : ℝ} {c : Fin n → KB} (hH : 0 ≤ H) (h : ∀ i, v.abs (c i) ≤ H) (P) :
    (n • E.theta KB).size v (E.bandSec KB n c) P ≤ K * H
  lower {H : ℝ} {c : Fin n → KB}
      (h : ∀ P, (n • E.theta KB).size v (E.bandSec KB n c) P ≤ H) (i) :
    v.abs (c i) ≤ K * H

variable {E} {n : ℕ} {v : Abs r} {K K' : ℝ}

lemma BandBound.single (b : E.BandBound n v K) (i : Fin n) (P) :
    (n • E.theta KB).size v (E.band KB n i) P ≤ K := by
  simpa using b.upper (c := Pi.single i 1) (H := 1) zero_le_one
    (fun j => by rw [Pi.single_apply]; split <;> simp) P

lemma BandBound.mono (b : E.BandBound n v K) (hK : K ≤ K') :
    E.BandBound n v K' where
  upper hH h P :=
    (b.upper hH h P).trans (mul_le_mul_of_nonneg_right hK hH)
  lower h i :=
    (b.lower h i).trans (mul_le_mul_of_nonneg_right hK ((Line.size_nonneg ..).trans (h 0)))

end Curve

class BandAPI : Prop where
  bound (E : Curve) : ∃ C : ℝ, 0 < C ∧ ∀ n r (v : Abs r),
    E.BandBound n v (E.clip r (Real.exp (C * Real.sqrt n)))

lemma Curve.bandBound_good [BandAPI] (E : Curve) (n : ℕ) {p : Nat.Primes}
    (hp : E.Good p) (v : Abs (some p)) :
    E.BandBound n v 1 := by
  obtain ⟨_,_,h⟩ := BandAPI.bound E
  simpa only [E.clip_good hp] using h n _ v

end OAI.NumberTheory.BSD.RADCOM
