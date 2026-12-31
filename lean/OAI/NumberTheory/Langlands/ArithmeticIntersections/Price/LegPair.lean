module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Leg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Aligned pairs

For short single legs, if source and target times are aligned by
integer pitches, the overlap and depth bounds are particularly simple.
-/

public section

open Real Set

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "G" => Gal(K/ℚ)

lemma thinOrbits_leg {v : FinPlace K} {x ℓ a : ℝ} {g : G} (hs : ℓ ≤ logPrime v.p) :
    ThinOrbits v (leg x ℓ g a) := by
  intro y z ho hy hz
  obtain ⟨⟨_, _⟩, hy'⟩ := mem_of_leg_ne_zero hy
  obtain ⟨⟨_, _⟩, hz'⟩ := mem_of_leg_ne_zero hz
  exact Prod.ext (ho.close (by rw [abs_lt]; constructor <;> linarith)).1 (hy'.trans hz'.symm)

variable {v : FinPlace K} {ℓ : ℝ} {a b x : ℝ}

lemma aligned_time {y z L : ℝ} {i j : ℤ} (hs : ℓ ≤ L) (hy : y ∈ Ioc x (x + ℓ))
    (hz : z ∈ Ioc (x + j * L) (x + j * L + ℓ)) (hi : z = y + i * L) : i = j := by
  rcases hy with ⟨_, _⟩
  rcases hz with ⟨_, _⟩
  exact sub_eq_zero.mp (int_eq_zero_of_close
    (show |(z - j * L) - y| < L by rw [abs_lt]; constructor <;> linarith)
    (by rw [hi]; push_cast; ring))

omit [IsGalois ℚ K] in
lemma aligned_leg_inf (hs : ℓ ≤ logPrime v.p) {j : ℤ} {g h : G} (hne : j ≠ 0 ∨ g ≠ h) :
    leg x ℓ g a ⊓ leg (x + j * logPrime v.p) ℓ h b = 0 := by
  ext z
  rw [Profile.inf_apply, Profile.zero_apply]
  by_cases ha : leg x ℓ g a z = 0
  · rw [ha, inf_eq_left.mpr (Profile.nonneg_apply ..)]
  by_cases hb : leg (x + j * logPrime v.p) ℓ h b z = 0
  · rw [hb, inf_eq_right.mpr (Profile.nonneg_apply ..)]
  obtain ⟨hy, hy'⟩ := mem_of_leg_ne_zero ha
  obtain ⟨hz, hz'⟩ := mem_of_leg_ne_zero hb
  exact hne.elim (fun hn => (hn (aligned_time hs hy hz (i := 0) (by simp)).symm).elim)
    (fun hn => (hn (hy'.symm.trans hz')).elim)

lemma aligned_potential (hs : ℓ ≤ logPrime v.p) (j : ℤ) (h : G) (hb : 0 ≤ b)
    (y : TimeGroup G) (hy : y.1.toAdd ∈ Ioc x (x + ℓ)) :
    potential v (leg (x + j * logPrime v.p) ℓ h b) y =
      b * (exp y.1.toAdd * coeff v j y.2 h) := by
  let z : TimeGroup G := (Multiplicative.ofAdd (y.1.toAdd + j * logPrime v.p), h)
  have hz : z.1.toAdd = y.1.toAdd + j * logPrime v.p := rfl
  have hm : z.1.toAdd ∈ Ioc (x + j * logPrime v.p) (x + j * logPrime v.p + ℓ) := by
    constructor <;> linarith [hy.1, hy.2]
  rw [potential_eq_sum (s := {z}) ?_, Finset.sum_singleton, leg_of_mem hm rfl hb,
    contact_eq hz]
  intro t ho ht
  obtain ⟨hm', ht'⟩ := mem_of_leg_ne_zero ht
  obtain ⟨i, hi, _⟩ := ho
  obtain rfl := aligned_time hs hy hm' hi
  exact Finset.mem_singleton.mpr (Prod.ext (Multiplicative.toAdd.injective (hi.trans hz.symm)) ht')

lemma overlap_leg (hs : ℓ ≤ logPrime v.p) (j : ℤ) (g h : G) (hb : 0 ≤ b) :
    overlap v (leg x ℓ g a) (leg (x + j * logPrime v.p) ℓ h b) =
      b * coeff v j g h * (leg x ℓ g a).moment := by
  rw [overlap_integral, Profile.moment, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  by_cases ha : leg x ℓ g a y = 0
  · simp [ha]
  obtain ⟨hy, hg⟩ := mem_of_leg_ne_zero ha
  rw [aligned_potential hs j h hb _ hy, hg]
  ring

lemma aligned_overlap_bounds (hl : 0 ≤ ℓ) (hs : ℓ ≤ logPrime v.p) (j : ℤ) (g h : G)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    overlap v (leg x ℓ g a) (leg (x + j * logPrime v.p) ℓ h b) ∈
        Icc (a*b*(ℓ / Nat.card G)*(exp x * coeff v j g h))
          (a*b*(ℓ / Nat.card G)*(exp (x+ℓ) * coeff v j g h)) := by
  rw [overlap_leg hs j g h hb, moment_leg _ _ hl ha]
  have he (x y : ℝ) : exp x * y ≤ exp (x+y) - exp x := by
    rw [le_sub_iff_add_le, ← mul_one (exp x), mul_assoc, one_mul, ← mul_add, exp_add]
    gcongr
    exact add_one_le_exp y
  have h₁ := he x ℓ
  have h₂ : exp (x+ℓ) - exp x ≤ exp (x+ℓ) * ℓ := by
    have h := he (x+ℓ) (-ℓ)
    rw [add_neg_cancel_right] at h
    linarith
  have hc := coeff_nonneg v j g h
  have hid (y : ℝ) : a*b*(ℓ / Nat.card G)*(exp y * coeff v j g h) =
      b * coeff v j g h * (a * (exp y * ℓ) / Nat.card G) := by ring
  rw [hid, hid]
  constructor <;> gcongr

lemma matchedThrough_leg (j : ℤ) (g h : G) (ha : 0 ≤ a) (hab : a ≤ b) :
    MatchedThrough v (leg x ℓ g a) (leg (x + j * logPrime v.p) ℓ h b)
      ((b-a)*(exp x * coeff v j g h)) := by
  intro y hy
  obtain ⟨hm, hg⟩ := mem_of_leg_ne_zero hy
  let z : TimeGroup G := (Multiplicative.ofAdd (y.1.toAdd + j * logPrime v.p), h)
  have hz : z.1.toAdd = y.1.toAdd + j * logPrime v.p := rfl
  have hm' : z.1.toAdd ∈ Ioc (x + j * logPrime v.p) (x + j * logPrime v.p + ℓ) := by
    constructor <;> linarith [hm.1, hm.2]
  refine ⟨z, ?_⟩
  rw [leg_of_mem hm hg ha, leg_of_mem hm' rfl (ha.trans hab), contact_eq hz, hg,
    show z.2 = h from rfl]
  have hc := coeff_nonneg v j g h
  gcongr
  exact hm.1.le

lemma depthBound_of_thin {p q : Profile G} (hp : ThinOrbits v p) (hq : ThinOrbits v q)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ y z, Orbit v y z → p y ≠ 0 → q z ≠ 0 → (p y + q z) * contact v y z ≤ D) :
    DepthBound v p q D := by
  intro x s t hs ht
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa
  rcases t.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simpa
  have es : s = {y} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun u hu =>
    hp u y ((hs u hu).1.symm.trans (hs y hy).1) (hs u hu).2 (hs y hy).2⟩
  have et : t = {z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hz, fun u hu =>
    hq u z ((ht u hu).1.symm.trans (ht z hz).1) (ht u hu).2 (ht z hz).2⟩
  rw [es, et, Finset.sum_singleton, Finset.sum_singleton]
  exact h y z ((hs y hy).1.symm.trans (ht z hz).1) (hs y hy).2 (ht z hz).2

lemma depthBound_leg (hs : ℓ ≤ logPrime v.p) (j : ℤ) (g h : G) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DepthBound v (leg x ℓ g a) (leg (x + j * logPrime v.p) ℓ h b)
      ((a+b)*(exp (x+ℓ) * coeff v j g h)) := by
  have hc := coeff_nonneg v j g h
  refine depthBound_of_thin (thinOrbits_leg hs) (thinOrbits_leg hs) (by positivity) ?_
  rintro y z ⟨i, hi, _⟩ hy hz
  obtain ⟨hm, hg⟩ := mem_of_leg_ne_zero hy
  obtain ⟨hm', hh⟩ := mem_of_leg_ne_zero hz
  have he := aligned_time hs hm hm' hi
  rw [leg_of_mem hm hg ha, leg_of_mem hm' hh hb, contact_eq hi, hg, hh, he]
  gcongr
  exact hm.2

/-- Supports are disjoint in orbit space. -/
@[expose] def Away (v : FinPlace K) (p q : Profile G) : Prop :=
  ∀ x y, Orbit v x y → p x * q y = 0

variable {p q : Profile Gal(K/ℚ)}

lemma Away.symm (h : Away v p q) : Away v q p := fun x y ho =>
  (mul_comm ..).trans (h y x ho.symm)

lemma Away.not_orbit (h : Away v p q) {x y} (hx : p x ≠ 0) (hy : q y ≠ 0) : ¬Orbit v x y :=
  fun ho => mul_ne_zero hx hy (h x y ho)

lemma Away.inf_zero (h : Away v p q) : p ⊓ q = 0 := by
  ext x
  rcases mul_eq_zero.mp (h x x (.refl ..)) with hx | hx <;> simp [hx]

lemma Away.overlap_zero (h : Away v p q) : overlap v p q = 0 :=
  Price.overlap_zero (fun _ _ hx hy ho => (h.not_orbit hx hy ho).elim)

lemma Away.depthBound_zero (h : Away v p q) : DepthBound v p q 0 := by
  intro z s t hs ht
  refine le_of_eq (Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => ?_)))
  exact (h.not_orbit (hs x hx).2 (ht y hy).2 ((hs x hx).1.symm.trans (ht y hy).1)).elim

lemma Separated.away {x' ℓ' : ℝ} (hs : Separated (logPrime v.p) x ℓ x' ℓ') (g h : G) :
    Away v (leg x ℓ g a) (leg x' ℓ' h b) := by
  rintro y z ⟨i, hi, _⟩
  rw [mul_eq_zero]
  by_contra! hn
  exact hs _ (mem_of_leg_ne_zero hn.1).1 i (hi ▸ (mem_of_leg_ne_zero hn.2).1)

lemma away_leg_of_not_matched {j : ℤ} {g h : G}
    (hs : ℓ ≤ logPrime v.p) (hm : ¬Matched v j g h) :
    Away v (leg x ℓ g a) (leg (x + j * logPrime v.p) ℓ h b) := by
  rintro y z ⟨i, hi, hm'⟩
  rw [mul_eq_zero]
  by_contra! hn
  obtain ⟨hy, rfl⟩ := mem_of_leg_ne_zero hn.1
  obtain ⟨hz, rfl⟩ := mem_of_leg_ne_zero hn.2
  obtain rfl := aligned_time hs hy hz hi
  exact hm hm'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
