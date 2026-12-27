module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Winch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Basic

/-!
# Cutting to a phase gel

For the shift on that cell, we can prove the depth bounds
on the whole band then restrict: extend the power off the cell
by a high or low power, respectively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel
open P3 Pin _root_.MeasureTheory MeasureTheory
open scoped NNRat

variable {p : Nat.Primes} (i : Gel p)

def event : Set (Phase p) := Phase.time ⁻¹' i.window

lemma measurable_event : MeasurableSet i.event := Phase.measurable_time measurableSet_Ico

def swap {X : Type*} (a b : X) : SimpleFunc (Phase p) X :=
  .piecewise i.event i.measurable_event (.const _ a) (.const _ b)

lemma swap_apply {X : Type*} (a b : X) (q) :
    i.swap a b q = by classical exact if q.time ∈ i.window then a else b := by
  classical
  rw [swap,SimpleFunc.piecewise_apply]
  rfl

def spot : Mist p := i.swap 1 0

lemma spot_mul (j : Gel p) : i.spot * j.spot = if i = j then j.spot else 0 := by
  classical
  ext q
  rw [SimpleFunc.mul_apply]
  split
  · subst j
    simp only [spot,swap_apply]
    split <;> simp
  · rename_i ne
    change _ = 0
    simp only [spot,swap_apply]
    split
    · rename_i h
      rw [ite_eq_right (mt ((existsUnique q.time_mem).unique h) ne),mul_zero]
    · rw [zero_mul]

lemma sum_spot : ∑ i : Gel p, i.spot = 1 := by
  classical
  ext q
  change SimpleFunc.evalRingHom q (∑ i : Gel p, i.spot) = _
  rw [map_sum]
  change (∑ i : Gel p, i.spot q) = _
  obtain ⟨i,hi,u⟩ := existsUnique q.time_mem
  simp only [spot,swap_apply]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hi]
    rfl
  · intro j _ ne
    exact ite_eq_right (mt (u j) ne)
  · simp

variable (k : ℕ)

lemma spot_mist (d : Drive p) (h : ∀ q ∈ i.event, d.pow q = k) :
    d.mist * i.spot = Mist.z p ^ k * i.spot := by
  ext q
  simp only [SimpleFunc.mul_apply,Drive.mist_apply,spot,swap_apply]
  split
  · rename_i hq
    rw [h q hq,Drive.zPow_natCast k q]
  · simp

def short : Drive p where
  pow := i.swap k 0
  gain := 0
  loss := ⟨1.01*i.η*k * Phase.period p,by
    have := i.η_pos
    have := Phase.period_pos p
    positivity⟩
  lower q := mul_nonneg (by positivity) q.delta_pos.le
  upper q := by
    change _ ≤ 1.01*i.η*k * Phase.period p
    rw [swap_apply]
    split
    · rename_i h
      rw [NNRat.cast_natCast, Phase.delta]
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exp_le h) (Phase.period_pos p).le) (Nat.cast_nonneg k))
      exact le_of_eq (by ring)
    · rw [NNRat.cast_zero,zero_mul]
      have := i.η_pos
      have := Phase.period_pos p
      positivity

def long : Drive p where
  pow := i.swap k (p * k)
  gain := ⟨0.99*i.η*k * Phase.period p,by
    have := i.η_pos
    have := Phase.period_pos p
    positivity⟩
  loss := ⟨k*p * Phase.period p,mul_nonneg (by positivity) (Phase.period_pos p).le⟩
  upper q := by
    apply mul_le_mul _ q.delta_le q.delta_pos.le (by positivity)
    rw [swap_apply]
    split
    · rw [NNRat.cast_natCast]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast p.2.one_lt.le)
    · push_cast
      exact (mul_comm ..).le
  lower q := by
    change 0.99*i.η*k * Phase.period p ≤ _
    rw [swap_apply]
    split
    · rename_i h
      rw [NNRat.cast_natCast, Phase.delta]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_exp h) (Phase.period_pos p).le) (Nat.cast_nonneg k))
      exact le_of_eq (by ring)
    · push_cast
      rw [mul_comm _ (k : ℝ), mul_comm _ (k : ℝ),mul_assoc,mul_assoc (k : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (mul_le_of_le_one_left (Phase.period_pos p).le (by linarith [i.η_le]))
      exact (div_le_iff₀' (by exact_mod_cast p.2.pos)).mp q.lt_delta.le

lemma short_here (q) (h : q ∈ i.event) : (i.short k).pow q = k :=
  (swap_apply ..).trans (ite_eq_left h)

lemma long_here (q) (h : q ∈ i.event) : (i.long k).pow q = k :=
  (swap_apply ..).trans (ite_eq_left h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel
