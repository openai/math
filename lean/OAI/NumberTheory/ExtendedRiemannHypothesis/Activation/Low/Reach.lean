module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Net
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal

/-!
# Reach of installed low sensors

`Reaches` expresses coverage of a neighborhood of the low signal's band.
This will be used both to extract low residue copies and to apply the tag
test at eligible places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Real NumberField

/-- At sufficiently large scales, a covering band is reached by dividing
by a natural (rather than integer) power. -/
lemma Primes.Band.Covers.eventually {B : Primes.Band} {q : ℝ} (h : B.Covers q) (hq : 1 ≤ q) :
    ∀ᶠ x in atTop, ∃ n : ℕ, x / q ^ n ∈ B.carrier := by
  obtain ⟨c, hc⟩ := B.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x hx hx'
  obtain ⟨n, hn⟩ := h x hx'
  cases n with
  | ofNat n =>
    have hm : x ≤ x * q ^ n := le_mul_of_one_le_right hx'.le (one_le_pow₀ hq)
    exact False.elim (hx.not_ge (hm.trans (hc hn)))
  | negSucc n =>
    exact ⟨n + 1, by rw [div_eq_mul_inv]; exact hn⟩

namespace Activation.LowSensors

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}

/-- Sensors reach a low signal's required depth near its band. -/
def Reaches (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ a.v * y ≤ t.W y

variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}

lemma Reaches.mono (h : Reaches S a ρ)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) : Reaches T a ρ := by
  intro x hx y hy hd
  obtain ⟨t, ht, hw⟩ := h x hx y hy hd
  exact ⟨t, hST ht, hw⟩

lemma Reaches.covers (h : Reaches S a ρ) (hρ : 0 ≤ ρ) : S.Covers a.x Q.q a.v := by
  have hq : (1 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.one_lt.le
  filter_upwards [a.fundamental.covers.eventually hq] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, h _ hn _ (a.S.pos_of_mem hn) (by simpa using hρ)⟩

namespace Resolution

variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)

/-- The low sensors. -/
def sensors : Sensors (𝓞 K) E where
  I := Σ i, r.Index (lows i).S
  tent ij := r.tent (lows ij.1).v_pos ij.2
  z ij := (lows ij.1).x

lemma reaches (i : ι) : Reaches (r.sensors lows) (lows i) (r.η ^ 2) := by
  intro x hx y hy hd
  obtain ⟨j, hj⟩ := r.reach (lows i).v_pos hx hy hd
  exact ⟨_, ⟨⟨i, j⟩, rfl, rfl⟩, hj⟩

end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
