module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Trial.Schedule

/-!
# All-gap detection with bounded auxiliary list
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial.Plan

variable {t : Trial n} (w : t.Plan) {a : t.X.Spec} {b : t.Y.Spec}

private lemma lift {f : Stop n → ℂ} {z : ℂ} (h : Tendsto f w.L (𝓝 z)) :
    Tendsto (fun i => f i.s) w.lab (𝓝 z) :=
  h.comp w.principal

lemma falling (left : a.weight t.Q ≠ w.A) (right : b.weight t.P = -w.A) :
    Tendsto (fun i => t.read i.B a b) w.lab (𝓝 0) := by
  have up : Up (-(t.weightSum a b)) := by
    rw [weightSum, right]
    refine ⟨fun j => ?_, ?_⟩
    · rw [suffix_neg, suffix_add, suffix_neg]
      linarith [w.peak.upper a j]
    · simpa [← sub_eq_add_neg, sub_eq_zero] using left.symm
  have rate := w.ret.falling up
  let f s := (t.rate a b s)⁻¹
  simpa using (w.readings a b).falling (w.lift (f := f) rate)
    (w.slow_power (r := f) (.inl rfl) rate)

lemma matched (left : a.weight t.Q = w.A) (right : b.weight t.P = -w.A) :
    Tendsto (fun i => t.read (t.adv i.B i.s) a b - t.read i.B a b) w.lab (𝓝 0) := by
  have rate := w.ret.matched (show t.weightSum a b = 0 by simp [weightSum, left, right])
  let f s := (t.rate a b s)⁻¹
  simpa using (w.readings a b).matched (w.lift (f := f) rate)
    (w.slow_power (r := f) (.inr rfl) rate)

lemma rising (left : a.weight t.Q = w.A) (right : b.weight t.P ≠ -w.A) :
    Tendsto (fun i => t.read (t.adv i.B i.s) a b) w.lab (𝓝 0) := by
  have up : Up (t.weightSum a b) := by
    rw [weightSum, left]
    refine ⟨fun j => ?_, fun e => right (eq_neg_of_add_eq_zero_right e)⟩
    rw [suffix_add]
    have h := w.peak.lower b j
    rw [suffix_neg] at h
    linarith
  by_cases h : w.D = 0
  · simpa using (w.readings a b).rising_semisimple h (w.lift (w.ret.rising up))
  -- One shortened station controls all such pairs.
  have dec := t.decay (t.X.part a) (t.Y.part b) up.rises w.pulse _ (w.shortened ⟨h, b, right⟩)
  simpa [← adv_add, read] using dec

lemma limit :
    Tendsto (fun i => t.adv i.B i.s (t.X.piece t.Q w.A) t.Y.z)
      w.lab (𝓝 (t.row (t.Y.piece t.P (-w.A)))) := by
  have err :
      Tendsto (fun i => t.adv i.B i.s (t.X.piece t.Q w.A) t.Y.z -
        i.B t.X.z (t.Y.piece t.P (-w.A))) w.lab (𝓝 0) := by
    simp_rw [low, high_read, ← Finset.sum_sub_distrib]
    refine vanish_sum _ fun a _ => vanish_sum _ fun b _ => ?_
    by_cases ha : a.weight t.Q = w.A <;> by_cases hb : b.weight t.P = -w.A
    · simpa [ha, hb] using w.matched ha hb
    · simpa [ha, hb] using w.rising ha hb
    · simpa [ha, hb] using (w.falling ha hb).neg
    · simp [ha, hb, tendsto_const_nhds]
  rw [← tendsto_sub_nhds_zero_iff]
  exact err.congr' <| w.tests.mono fun _ hi => by rw [hi.row]

theorem forcing :
    ∀ᶠ s in w.L, ∃ aux, t.Forced w.A w.c s aux ∧ t.Few w.A w.D aux := by
  have lt := lt_of_lt_of_le (half_lt_self w.peak.pos) w.peak.large
  have wins := w.quantifier.mp (w.limit.norm.eventually (lt_mem_nhds lt))
  obtain ⟨p, ready, wins⟩ := (w.ready.and wins).exists
  filter_upwards [ready, wins] with s rs ws
  exact ⟨_, ⟨rs, ws⟩, w.few p s⟩

end Trial.Plan

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
