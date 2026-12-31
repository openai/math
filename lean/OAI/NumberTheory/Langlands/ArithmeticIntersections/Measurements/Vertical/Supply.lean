module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available

/-!
Step requests, full requests, factorial cofinal sequence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

open scoped NNRat

/-- Factorial step, eventually dividing any given rational step. -/
def fine (n : ℕ) : ℚ≥0 := (n.factorial : ℚ≥0)⁻¹

theorem fine_pos (n : ℕ) : 0 < fine n := by
  have := Nat.factorial_pos n
  unfold fine
  positivity

theorem fine_dvd (q : ℚ≥0) : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, q = fine n * k := by
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hn
  refine ⟨q.num * k, ?_⟩
  have hpos := Nat.factorial_pos n
  symm
  unfold fine
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), mul_comm _ q, hk, Nat.cast_mul, Nat.cast_mul,
    ← mul_assoc q, q.mul_den_eq_num]

theorem fine_dvd_fine {n m : ℕ} (h : n ≤ m) :
    ∃ k : ℕ, fine n = fine m * k := by
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial h
  refine ⟨k, ?_⟩
  symm
  have hm := Nat.factorial_pos m
  have hn := Nat.factorial_pos n
  unfold fine
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity),hk,Nat.cast_mul,mul_comm _ (↑k : ℚ≥0),
    mul_inv_cancel_right₀ (by positivity)]

variable [Process] [Helpers] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}
variable {x : Book N} {Y Z : Signal p L} {b d : ℝ} {q : ℚ≥0}

namespace Available

theorem step_zero (hK : K.Good) :
    Available c P K (.step c.frame x Z b 0) := by
  simpa [Offer.step] using one (x := x) (P := P) hK

theorem step_lower (h : Available c P K (.step c.frame x Z b q)) (hd : d ≤ b) :
    Available c P K (.step c.frame x Z d q) :=
  h.lower (mul_le_mul_of_nonneg_left hd (by positivity))

theorem step_mul (h : Available c P K (.step c.frame x Y b q))
    (h' : Available c P K (.step c.frame x Z d q)) :
    Available c P K (.step c.frame x (Y * Z) (b + d) q) := by
  rw [Offer.step,power_mul,mul_add]
  exact h.mul h'

theorem step_pow (h : Available c P K (.step c.frame x Z b q)) (n : ℕ) :
    Available c P K (.step c.frame x (Z ^ n) (n * b) q) := by
  rw [Offer.step,power_pow,mul_left_comm]
  exact h.pow n

theorem multiple (h : Available c P K (.step c.frame x Z b q))
    (hz : K.Open Z) (n : ℕ) :
    Available c P K (.step c.frame x Z b (q * n)) := by
  refine (h.pow n).weaker (hz.power _ _) ?_ ?_
  · push_cast
    exact le_of_eq (by ring)
  · exact fun _ => (power_len_mul_natCast ..).mono fun _ hi => (hi _).symm

/-- Taking a root, paying a shorter step. -/
theorem of_step_pow {n : ℕ} (hn : 0 < n)
    (h : Available c P K (.step c.frame x (Z ^ n) (n * b) (q / n)))
    (hz : K.Open Z) :
    Available c P K (.step c.frame x Z b q) := by
  refine h.weaker (hz.power _ _) ?_ ?_
  · push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · have e := power_len_mul_natCast c.frame (q / n) Z n
    rw [div_mul_cancel₀ _ (by positivity), ← power_pow] at e
    exact fun _ => e.mono fun _ hi => (hi _).symm

end Available

namespace Supply

theorem one (hK : K.Good) : Supply c P K x 1 0 := by
  refine .of_step fun q => ?_
  simpa [Offer.step] using Available.one (x := x) (P := P) hK

theorem zero (hK : K.Good) : Supply c P K x 0 b := by
  refine .of_step fun q => ?_
  rcases (show 0 ≤ q by positivity).eq_or_lt with rfl|hq
  · exact .step_zero hK
  · have hz : K.Open 0 := ⟨0,Kit.here_zero⟩
    refine (Available.zero hK).weaker (hz.power _ _) le_rfl ?_
    intro l
    filter_upwards [c.frame.len_pos hq] with i hi
    simp [power_apply, hi.ne']

theorem lower (h : Supply c P K x Z b) (hd : d ≤ b) : Supply c P K x Z d :=
  .of_step fun q => (h.step q).step_lower hd

theorem mul (h : Supply c P K x Y b) (h' : Supply c P K x Z d) :
    Supply c P K x (Y * Z) (b + d) :=
  .of_step fun q => (h.step q).step_mul (h'.step q)

theorem pow (h : Supply c P K x Z b) (n : ℕ) : Supply c P K x (Z ^ n) (n * b) :=
  .of_step fun q => (h.step q).step_pow n

theorem of_pow {n : ℕ} (hn : 0 < n)
    (h : Supply c P K x (Z ^ n) (n * b)) (hz : K.Open Z) :
    Supply c P K x Z b :=
  .of_step fun _ => .of_step_pow hn (h.step _) hz

theorem of_pos (h : ∀ q, 0 < q → Available c P K (.step c.frame x Z b q)) :
    Supply c P K x Z b := by
  refine .of_step fun q => ?_
  rcases (show 0 ≤ q by positivity).eq_or_lt with rfl|h'
  · exact .step_zero (h 1 one_pos).good
  · exact h q h'

theorem of_fine (hz : K.Open Z)
    (h : ∃ᶠ n in atTop, Available c P K (.step c.frame x Z b (fine n))) :
    Supply c P K x Z b := by
  refine .of_step fun q => ?_
  obtain ⟨n,hn,k,rfl⟩ := (h.and_eventually (fine_dvd q)).exists
  exact hn.multiple hz k

end Supply

omit [Process] [Helpers] in
theorem Available.singleton_add (hK : K.Good) (ha : Proper K.osc a.val) :
    Available c P (K.add {a}) a :=
  .of_mem (hK.add (Kit.legal_singleton.mpr ha)) (.inr rfl)

theorem total_add_multiple (hK : K.Good) (hz : K.Open Z)
    (ht : T.Legal K.osc) (n : ℕ) :
    total c P (K.add {.step c.frame x Z b (q*n)}) T ≤
      total c P (K.add {.step c.frame x Z b q}) T := by
  refine total_le_of_available (hK.add hz.legal_step) ?_ ht
  rintro _ rfl
  exact (Available.singleton_add hK (hz.power _ _)).multiple hz n

theorem total_fine_mono (hK : K.Good) (hz : K.Open Z) (ht : T.Legal K.osc) :
    Monotone (fun n => total c P (K.add {.step c.frame x Z b (fine n)}) T) := by
  intro n m h
  obtain ⟨k,hk⟩ := fine_dvd_fine h
  dsimp only
  rw [hk]
  exact total_add_multiple hK hz ht k

theorem total_add_full_le (hK : K.Good) (hz : K.Open Z) (ht : T.Legal K.osc)
    {Q} (h : ∃ᶠ n in atTop, total c P (K.add {.step c.frame x Z b (fine n)}) T ≤ Q) :
    total c P (K.add (full c.frame x Z b)) T ≤ Q := by
  refine total_add_le_of_finite fun R hR hfin => ?_
  have hh : ∀ᶠ n in atTop, ∀ a ∈ R,
      Available c P (K.add {.step c.frame x Z b (fine n)}) a := by
    rw [eventually_all_finite hfin]
    intro a ha
    obtain ⟨q,rfl⟩ := hR ha
    filter_upwards [fine_dvd q] with n hn
    obtain ⟨k,rfl⟩ := hn
    exact (Available.singleton_add hK (hz.power _ _)).multiple hz k
  obtain ⟨n,hn,h'⟩ := (h.and_eventually hh).exists
  exact (total_le_of_available (hK.add hz.legal_step) h' ht).trans hn

theorem total_add_full (hK : K.Good) (hz : K.Open Z) (ht : T.Legal K.osc) :
    total c P (K.add (full c.frame x Z b)) T =
      ⨆ n, total c P (K.add {.step c.frame x Z b (fine n)}) T := by
  apply le_antisymm
  · exact total_add_full_le hK hz ht (.of_forall fun n => le_iSup_of_le n le_rfl)
  · exact iSup_le fun _ =>
      total_add_mono (Set.singleton_subset_iff.mpr (step_mem_full ..))

theorem bill_add_full (hK : K.Good) (hz : K.Open Z) (ht : T.Legal K.osc) :
    bill c (K.add (full c.frame x Z b)) T =
      ⨆ n, bill c (K.add {.step c.frame x Z b (fine n)}) T := by
  simpa only [total_one_bg] using total_add_full (P := 1) (x := x) (b := b) hK hz ht

theorem Charge.of_fine (hz : K.Open Z)
    (h : ∃ᶠ n in atTop, Charge c P K {.step c.frame x Z b (fine n)} d) :
    Charge c P K (full c.frame x Z b) d := by
  have hg : K.Good := h.exists.elim fun _ hn => hn.good
  refine ⟨hg,hz.legal_full,?_⟩
  intro M _ g H hH hs T ht
  rw [pull_full]
  refine total_add_full_le hH ((hz.pull g).extend hs (hg.pull _) hH) ht (h.mono ?_)
  intro n hn
  simpa using hn.bound g hH hs ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
