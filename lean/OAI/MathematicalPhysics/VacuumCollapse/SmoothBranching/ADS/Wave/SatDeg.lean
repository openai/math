module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom

/-!
# Degree for satellite amplitude

Some cells have a satellite (a species of adjustable, possibly zero,
population). We reserve color 0 for it, even on sites without one.
When we use satellite-divided coordinates, `satDeg w` is the power
of the amplitude to restore on a row of label w. See ADS iprice.

Degree is determined by the charge w 0:
* zero charge: 0
* odd: 1
* nonzero even: 2.

Thus the degree has the parity of the charge, but is not simply
the parity. For instance it vanishes only on the zero-charge rows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc

/-! ## Integer tests -/

section
variable [Zoom] {a b : K} {n : Hy ℤ}

theorem half_int_even (hn : Reads a (↑n)) :
    IntK (a / 2) ↔ Ev (Even n) := by
  constructor
  · rintro ⟨k, hk⟩
    have hd : Reads a (↑(k + k)) := by
      simp only [Int.cast_add]
      simpa only [add_halves] using hk.add hk
    exact ((hn.eq_int_iff hd).mp rfl).mono fun h => ⟨_, h⟩
  · intro he
    obtain ⟨k, hk⟩ := ev_exists.mp he
    refine ⟨k, (hn.div (.ofNat _) (by norm_num)).congr (hk.mono fun h => ?_)⟩
    rw [h, Int.cast_add, add_div, add_halves]

theorem half_int_add (ha : IntK a) (hb : IntK b) :
    IntK ((a + b) / 2) ↔ (IntK (a / 2) ↔ IntK (b / 2)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have h : Reads (a + b) (↑(n + m)) := by
    simp only [Int.cast_add]
    exact hn.add hm
  rw [half_int_even h, half_int_even hn, half_int_even hm]
  simpa only [Int.even_add] using (ev_iff (p := Even n) (q := Even m))

theorem half_int_neg : IntK (-a / 2) ↔ IntK (a / 2) := by
  rw [neg_div]
  exact ⟨fun h => by simpa only [neg_neg] using h.neg, IntK.neg⟩

theorem half_int_sub (ha : IntK a) (hb : IntK b) :
    IntK ((a - b) / 2) ↔ (IntK (a / 2) ↔ IntK (b / 2)) := by
  rw [sub_eq_add_neg, half_int_add ha hb.neg, half_int_neg]

theorem half_int_zero : IntK ((0 : K) / 2) := by rw [zero_div]; exact .zero

theorem not_half_int_one : ¬ IntK ((1 : K) / 2) := by
  have h : Reads (1 : K) (↑(1 : ℤ)) := by simpa only [Int.cast_one] using Reads.oneK
  rw [half_int_even h, ev_const]
  decide

theorem half_int_sub_one (ha : IntK a) : IntK ((a - 1) / 2) ↔ ¬IntK (a / 2) := by
  rw [half_int_sub ha .one]
  simp only [not_half_int_one, iff_false]

theorem half_int_or (ha : IntK a) : IntK (a / 2) ∨ IntK ((a - 1) / 2) := by
  rw [half_int_sub_one ha]
  exact Classical.em _

end

/-! ## Degree algebra -/

variable [Request] [Design] [Block] [Loom]

open Classical

@[expose] def satDeg (w : Word) : ℕ :=
  if w 0 = 0 then 0 else if IntK (w 0 / 2) then 2 else 1

variable {u v w : Word}

theorem satDeg_congr (h : u 0 = v 0) : satDeg u = satDeg v := by
  simp only [satDeg, h]

theorem satDeg_le (w : Word) : satDeg w ≤ 2 := by
  unfold satDeg
  split
  · decide
  split <;> decide

@[simp] theorem satDeg_eq_zero : satDeg w = 0 ↔ w 0 = 0 := by
  unfold satDeg
  split
  · exact iff_of_true rfl ‹_›
  split <;> exact iff_of_false (by decide) ‹_›

theorem satDeg_eq_one : satDeg w = 1 ↔ ¬ IntK (w 0 / 2) := by
  unfold satDeg
  split
  · rename_i he
    rw [he]
    exact iff_of_false (by decide) (not_not.mpr half_int_zero)
  split
  · exact iff_of_false (by decide) (not_not.mpr ‹_›)
  · exact iff_of_true rfl ‹_›

theorem satDeg_eq_two : satDeg w = 2 ↔ w 0 ≠ 0 ∧ IntK (w 0 / 2) := by
  have hd := satDeg_le w
  rw [Ne, ← not_congr satDeg_eq_zero, ← not_not (a := IntK _), ← satDeg_eq_one]
  omega

theorem even_satDeg : Even (satDeg w) ↔ IntK (w 0 / 2) := by
  have hd := satDeg_le w
  rw [← not_not (a := IntK _), ← satDeg_eq_one, Nat.even_iff]
  omega

@[simp] theorem satDeg_zero : satDeg 0 = 0 := satDeg_eq_zero.mpr rfl

@[simp] theorem satDeg_neg (w : Word) : satDeg (-w) = satDeg w := by
  simp only [satDeg, Pi.neg_apply, neg_eq_zero, half_int_neg]

theorem satDeg_add_le (u v : Word) : satDeg (u + v) ≤ satDeg u + satDeg v := by
  rcases Nat.eq_zero_or_pos (satDeg u) with h | h
  · rw [h, zero_add]
    exact (satDeg_congr (by rw [Pi.add_apply, satDeg_eq_zero.mp h, zero_add])).le
  rcases Nat.eq_zero_or_pos (satDeg v) with g | g
  · rw [g, add_zero]
    exact (satDeg_congr (by rw [Pi.add_apply, satDeg_eq_zero.mp g, add_zero])).le
  exact (satDeg_le _).trans (Nat.add_le_add (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt g))

theorem satDeg_sub_le (u v : Word) : satDeg (u - v) ≤ satDeg u + satDeg v := by
  simpa only [sub_eq_add_neg, satDeg_neg] using satDeg_add_le u (-v)

theorem even_satDeg_add (hu : IntWord u) (hv : IntWord v) :
    Even (satDeg (u + v)) ↔ Even (satDeg u + satDeg v) := by
  rw [even_satDeg, Nat.even_add, even_satDeg, even_satDeg]
  exact half_int_add (hu 0) (hv 0)

theorem even_satDeg_sub (hu : IntWord u) (hv : IntWord v) :
    Even (satDeg (u - v)) ↔ Even (satDeg u + satDeg v) := by
  rw [sub_eq_add_neg, even_satDeg_add hu hv.neg, satDeg_neg]

theorem satDeg_add_sub_le (u v w : Word) :
    satDeg (u + v - w) ≤ satDeg u + satDeg v + satDeg w :=
  (satDeg_sub_le ..).trans (Nat.add_le_add (satDeg_add_le ..) le_rfl)

theorem even_satDeg_add_sub (hu : IntWord u) (hv : IntWord v) (hw : IntWord w) :
    Even (satDeg (u + v - w)) ↔ Even (satDeg u + satDeg v + satDeg w) := by
  rw [even_satDeg_sub (hu.add hv) hw, Nat.even_add, even_satDeg_add hu hv,
    Nat.even_add (m := satDeg u + _)]

theorem even_satDeg_gap (hu : IntWord u) (hv : IntWord v) (hw : IntWord w) :
    Even (satDeg u + satDeg v + satDeg w - satDeg (u + v - w)) :=
  (Nat.even_sub (satDeg_add_sub_le ..)).mpr (even_satDeg_add_sub hu hv hw).symm

/-- Three amplitudes factor through a power of population at the output degree. -/
theorem satDeg_mul_gap (z : K) (hu : IntWord u) (hv : IntWord v) (hw : IntWord w) :
    z ^ satDeg (u + v - w) *
      (z ^ 2) ^ ((satDeg u + satDeg v + satDeg w - satDeg (u + v - w)) / 2) =
      z ^ satDeg u * z ^ satDeg v * z ^ satDeg w := by
  have e := even_iff_two_dvd.mp (even_satDeg_gap hu hv hw)
  simp only [← pow_mul, ← pow_add, Nat.mul_div_cancel' e,
    Nat.add_sub_of_le (satDeg_add_sub_le ..)]

/-! ## Lifting

Compute the degree on raw representatives of integer words.
-/

@[expose] def satDegRaw (x : Clr → ℝ) : ℕ :=
  let n := round (x 0)
  if n = 0 then 0 else if Even n then 2 else 1

theorem satDeg_ev {x : Hy (Clr → ℝ)}
    (hw : IntWord w) (hx : Reads w x) :
    Ev (satDegRaw x = satDeg w) := by
  have h := round_reads (hw 0) (hx 0)
  have h₀ : Reads (0 : K) (↑(0 : ℤ)) := by simpa only [Int.cast_zero] using Reads.zeroK
  have hz : Ev (round (x 0) = 0 ↔ w 0 = 0) := by
    rw [ev_iff, ev_const (a := w 0 = 0), ← h.eq_int_iff h₀]
  have he : Ev (Even (round (x 0)) ↔ IntK (w 0 / 2)) := by
    rw [ev_iff, ev_const (a := IntK _), half_int_even h]
  filter_upwards [hz, he] with i h₁ h₂
  simp only [satDegRaw, h₁, h₂, satDeg]

omit [Request] [Design] [Block] [Loom] in
theorem reads_pow_ev {A R : Type} [Reps A R]
    [Monoid A] [Monoid R] [RepsMul A R] [RepsOne A R]
    {a : A} {x : Hy R} {n : ℕ} {m : Hy ℕ}
    (hx : Reads a x) (e : Ev (m = n)) :
    Reads (a ^ n) (x ^ m) :=
  (hx.pow _).congr (e.mono fun h => congrArg _ h.symm)

theorem reads_pow_satDeg {a : K} {x : Hy ℝ} {r : Hy (Clr → ℝ)}
    (hx : Reads a x) (hw : IntWord w) (hr : Reads w r) :
    Reads (a ^ satDeg w) (x ^ satDegRaw r) :=
  reads_pow_ev hx (satDeg_ev hw hr)

theorem liftsOn_pow_satDeg :
    LiftsOn (fun p : K × Word => p.1 ^ satDeg p.2) {p | IntWord p.2} :=
  ⟨fun x => x.1 ^ satDegRaw x.2, fun _ hw _ h => reads_pow_satDeg h.fst hw h.snd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
