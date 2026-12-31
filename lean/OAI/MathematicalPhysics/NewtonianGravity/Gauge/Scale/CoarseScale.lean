module

public import OAI.MathematicalPhysics.NewtonianGravity.Gauge
public import OAI.MathematicalPhysics.NewtonianGravity.UltraBasic

/-!
# The gauge at an infinitesimal scale

Let `s : ℚ → K` be an exponential scale in an ordered field; assume
`s.Small`, i.e., `s 1` is infinitesimal. We introduce `s.gauge`, the ring of
elements bounded by `s q` for every negative `q`. Thus the corresponding
comparison `≼` ignores subexponential factors, but no positive power.

* `Scale.Small.le_iff`: `x ≼⟦s.gauge⟧ y` iff `|x| ≤ s q * |y|` for every `q < 0`.
* `Scale.Small.lt`: powers are strictly ordered in this gauge.
* `Scale.Small.of_slack`: remove arbitrarily small losses from estimates.
* `Scale.ofHeight K`: example in the hyperreals, scale `exp (-K*q)`.
-/

noncomputable section

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Gauge.Scale

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- An infinitesimal exponential scale. -/
def Small (s : Scale K) : Prop := s 1 ≺⟦⊥⟧ 1

omit [IsStrictOrderedRing K] in
lemma neg (s : Scale K) (q : ℚ) : s (-q) = (s q)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s.add, neg_add_cancel, s.zero])

omit [IsStrictOrderedRing K] in
lemma sub (s : Scale K) (p q : ℚ) : s (p - q) = s p / s q := by
  rw [sub_eq_add_neg, s.add, s.neg, div_eq_mul_inv]

omit [IsStrictOrderedRing K] in
lemma nat_mul (s : Scale K) (n : ℕ) (q : ℚ) : s (n*q) = s q ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, s.zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, s.add, ih, pow_succ]

variable {s : Scale K} {g : Gauge K} {p q : ℚ} {x y : K}

private lemma le_pow_of_one_le (h : 1 ≼⟦g⟧ x) (n : ℕ) : 1 ≼⟦g⟧ x ^ n := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih =>
    rw [pow_succ]
    exact (one_mul (1:K)) ▸ ih.mul h

/-- Positive powers are infinitesimal if the generator is. -/
lemma lt_one_of_lt_one (hs : s 1 ≺⟦g⟧ 1) (hq : 0 < q) : s q ≺⟦g⟧ 1 := by
  intro hc
  apply hs
  let m := q.num.toNat
  have hpos := Rat.num_pos.mpr hq
  have hm : (m : ℤ) = q.num := Int.toNat_of_nonneg hpos.le
  have hmpos : 0 < m := Nat.cast_pos (α := ℤ) |>.mp (hm.symm ▸ hpos)
  have heq : (q.den:ℚ) * q = (m:ℚ) * 1 := by
    rw [Rat.den_mul_eq_num, mul_one, ← hm, Int.cast_natCast]
  have hl := le_pow_of_one_le hc q.den
  rw [← s.nat_mul, heq, s.nat_mul] at hl
  have hs1 : s 1 ≤ 1 := (le_abs_self _).trans (hs.abs_lt.le.trans_eq abs_one)
  exact hl.trans (g.of_le (pow_nonneg (s.pos _).le _)
    (pow_le_of_le_one (s.pos _).le hs1 hmpos.ne'))

lemma lt_of_lt_one (hs : s 1 ≺⟦g⟧ 1) (h : p < q) : s q ≺⟦g⟧ s p := by
  have ht := (lt_one_of_lt_one hs (sub_pos.mpr h)).mul_le (.refl ..) (s.pos p).ne'
  rwa [← s.add, sub_add_cancel, one_mul] at ht

lemma Small.bot (hs : s.Small) : s 1 ≺⟦⊥⟧ 1 := hs

lemma Small.strictAnti (hs : s.Small) : StrictAnti s := fun _ _ h =>
  lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self _) (lt_of_lt_one hs.bot h).abs_lt)
    (abs_of_pos (s.pos _)).le

open Classical in
/-- Gauge of subexponential growth at the given infinitesimal scale
(the bottom gauge as a fallback). -/
def gauge (s : Scale K) : Gauge K :=
  if hs : s.Small then
    { carrier := {x | ∀ q : ℚ, q < 0 → |x| ≤ s q}
      two_mem' := by
        intro q hq
        have h : (1:K) ≺⟦⊥⟧ s q := s.zero ▸ lt_of_lt_one hs.bot hq
        exact ((le_one.mpr (two_mem _)).trans_lt h).abs_lt.le.trans_eq
          (abs_of_pos (s.pos q))
      solid' := fun _ _ h hy q hq => h.trans (hy q hq)
      mul_mem' := by
        intro x y hx hy q hq
        have h := div_neg_of_neg_of_pos hq zero_lt_two
        rw [abs_mul]
        refine (mul_le_mul (hx _ h) (hy _ h) (abs_nonneg _) (s.pos _).le).trans_eq ?_
        rw [← s.add, add_halves] }
  else ⊥

namespace Small

lemma mem_iff (hs : s.Small) :
    x ∈ s.gauge ↔ ∀ q : ℚ, q < 0 → |x| ≤ s q := by
  rw [gauge, dite_eq_left hs]
  rfl

lemma le_iff (hs : s.Small) :
    x ≼⟦s.gauge⟧ y ↔ ∀ q : ℚ, q < 0 → |x| ≤ s q * |y| := by
  constructor
  · rintro ⟨c, hc, h⟩ q hq
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self c).trans (hs.mem_iff.mp hc q hq)) (abs_nonneg _))
  · intro h
    by_cases hy : y = 0
    · subst y
      apply s.gauge.of_abs_le
      simpa only [abs_zero, mul_zero] using h _ (neg_lt_zero.mpr zero_lt_one)
    rw [le_iff_div_mem hy, hs.mem_iff, abs_div]
    exact fun q hq => (div_le_iff₀ (abs_pos.mpr hy)).mpr (h q hq)

lemma lt_iff (hs : s.Small) :
    x ≺⟦s.gauge⟧ y ↔ ∃ q : ℚ, 0 < q ∧ |x| < s q * |y| := by
  rw [Gauge.LT, hs.le_iff]
  simp only [not_forall, _root_.not_le]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨-q, neg_pos.mpr hq, ?_⟩
    rwa [s.neg, lt_inv_mul_iff₀ (s.pos _)]
  · rintro ⟨q,hq,h⟩
    refine ⟨-q, neg_lt_zero.mpr hq, ?_⟩
    rwa [s.neg, inv_mul_lt_iff₀ (s.pos _)]

lemma lt_one (hs : s.Small) (hq : 0 < q) : s q ≺⟦s.gauge⟧ 1 := by
  rw [hs.lt_iff]
  refine ⟨q/2, half_pos hq, ?_⟩
  rw [abs_of_pos (s.pos _), abs_one, mul_one]
  exact hs.strictAnti (half_lt_self hq)

/-- Particularly useful as an input to tropical scale arithmetic. -/
lemma tiny (hs : s.Small) : s 1 ≺⟦s.gauge⟧ 1 := hs.lt_one zero_lt_one

lemma lt (hs : s.Small) (h : p < q) : s q ≺⟦s.gauge⟧ s p :=
  lt_of_lt_one hs.tiny h

lemma le (hs : s.Small) (h : p ≤ q) : s q ≼⟦s.gauge⟧ s p :=
  s.gauge.of_le (s.pos _).le (hs.strictAnti.antitone h)

lemma cmp_le (hs : s.Small) : s q ≼⟦s.gauge⟧ s p ↔ p ≤ q :=
  ⟨fun h => le_of_not_gt fun h' => hs.lt h' h, hs.le⟩

lemma cmp_lt (hs : s.Small) : s q ≺⟦s.gauge⟧ s p ↔ p < q := by
  rw [Gauge.LT, hs.cmp_le, _root_.not_le]

lemma cmp_eqv (hs : s.Small) : s p ≍⟦s.gauge⟧ s q ↔ p = q := by
  rw [Gauge.Eqv, hs.cmp_le, hs.cmp_le, and_comm, le_antisymm_iff]

/-- Remove arbitrarily small losses. -/
lemma of_slack (hs : s.Small) (h : ∀ ε : ℚ, 0 < ε → x ≼⟦s.gauge⟧ s (-ε)*y) :
    x ≼⟦s.gauge⟧ y := by
  rw [hs.le_iff]
  intro q hq
  have ht := div_neg_of_neg_of_pos hq zero_lt_two
  have H := hs.le_iff.mp (h _ (neg_pos.mpr ht)) _ ht
  rwa [neg_neg, abs_mul, abs_of_pos (s.pos _), ← mul_assoc, ← s.add, add_halves] at H

/-- The largest gauge in which `s 1` is infinitesimal is `s.gauge`. -/
lemma maximal (hs : s.Small) (hg : s 1 ≺⟦g⟧ 1) : g ≤ s.gauge := by
  intro x hx
  rw [hs.mem_iff]
  intro q hq
  have h : (1:K) ≺⟦g⟧ s q := s.zero ▸ lt_of_lt_one hg hq
  exact ((le_one.mpr hx).trans_lt h).abs_lt.le.trans_eq (abs_of_pos (s.pos q))

lemma le_gauge (hs : s.Small) : g ≤ s.gauge ↔ s 1 ≺⟦g⟧ 1 :=
  ⟨fun h => hs.tiny.mono h, hs.maximal⟩

end Small

section Height

open Filter Ul
variable [World]

/-- The exponential scale at a given height, in the hyperreals. -/
def ofHeight (h : Ul ℝ) : Scale (Ul ℝ) where
  toFun q := Ul.exp (-h * std (q : ℝ))
  pos q := by
    induction h using Ul.inductionOn with
    | _ h =>
      change (seq fun _ => (0:ℝ)) < seq (fun i => Real.exp (-h i * q))
      apply Germ.coe_lt.mpr
      exact Eventually.of_forall fun _ => Real.exp_pos _
  zero := by
    induction h using Ul.inductionOn with
    | _ h =>
      change seq (fun i => Real.exp (-h i * (0:ℚ))) = seq (fun _ => 1)
      simp only [Rat.cast_zero, mul_zero, Real.exp_zero]
  add p q := by
    induction h using Ul.inductionOn with
    | _ h =>
      change seq (fun i => Real.exp (-h i * ↑(p+q))) =
        seq (fun i => Real.exp (-h i * p) * Real.exp (-h i * q))
      simp only [Rat.cast_add, mul_add, Real.exp_add]

lemma ofHeight_apply (h : Ul ℝ) (q : ℚ) :
    ofHeight h q = Ul.exp (-h * std (q : ℝ)) := rfl

lemma ofHeight_small {h : Ul ℝ} (hp : 0 < h) (hinf : 1 ≺⟦⊥⟧ h) :
    (ofHeight h).Small := by
  have hh : h ≤ ofHeight h (-1) := by
    clear hp hinf
    induction h using Ul.inductionOn with
    | _ h =>
      change seq h ≤ seq (fun i => Real.exp (-h i * ↑(-1:ℚ)))
      simp only [Rat.cast_neg, Rat.cast_one, mul_neg, mul_one, neg_neg]
      apply Germ.coe_le.mpr
      exact Eventually.of_forall fun i =>
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hl := (hinf.trans_le (Gauge.of_le ⊥ hp.le hh)).mul_le
    (.refl ..) ((ofHeight h).pos 1).ne'
  rwa [one_mul, ← (ofHeight h).add, neg_add_cancel, (ofHeight h).zero] at hl

private lemma std_coeff_pos (hq : 0 < q) : (0 : Ul ℝ) < std (q:ℝ) :=
  Germ.coe_lt.mpr (Eventually.of_forall fun _ => Rat.cast_pos.mpr hq)

private lemma std_coeff_large (hq : 0 < q) : (1 : Ul ℝ) ≼⟦⊥⟧ std (q:ℝ) := by
  have hqp : 0 < (q:ℝ) := Rat.cast_pos.mpr hq
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q:ℝ))
  rw [bot_le_iff, abs_one]
  refine ⟨n, le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self (std (q:ℝ))) (Nat.cast_nonneg n))⟩
  apply Germ.coe_le.mpr
  refine Eventually.of_forall fun _ => ?_
  exact (div_lt_iff₀ hqp).mp hn |>.le

lemma height_unit {h : Ul ℝ} (hp : 0 < h) (hinf : 1 ≺⟦⊥⟧ h) :
    h ≍⟦(ofHeight h).gauge⟧ 1 := by
  have hs := ofHeight_small hp hinf
  refine ⟨hs.of_slack (fun ε hε => ?_), hinf.le.mono bot_le⟩
  have hh : h * std (ε:ℝ) ≤ ofHeight h (-ε) := by
    clear hs hp hinf
    induction h using Ul.inductionOn with
    | _ h =>
      apply Germ.coe_le.mpr
      refine Eventually.of_forall fun i => ?_
      change h i * ε ≤ Real.exp (-h i * ↑(-ε))
      rw [Rat.cast_neg, neg_mul_neg]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [mul_one]
  have hm := (Gauge.LE.refl _ h).mul ((std_coeff_large hε).mono
    (show (⊥ : Gauge (Ul ℝ)) ≤ (ofHeight h).gauge from bot_le))
  rw [mul_one] at hm
  exact hm.trans (Gauge.of_le _ (mul_nonneg hp.le (std_coeff_pos hε).le) hh)

private lemma exp_tiny_le {h z : Ul ℝ} (hp : 0 < h) (hinf : 1 ≺⟦⊥⟧ h)
    (hz : z ≺⟦⊥⟧ h) : Ul.exp z ≼⟦(ofHeight h).gauge⟧ 1 := by
  rw [le_one, (ofHeight_small hp hinf).mem_iff]
  intro q hq
  have hq' := neg_pos.mpr hq
  have hz' : z ≺⟦⊥⟧ h * std (↑(-q):ℝ) :=
    hz.trans_le (by
      simpa only [mul_one] using (Gauge.LE.refl _ h).mul (std_coeff_large hq'))
  have he : z ≤ h * std (↑(-q):ℝ) :=
    (le_abs_self _).trans (hz'.abs_lt.le.trans_eq
      (abs_of_pos (mul_pos hp (std_coeff_pos hq'))))
  clear hp hinf hz hz'
  induction h using Ul.inductionOn with
  | _ h =>
    induction z using Ul.inductionOn with
    | _ z =>
      have hh : ∀ᶠ i in World.filt, z i ≤ h i * (↑(-q):ℝ) :=
        Germ.coe_le.mp he
      apply Germ.coe_le.mpr
      refine hh.mono fun i hi => ?_
      change |Real.exp (z i)| ≤ Real.exp (-h i * ↑q)
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_mul, ← mul_neg]
      rwa [Rat.cast_neg] at hi

lemma exp_tiny {h z : Ul ℝ} (hp : 0 < h) (hinf : 1 ≺⟦⊥⟧ h)
    (hz : z ≺⟦⊥⟧ h) : Ul.exp z ≍⟦(ofHeight h).gauge⟧ 1 := by
  have hn := exp_tiny_le hp hinf ((Gauge.of_abs_le _ (abs_neg z).le).trans_lt hz)
  have he : Ul.exp (-z) * Ul.exp z = 1 := by
    clear hz hn
    induction z using Ul.inductionOn with
    | _ z =>
      change seq (fun i => Real.exp (-z i) * Real.exp (z i)) = seq (fun _ => 1)
      simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨exp_tiny_le hp hinf hz, ?_⟩
  have := hn.mul (.refl _ (Ul.exp z))
  rwa [he, one_mul] at this

end Height
end OAI.MathematicalPhysics.NewtonianGravity.Gauge.Scale
