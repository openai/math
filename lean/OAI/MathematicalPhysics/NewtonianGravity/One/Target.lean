module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Slopes
public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Clock
public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ

/-!
# Targeting end behavior by suffix schedules

Paper I (Theorem B), Paper IV.

* Bounded perturbations and normalization to one bit.
* Finite palettes: `Request` API for making finitely many slope requests; and
  cumulative dithering to stay within bounded height errors.
* Infinite volume: reduces to designing a schedule per desired end behavior
  (`Target`): make finitely many slope requests, then for any palette meeting
  the requests and any block/cost parameters, encode a schedule with the
  desired effect on an end satisfying the precise clock readings.
* Height profiles for targets and for compact-volume claims.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter Set

variable {b b' L δ : ℝ} {S T t v : ℕ → ℝ}
variable {n d : ℕ} {m : Mass (Fin n)} {s : Side} {x : Phase (Fin n) d}

/-! ### General criterion for refining a clock -/

/-- Two blocks have bit counts and bit-scaled heights within `L`. -/
private structure Close (b : ℝ) (S : ℕ → ℝ) (i : ℕ) (b' : ℝ) (T : ℕ → ℝ) (j : ℕ)
    (L : ℝ) : Prop where
  heights : |b * S i - b' * T j| ≤ L
  bits : |b * i - b' * j| ≤ L

variable {i j : ℕ}

private theorem Close.symm (h : Close b S i b' T j L) : Close b' T j b S i L :=
  ⟨(abs_sub_comm ..).trans_le h.heights, (abs_sub_comm ..).trans_le h.bits⟩

private theorem Close.weight_le (h : Close b S i b' T j L) :
    weight b S i ≤ 2 ^ L * weight b' T j := by
  rw [← div_le_iff₀ (weight_pos ..), weight, weight, ← Real.rpow_sub zero_lt_two,
    neg_mul, neg_mul, ← neg_sub']
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (neg_le.mp (abs_le.mp h.heights).1)

private theorem Close.spanD_le (h : Close b S i b' T j L) :
    spanD b S i ≤ 2 ^ L * spanD b' T j := by
  rw [spanD, spanD, ← Real.rpow_add zero_lt_two]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  linear_combination (abs_le.mp h.bits).2 / 3 + 2 / 3 * (abs_le.mp h.heights).1

private def Refines (b : ℝ) (S t : ℕ → ℝ) (b' : ℝ) (T v : ℕ → ℝ) (L δ : ℝ) : Prop :=
  ∀ j, ∃ i, Close b S i b' T j L ∧ t i ≤ v j ∧ v (j+1) ≤ t (i+1) ∧
    δ * step t i ≤ step v j

private theorem Refines.lower (hf : Refines b S t b' T v L δ) (hδ : 0 < δ)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ i, c * weight b S i ≤ step t i) (j : ℕ) :
    δ * (c / 2 ^ L) * weight b' T j ≤ step v j := by
  obtain ⟨i, h, _, _, hi⟩ := hf j
  rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left
      ((div_le_iff₀' (Real.rpow_pos_of_pos zero_lt_two _)).mpr h.symm.weight_le) hc.le).trans
        (hlo i))
    hδ.le).trans hi

private theorem Reads.refine (h : Reads m s x b S t) (hT : Model b' T)
    (hf : Refines b S t b' T v L δ) (hδ : 0 < δ) :
    Reads m s x b' T v := by
  have hL := Real.rpow_pos_of_pos zero_lt_two L
  refine ⟨hT, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, _, hlo, hup, hi⟩ := hf j
    have hj := sub_pos.mp ((mul_pos hδ (h.step_pos i)).trans_le hi)
    exact time_of_mem_interval (h.times i) (h.times _) ⟨hlo, hj.le.trans hup⟩
  · obtain ⟨c, hc, hlo⟩ := h.lower
    exact ⟨_, mul_pos hδ (div_pos hc hL), hf.lower hδ hc hlo⟩
  · obtain ⟨C, hC, hup⟩ := h.upper
    refine ⟨_, mul_pos hC hL, fun j => ?_⟩
    obtain ⟨i, hi, h1, h2, _⟩ := hf j
    rw [mul_assoc]
    exact ((sub_le_sub h2 h1).trans (hup i)).trans
      (mul_le_mul_of_nonneg_left hi.weight_le hC.le)
  · obtain ⟨C, hC, hD⟩ := h.diam
    refine ⟨_, mul_pos hC hL, fun j u hu => ?_⟩
    obtain ⟨i, hi, h1, h2, _⟩ := hf j
    obtain ⟨hd1, hd2⟩ := hD i u ⟨h1.trans hu.1, hu.2.trans h2⟩
    constructor
    · rw [div_mul_eq_div_div_swap]
      exact (div_le_div_of_nonneg_right ((div_le_iff₀' hL).mpr hi.symm.spanD_le) hC.le).trans hd1
    · rw [mul_assoc]
      exact hd2.trans (mul_le_mul_of_nonneg_left hi.spanD_le hC.le)

/-! ### Bounded change of height -/

private theorem close_reheight (hb : 0 < b) (hL : ∀ j, |S j - T j| ≤ L) (j) :
    Close b S j b T j (b * L) := by
  constructor
  · rw [← mul_sub, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (hL j) hb.le
  · rw [sub_self, abs_zero]
    exact mul_nonneg hb.le ((abs_nonneg _).trans (hL j))

private theorem refines_reheight (hb : 0 < b) (hL : ∀ j, |S j - T j| ≤ L) :
    Refines b S t b T t (b * L) 1 :=
  fun j => ⟨j, close_reheight hb hL j, le_rfl, le_rfl, (one_mul _).le⟩

theorem Reads.reheight (h : Reads m s x b S t) (hT : Model b T)
    (hL : ∀ j, |S j - T j| ≤ L) :
    Reads m s x b T t :=
  h.refine hT (refines_reheight h.pos hL) zero_lt_one

theorem Anchored.reheight {c : ℝ} (h : Anchored m s x b S c) (hc : 0 < c)
    (hT : Model b T) (hL : ∀ j, |S j - T j| ≤ L) :
    Anchored m s x b T (c / 2 ^ (b * L)) := by
  obtain ⟨t, hr, ha, hlo⟩ := h
  refine ⟨t, hr.reheight hT hL, ha, ?_⟩
  simpa only [one_mul] using (refines_reheight hr.pos hL).lower zero_lt_one hc hlo

/-! ### One-bit normalization -/

/-- Sample a height every `q` steps, normalizing the increments. -/
def sample (q : ℕ) (S : ℕ → ℝ) (i : ℕ) : ℝ :=
  S (q * i) / q

variable {q : ℕ}

theorem sample_zero (h : S 0 = 0) : sample q S 0 = 0 := by
  rw [sample, Nat.mul_zero, h, zero_div]

theorem step_sample (hq : 0 < q) {a u : ℝ}
    (h : ∀ j, step S j ∈ Icc a u) (i : ℕ) :
    step (sample q S) i ∈ Icc a u := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [step, sample, sample, Nat.mul_succ, ← sub_div]
  have hx := sum_step_bounds h (q * i) q
  exact ⟨(le_div_iff₀' hq').mpr hx.1, (div_le_iff₀' hq').mpr hx.2⟩

theorem Model.sample_model (h : Model 1 S) (hq : 0 < q) : Model q (sample q S) := by
  obtain ⟨a, u, ha, hu, hs⟩ := h.steps
  exact ⟨Nat.cast_pos.mpr hq, sample_zero h.zero, a, u, ha, hu, step_sample hq hs⟩

private theorem Model.sample_close (h : Model 1 S) (hq : 0 < q)
    (i k : ℕ) (hk : k ≤ q) : Close q (sample q S) i 1 S (q * i + k) q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  constructor
  · have hs := sum_step_bounds (fun j => abs_le.mp (h.step_abs_le_one j)) (q * i) k
    rw [mul_neg_one, mul_one] at hs
    rw [sample, mul_div_cancel₀ _ hq'.ne', one_mul, abs_sub_comm]
    exact (abs_le.mpr hs).trans (Nat.cast_le.mpr hk)
  · rw [one_mul, abs_sub_comm, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr hk

private def interpolate (q : ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  t (j/q) + ↑(j % q) * (step t (j/q) / q)

private theorem interpolate_mul (hq : 0 < q) (t : ℕ → ℝ) (i : ℕ) :
    interpolate q t (q * i) = t i := by
  rw [interpolate, Nat.mul_div_cancel_left _ hq, Nat.mul_mod_right,
    Nat.cast_zero, zero_mul, add_zero]

private theorem interp (hq : 0 < q) (t : ℕ → ℝ) (i k : ℕ) (hk : k ≤ q) :
    interpolate q t (q * i + k) = t i + k * (step t i / q) := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [← Nat.mul_succ, interpolate_mul hq,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne', step, add_sub_cancel]
  · rw [Nat.add_comm, interpolate, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt hk, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

private theorem refines_interpolate (h : Model 1 S) (hq : 0 < q) (ht : Monotone t) :
    Refines q (sample q S) t 1 S (interpolate q t) q (q : ℝ)⁻¹ := by
  intro j
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < q ∧ j = q * i + k :=
    ⟨j/q, j%q, Nat.mod_lt _ hq, (Nat.div_add_mod ..).symm⟩
  refine ⟨i, h.sample_close hq _ _ hk.le, ?_⟩
  rw [step, step, Nat.add_assoc, interp hq _ _ _ hk.le, interp hq _ _ _ hk]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp : 0 ≤ step t i / q :=
    div_nonneg (sub_nonneg.mpr (ht (Nat.le_succ i))) hq'.le
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp), ?_, ?_⟩
  · apply add_le_of_le_sub_left
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hp).trans_eq
      (mul_div_cancel₀ _ hq'.ne')
  · rw [add_sub_add_left_eq_sub, ← sub_mul, Nat.cast_succ,
      add_sub_cancel_left, one_mul, inv_mul_eq_div, step]

theorem Reads.subdivide (hq : 0 < q)
    (h : Reads m s x q (sample q S) t) (hS : Model 1 S) :
    ∃ v, Reads m s x 1 S v :=
  ⟨_, h.refine hS (refines_interpolate hS hq h.strictMono.monotone) (by positivity)⟩

/-- Lower constant after subdivision. -/
def subconst (q : ℕ) (c : ℝ) : ℝ :=
  (q : ℝ)⁻¹ * (c / 2 ^ (q : ℝ))

theorem subconst_pos {c : ℝ} (hq : 0 < q) (hc : 0 < c) : 0 < subconst q c := by
  unfold subconst
  positivity

theorem Anchored.subdivide (hq : 0 < q) {c : ℝ}
    (h : Anchored m s x q (sample q S) c) (hc : 0 < c) (hS : Model 1 S) :
    Anchored m s x 1 S (subconst q c) := by
  obtain ⟨t, hr, ht, hlo⟩ := h
  have hδ : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hq)
  have hf := refines_interpolate hS hq hr.strictMono.monotone
  have hr' := hr.refine hS hf hδ
  have ht' : 0 ≤ interpolate q t 0 := by
    have e := interpolate_mul hq t 0
    rw [Nat.mul_zero] at e
    exact ht.trans e.ge
  exact ⟨_, hr', ht', hf.lower hδ hc hlo⟩

/-! ### Preserving a uniform budget -/

variable {z : ℝ}

theorem Budget.const (S : ℕ → ℝ) : Budget m z b (fun _ => S) :=
  ⟨_, fun _ _ => le_rfl⟩

theorem Budget.reheight {S T : Ghost → ℕ → ℝ} (h : Budget m z b T) (hb : 0 < b)
    (hL : ∀ τ, Echo.Faithful m z τ → ∀ j, |S τ j - T τ j| ≤ L) :
    Budget m z b S := by
  obtain ⟨B, hB⟩ := h
  refine ⟨2 ^ (b * L) * B, fun τ hτ =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (hB τ hτ) (by positivity))⟩
  have hc := close_reheight hb (hL τ hτ)
  by_cases hs : Summable (weight b (S τ))
  · have ht := Summable.of_nonneg_of_le (fun _ => (weight_pos ..).le)
      (fun j => (hc j).symm.weight_le) (hs.mul_left _)
    exact hasSum_le (fun j => (hc j).weight_le) hs.hasSum (ht.hasSum.mul_left _)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (weight_pos ..).le)

private theorem Model.summable_of_sample (h : Model 1 S) (hq : 0 < q)
    (hs : Summable (weight q (sample q S))) :
    Summable (weight 1 S) := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← (Nat.divModEquiv q).symm.summable_iff, ← (Equiv.prodComm ..).summable_iff,
    summable_prod_of_nonneg]
  swap
  · exact fun _ => (weight_pos ..).le
  refine ⟨fun k => ?_, (hasSum_fintype _).summable⟩
  refine Summable.of_nonneg_of_le (fun _ => (weight_pos ..).le) (fun i => ?_)
    (hs.mul_left (2 ^ (q : ℝ)))
  change weight 1 S (i * q + ↑k) ≤ _
  rw [Nat.mul_comm]
  exact (h.sample_close hq i k k.isLt.le).symm.weight_le

theorem Budget.coarse {S : Ghost → ℕ → ℝ} (h : Budget m z 1 S)
    (hS : ∀ τ, Echo.Faithful m z τ → Model 1 (S τ)) (hq : 0 < q) :
    Budget m z q (fun τ => sample q (S τ)) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun τ hτ => le_trans ?_ (hB τ hτ)⟩
  by_cases hs : Summable (weight q (sample q (S τ)))
  · refine hs.tsum_le_tsum_of_inj (q * ·) (fun _ _ e => Nat.eq_of_mul_eq_mul_left hq e)
      (fun _ _ => (weight_pos ..).le) (fun i => ?_) ((hS τ hτ).summable_of_sample hq hs)
    change weight q (sample q (S τ)) i ≤ weight 1 (S τ) (q*i)
    rw [weight, weight, sample, neg_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne',
      neg_one_mul]
  · rw [tsum_eq_zero_of_not_summable hs]
    exact tsum_nonneg fun _ => (weight_pos ..).le

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates

/-!
## Simulating block schedules with finite palettes

To play a height program with increments in a compact interval of admissible
slopes, it suffices to have two palette entries bracketing that interval.
Dither between them by cumulative rounding. This keeps heights boundedly close
to target; and if the height program yields exact rational answers in uniform NC,
the choices too can be made in uniform NC.

We also set up an interface for making requests on a palette.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter MeasureTheory NC Set

variable {n d r : ℕ} {m : Mass (Fin n)} {p : Palette r} {ε : ℝ}

/-! ### Making requests -/

def Request (n d : ℕ) (P : ∀ r, Palette r → Prop) : Prop :=
  ∃ A : Set ℚ, A.Finite ∧ (∀ a ∈ A, (a : ℝ) ∈ slopes n d) ∧
    ∀ r (p : Palette r), p.Good n d → Covers p A → P r p

variable {P Q : ∀ r, Palette r → Prop}

namespace Request

theorem all (h : ∀ r p, P r p) : Request n d P :=
  ⟨∅, finite_empty, fun _ h => h.elim, fun _ _ _ _ => h _ _⟩

theorem mono (hp : Request n d P) (h : ∀ r (p : Palette r), p.Good n d → P r p → Q r p) :
    Request n d Q := by
  obtain ⟨A, hf, ha, hc⟩ := hp
  exact ⟨A, hf, ha, fun _ _ hg he => h _ _ hg (hc _ _ hg he)⟩

theorem and (hp : Request n d P) (hq : Request n d Q) :
    Request n d (fun r p => P r p ∧ Q r p) := by
  obtain ⟨A, ha, ha', ha''⟩ := hp
  obtain ⟨B, hb, hb', hb''⟩ := hq
  exact ⟨A ∪ B, ha.union hb, fun i hi => Or.elim hi (ha' i) (hb' i), fun _ _ hg he =>
    ⟨ha'' _ _ hg (he.subset subset_union_left), hb'' _ _ hg (he.subset subset_union_right)⟩⟩

theorem entry {a : ℚ} (ha : (a : ℝ) ∈ slopes n d) :
    Request n d (fun _ p => ∃ i, slope p i = (a : ℝ)) :=
  ⟨{a}, finite_singleton _, by simpa using ha, fun _ _ _ he => he _ rfl⟩

theorem widen {a u : ℝ} (ha : a ∈ slopes n d) (hu : u ∈ slopes n d) :
    Request n d (fun _ p => ∃ i k, slope p i < a ∧ u < slope p k) := by
  obtain ⟨_, _, h₁, h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_slopes n d).mem_nhds ha)
  obtain ⟨_, _, h₃, h₄⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((isOpen_slopes n d).mem_nhds hu)
  obtain ⟨_, h₅, h₆⟩ := exists_rat_btwn h₁.1
  obtain ⟨_, h₇, h₈⟩ := exists_rat_btwn h₃.2
  have h := (entry (h₂ ⟨h₅, h₆.trans h₁.2⟩)).and (entry (h₄ ⟨h₃.1.trans h₇, h₈⟩))
  exact h.mono fun _ _ _ ⟨⟨_, hi⟩, ⟨_, hk⟩⟩ => ⟨_, _, hi.trans_lt h₆, h₇.trans_eq hk.symm⟩

theorem realize (h : Request n d P) (blocks : PaletteBlocks)
    (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1) (hε : ε ∈ Ioo 0 1) :
    ∃ (r : ℕ) (p : Palette r), P r p ∧ ∃ b I, 0 < b ∧ Produces m d ε p b I := by
  obtain ⟨_, hf, ha, he⟩ := h
  obtain ⟨_, _, hg, hc, hp⟩ := exists_palette hn hd hf ha
  exact ⟨_, _, he _ _ hg hp, blocks m hn hd hm ht ε hε _ hg hc⟩

end Request

/-! ### Dithering -/

variable {a u : ℝ} {T : ℕ → ℝ} {i k : Fin (r+1)}

def countHi (a u : ℝ) (T : ℕ → ℝ) (j : ℕ) : ℤ :=
  ⌊(T j - a * j) / (u - a)⌋

private theorem count_step (h : a < u) (j : ℕ) (hj : step T j ∈ Icc a u) :
    countHi a u T (j+1) = countHi a u T j ∨
      countHi a u T (j+1) = countHi a u T j + 1 := by
  obtain ⟨ha, hu⟩ := hj
  unfold step at ha hu
  let x (k : ℕ) := T k - a * k
  have hlo : x j ≤ x (j+1) := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    linear_combination ha
  have hhi : x (j+1) ≤ x j + (u-a) := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    linear_combination hu
  have hg := sub_pos.mpr h
  have hl := Int.floor_mono (div_le_div_of_nonneg_right hlo hg.le)
  have hh := Int.floor_mono (div_le_div_of_nonneg_right hhi hg.le)
  rw [add_div, div_self hg.ne', Int.floor_add_one] at hh
  unfold countHi
  unfold x at hh hl
  omega

def dither (p : Palette r) (i k : Fin (r+1)) (T : ℕ → ℝ) (j : ℕ) : Fin (r+1) :=
  let c := countHi (slope p i) (slope p k) T
  if c (j+1) = c j then i else k

theorem dither_close (h : slope p i < slope p k)
    (ht : ∀ j, step T j ∈ Icc (slope p i) (slope p k)) (j : ℕ) :
    |height p (dither p i k T) j - (T j - T 0)| ≤ slope p k - slope p i := by
  let c := countHi (slope p i) (slope p k) T
  let S (j : ℕ) := slope p i * j + c j * (slope p k - slope p i)
  have herr t : T t - S t ∈ Icc 0 (slope p k - slope p i) := by
    rw [show S t = _ + _ from rfl, ← sub_sub]
    exact ⟨Int.sub_floor_div_mul_nonneg _ (sub_pos.mpr h),
      (Int.sub_floor_div_mul_lt _ (sub_pos.mpr h)).le⟩
  have he : height p (dither p i k T) j = S j - S 0 := by
    refine Eq.trans ?_ (sum_step S j)
    refine Finset.sum_congr rfl fun t _ => ?_
    change slope p (if c (t+1) = c t then i else k) = step S t
    unfold step S
    rw [Nat.cast_add, Nat.cast_one]
    split
    · rw [‹c (t+1) = c t›]
      ring
    · rw [show c (t+1) = c t + 1 from (count_step h t (ht t)).resolve_left ‹_›,
        Int.cast_add, Int.cast_one]
      ring
  rw [he]
  apply abs_le.mpr
  constructor
  · linear_combination (herr j).2 + (herr 0).1
  · linear_combination (herr j).1 + (herr 0).2

theorem runs_dither {mode : Mode} (p : Palette r) (i k) {α : Type} {C : Ctx α} {j : α → ℕ}
    {T : α → ℕ → ℝ} (hj : Runs mode C j) (ht : RunsQ mode C (fun a => T a (j a)))
    (ht' : RunsQ mode C (fun a => T a (j a+1))) :
    Runs mode C (fun a => dither p i k (T a) (j a)) := by
  simp only [dither, countHi, slope]
  exact Runs.ite (by nc) (Runs.const _) (Runs.const _)

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates

/-! ## Targeting -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Hears

open Filter NC

variable {α : Type} {C : Ctx α} {τ : α → Ghost} {i j : α → ℕ} {K L : ℕ}

theorem take (h : Hears C τ j L) (hi : Runs .nc C i)
    (hle : ∀ᶠ a in C.l, i a ≤ bandwidth L (j a)) :
    Runs .nc C (fun a => (τ a).take (i a)) :=
  (Runs.take h hi).congr (hle.mono fun _ ha => Ghost.take_take _ ha)

theorem weaker (h : Hears C τ j L) (hi : Runs .nc C i)
    (hle : ∀ᶠ a in C.l, bandwidth K (i a) ≤ bandwidth L (j a)) :
    Hears C τ i K :=
  h.take (by unfold bandwidth; nc) hle

end OAI.MathematicalPhysics.NewtonianGravity.One.Hears

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Rates

open Filter MeasureTheory NC Set

variable {n d r : ℕ} {m : Mass (Fin n)} {z ε : ℝ}

abbrev Aim (n d : ℕ) := Side → Phase (Fin n) d → Prop

def Programs (m : Mass (Fin n)) (z : ℝ) (G : Aim n d) (p : Palette r) : Prop :=
  ∀ b : ℕ, 0 < b → ∀ I, ∃ e,
    Chat m {z} (fun _ => e) I ∧
    Budget m z b (fun τ => height p (e τ)) ∧
    ∀ τ, Echo.Faithful m z τ → ∀ s x t, Reads m s x b (height p (e τ)) t →
      Precise b (height p (e τ)) t (e τ) → G s x

/-- A property of through ends can be targeted. -/
def Target (m : Mass (Fin n)) (z : ℝ) (G : Aim n d) : Prop :=
  Request n d (fun _ => Programs m z G)

variable {G G' : Aim n d}

theorem Target.mono (h : Target m z G) (hG : ∀ s x, G s x → G' s x) :
    Target m z G' := by
  refine Request.mono h (fun _ _ _ hp b hb I => ?_)
  obtain ⟨e, he, hb, hp⟩ := hp b hb I
  exact ⟨e, he, hb, fun _ hτ _ _ _ hr hu => hG _ _ (hp _ hτ _ _ _ hr hu)⟩

theorem chat_const {β : Type} [Encode β] (I) (i : β) :
    Chat m {z} (fun _ _ _ => i) I :=
  ⟨0, fun _ _ _ _ => Runs.const i⟩

private theorem Target.conditional {p : Prop} (h : p → Target m z G) :
    Target m z (fun s x => p → G s x) := by
  by_cases hp : p
  · exact (h hp).mono fun _ _ hg _ => hg
  · exact Request.all fun _ _ _ _ I =>
      ⟨_, chat_const I 0, Budget.const _, fun _ _ _ _ _ _ _ h => (hp h).elim⟩

theorem PaletteBlocks.combine (pb : PaletteBlocks)
    (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1) (hε : ε ∈ Ioo 0 1)
    (E : ℝ) (J : Biv d) (through : Side → Prop) (G : Side → Aim n d)
    (hG : ∀ s, through s → Target m (centeredInput E J) (G s)) :
    InfiniteVolume m ε E J through (fun s => G s s) := by
  have hp (s) := Target.conditional (hG s)
  obtain ⟨r, p, ⟨hp, hf⟩, b, I, hb, hv⟩ :=
    (Request.and (hp .past) (hp .future)).realize pb hn hd hm ht hε
  have h (s) : Programs m (centeredInput E J) (fun u x => through s → G s u x) p := by
    cases s
    · exact hf
    · exact hp
  choose e he hc hg using fun s => h s b hb I
  intro W hW
  refine top_unique ((hv.infinite E J through e he hc W hW).ge.trans (measure_mono ?_))
  rintro x ⟨ij, hx⟩
  refine ⟨ij, fun s => ⟨fun ht => ?_, (hx s).2⟩⟩
  obtain ⟨⟨_, hτ, _, hr, hu⟩, hx⟩ := (hx s).1 ht
  exact ⟨hg s _ hτ _ _ _ hr hu ht, hx⟩

/-! ### Theorem B assembly -/

abbrev Goal (n d : ℕ) := Mass (Fin n) → Aim n d

def Build (n d : ℕ) (G : Goal n d) : Prop :=
  ∀ m z, Target m z (G m)

def BuildSuper (n d : ℕ) (l : Law) : Prop :=
  Build n d (fun m s x => m.Super s x ∧ l.Holds m s x)

def BuildExpl (n d : ℕ) (l : Law) : Prop :=
  Build n d (fun m s x => m.Explosive s x ∧ l.Holds m s x)

def AllLaws (n d : ℕ) : Prop :=
  (∀ l : Law, l.Valid n (superInterior n d) True → BuildSuper n d l) ∧
  (∀ l : Law, l.Valid n (explInterior n d) False → BuildExpl n d l)

private theorem default_window : Window (Ioi 0) :=
  ⟨subset_rfl, measurableSet_Ioi, isOpen_Ioi.measure_pos _ nonempty_Ioi⟩

private def pair {X : Type} (x y : X) : Side → X
  | .past => x
  | .future => y


private theorem aim_prescription (m : Mass (Fin n)) (z : ℝ) (hl : AllLaws n d)
    {P : Prescription} (hp : P.Valid n d) :
    ∃ G W, (P ≠ .normal → Target m z G) ∧ Window W ∧
      ∀ s (x : Phase (Fin n) d),
        (P ≠ .normal → G s x) →
        (¬(P ≠ .normal) → m.Normal s x) →
        ((m.vf d).life s x ≠ ⊤ → ((m.vf d).life s x).toReal ∈ W) →
        P.Holds m s x := by
  cases P with
  | normal =>
    exact ⟨fun _ _ => True, _, fun h => (h rfl).elim, default_window,
      fun _ _ _ h _ => h (not_not.mpr rfl)⟩
  | super l =>
    exact ⟨_, _, fun _ => hl.1 l hp m z, default_window, fun _ _ h _ _ => h (by simp)⟩
  | explosive l W =>
    refine ⟨_, W, fun _ => hl.2 l hp.1 m z, hp.2, fun _ _ h _ ht => ?_⟩
    obtain ⟨hx, hl⟩ := h (by simp)
    exact ⟨hx, hl, ht hx.2.1⟩

theorem realization_of_laws (pb : PaletteBlocks)
    (hlaws : ∀ n d, 5 ≤ n → d = 2 ∨ d = 3 → AllLaws n d) :
    AnomalousStrong := by
  intro n d m ε hε E J hn hd hm ht P Q hp hq _
  have hv (s) : (pair P Q s).Valid n d := by
    cases s
    · exact hq
    · exact hp
  choose G W hG hW h using fun s =>
    aim_prescription m (centeredInput E J) (hlaws n d hn hd) (hv s)
  have hv := pb.combine hn hd hm ht hε E J (fun s => pair P Q s ≠ .normal) G hG W hW
  refine top_unique (hv.ge.trans (measure_mono ?_))
  rintro x ⟨ij, hx⟩
  have hr (s) : (pair P Q s).Holds m s x ∧
      (pair P Q s ≠ .normal → Recedes m s ε ij x) :=
    ⟨h s s x (fun hp => ((hx s).1 hp).1) (hx s).2.1 (hx s).2.2,
      fun hp => ((hx s).1 hp).2⟩
  exact ⟨ij, hr .past, hr .future⟩

/-! ### Scheduling cost for cumulative dithering -/

/-- As `ChatQ` with depth bound and rate allowance. Depth includes one extra
to allow looking at the next height for dithering. -/
def LowQ (m : Mass (Fin n)) (A : Set ℝ) (I : ℕ) (T : ℝ → Ghost → ℕ → ℝ) : Prop :=
  ∃ K, ∀ {α : Type} {C : Ctx α} {z τ j}, Sample C m A z → Slot C j → Hears C τ j K →
    (∀ᶠ a in C.l, j a ≤ (I+1) * C.n a + 1) →
      RunsQ (.rate ((I:ℝ)+1)⁻¹) C (fun a => T (z a) (τ a) (j a))

variable {A : Set ℝ} {T : ℝ → Ghost → ℕ → ℝ}

theorem low_chat (h : ChatQ m A T) (I) : LowQ m A I T := by
  obtain ⟨K, h⟩ := h
  exact ⟨K, fun hz hj hτ _ => (h hz hj hτ).up⟩

theorem LowQ.chat_dither {I} (p : Palette r) (i k) (h : LowQ m A I T) :
    Chat m A (fun z τ => dither p i k (T z τ)) I := by
  obtain ⟨K, h⟩ := h
  refine ⟨K+6, ?_⟩
  intro _ C _ _ j hz hj hτ hb
  have hj' : Slot C (fun a => j a + 1) :=
    ⟨hj.runs.add (Runs.const 1), hj.poly.add (IsPoly.const _)⟩
  refine runs_dither p i k hj.runs.up
    (h hz hj (hτ.weaker hj.runs ?_) (hb.mono fun _ h => Nat.le_succ_of_le h))
    (h hz hj' (hτ.weaker hj'.runs ?_) (hb.mono fun _ h => Nat.succ_le_succ h))
  · exact Eventually.of_forall fun a => by unfold bandwidth; omega
  · refine Eventually.of_forall fun a => ?_
    have hs := size_add (j a) 1
    rw [show Nat.size 1 = 1 from rfl] at hs
    unfold bandwidth
    omega

private theorem chat_sample (h : ChatQ m A T) (b : ℕ) :
    ChatQ m A (fun z τ => sample b (T z τ)) := by
  obtain ⟨K, h⟩ := h
  refine ⟨K + 3*b.size, ?_⟩
  rintro _ C _ _ j hz ⟨hj, hp⟩ hτ
  have hs : Slot C (fun a => b * j a) := ⟨by nc, by nc⟩
  refine (h hz hs (hτ.weaker hs.runs (Eventually.of_forall fun a => ?_))).div (by nc)
  have := size_mul b (j a)
  unfold bandwidth
  omega

variable {a u : ℝ}

private theorem close_sample {p : Palette r} {S : ℕ → ℝ} {b : ℕ} (hb : 0 < b)
    {i k} (hi : slope p i < a) (hk : u < slope p k)
    (hs : S 0 = 0 ∧ ∀ j, step S j ∈ Icc a u) :
    ∀ j, |height p (dither p i k (sample b S)) j - sample b S j| ≤ slope p k - slope p i := by
  have hau := (hs.2 0).1.trans (hs.2 0).2
  simpa only [sample_zero hs.1, sub_zero] using
    dither_close (hi.trans (hau.trans_lt hk)) fun j =>
      Icc_subset_Icc hi.le hk.le (step_sample hb hs.2 j)

/-- Targets via height profiles with a uniform budget. -/
theorem Target.of_profile (S : Ghost → ℕ → ℝ) (hr : ChatQ m {z} (fun _ => S))
    (ha : a ∈ slopes n d) (hu : u ∈ slopes n d)
    (hs : ∀ τ, Echo.Faithful m z τ → S τ 0 = 0 ∧ ∀ j, step (S τ) j ∈ Icc a u)
    (hc : Budget m z 1 S)
    (hG : ∀ τ, Echo.Faithful m z τ → ∀ s x t, Reads m s x 1 (S τ) t → G s x) :
    Target m z G := by
  apply (Request.widen ha hu).mono
  rintro _ p _ ⟨i, k, hi, hk⟩ b hb I
  have hd τ hτ := close_sample hb hi hk (hs τ hτ)
  have hm τ (hτ : Echo.Faithful m z τ) : Model 1 (S τ) :=
    ⟨zero_lt_one, (hs τ hτ).1, a, u, ha.1, hu.2.1, (hs τ hτ).2⟩
  refine ⟨_, (low_chat (chat_sample hr b) I).chat_dither p i k,
    (hc.coarse hm hb).reheight (Nat.cast_pos.mpr hb) hd, fun τ hτ _ _ _ hr _ => ?_⟩
  have hm := hm τ hτ
  obtain ⟨_, hr⟩ := (hr.reheight (hm.sample_model hb) (hd τ hτ)).subdivide hb hm
  exact hG τ hτ _ _ _ hr

/-- Compact uniform conclusion via height profiles. -/
theorem PaletteBlocks.blocks (pb : PaletteBlocks)
    (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1)
    (S : ℝ → Ghost → ℕ → ℝ) (hr : ChatQ m A S)
    (ha : a ∈ slopes n d) (hu : u ∈ slopes n d)
    (hs : ∀ z ∈ A, ∀ τ, Echo.Faithful m z τ →
      S z τ 0 = 0 ∧ ∀ j, step (S z τ) j ∈ Icc a u) :
    CompactVolume (d := d) m A (fun z c x => ∃ τ, Echo.Faithful m z τ ∧
      Anchored m .future x 1 (S z τ) c) := by
  intro probe B
  obtain ⟨r, p, ⟨i, k, hi, hk⟩, b, I, hb, hp⟩ := (Request.widen ha hu).realize pb hn hd hm ht
    (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  obtain ⟨c, v, hc, hv, K, hK, hsub, hvol⟩ :=
    hp.compact A _ ((low_chat (chat_sample hr b) I).chat_dither p i k) probe B
  have hc' : 0 < c / 2 ^ ((b : ℝ) * (slope p k - slope p i)) :=
    div_pos hc (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨_, v, subconst_pos hb hc', hv, K, hK, hsub,
    fun E J hB hE hz => (hvol E J hB hE hz).trans (measure_mono ?_)⟩
  rintro x ⟨hx, hp, τ, hτ, hr⟩
  have hs := hs _ hz τ hτ
  have hm : Model 1 (S (centeredInput E J) τ) :=
    ⟨zero_lt_one, hs.1, a, u, ha.1, hu.2.1, hs.2⟩
  exact ⟨hx, hp, τ, hτ,
    (hr.reheight hc (hm.sample_model hb) (close_sample hb hi hk hs)).subdivide hb hc' hm⟩

/-! ### Ideal-height criterion for targets -/

/-- Low-rate approximations to the ideal height. Arbitrarily accurate steps;
accumulated error need only be bounded. -/
def Soft (m : Mass (Fin n)) (z : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ I,
    ∃ T B, LowQ m {z} I (fun _ => T) ∧
      ∀ τ, Echo.Faithful m z τ → (∀ j, |step (T τ) j - step S j| ≤ δ) ∧ ∀ j, |S j - T τ j| ≤ B

/-- Arbitrarily close approximate profiles, a convenient sufficient condition. -/
def ApproxChat (m : Mass (Fin n)) (z : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ T, ChatQ m {z} (fun _ => T) ∧
      ∀ τ, Echo.Faithful m z τ → ∀ j, |S j - T τ j| ≤ δ

theorem ApproxChat.soft {S} (h : ApproxChat m z S) : Soft m z S := by
  intro δ hδ I
  obtain ⟨T, ht, he⟩ := h _ (half_pos hδ)
  refine ⟨T, _, low_chat ht I, fun _ hτ => ⟨fun j => ?_, he _ hτ⟩⟩
  have he := he _ hτ
  rw [abs_sub_comm, step, step, sub_sub_sub_comm]
  exact ((abs_sub ..).trans (add_le_add (he _) (he _))).trans_eq (add_halves δ)

theorem Target.of_ideal {S : ℕ → ℝ} (hs : Soft m z S)
    (hz : S 0 = 0) (ha : a ∈ slopes n d) (hu : u ∈ slopes n d)
    (hstep : ∀ j, step S j ∈ Icc a u)
    (hG : ∀ {b s x t}, Reads m s x b S t → G s x) :
    Target m z G := by
  apply (Request.widen ha hu).mono
  rintro _ p _ ⟨i, k, hi, hk⟩ b hb I
  obtain ⟨T, B, ht, he⟩ := hs _ (lt_min (sub_pos.mpr hi) (sub_pos.mpr hk)) I
  have hm : Model b S := ⟨Nat.cast_pos.mpr hb, hz, a, u, ha.1, hu.2.1, hstep⟩
  have hd τ (hτ : Echo.Faithful m z τ) (j) :
      |height p (dither p i k (T τ)) j - S j| ≤ slope p k - slope p i + (B+B) := by
    obtain ⟨herr, he⟩ := he τ hτ
    have htstep j : step (T τ) j ∈ Icc (slope p i) (slope p k) := by
      have he' := herr j
      constructor
      · linear_combination (abs_le.mp (he'.trans (min_le_left ..))).1 + (hstep j).1
      · linear_combination (abs_le.mp (he'.trans (min_le_right ..))).2 + (hstep j).2
    have hik := hi.trans (((hstep 0).1.trans (hstep 0).2).trans_lt hk)
    refine (abs_sub_le ..).trans (add_le_add (dither_close hik htstep j) ?_)
    rw [abs_sub_comm, show S j = S j - S 0 by rw [hz, sub_zero], sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (he j) (he 0))
  exact ⟨_, ht.chat_dither p i k, (Budget.const S).reheight hm.pos hd,
    fun τ hτ _ _ _ hr _ => hG (hr.reheight hm (hd τ hτ))⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Rates
