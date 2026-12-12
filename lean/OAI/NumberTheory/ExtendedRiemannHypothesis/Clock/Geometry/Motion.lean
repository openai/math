module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

/-- A little above the lowest time `L`. -/
def L' (p : Params) : ℝ := 1 - ρ p / 2

namespace Frame

variable (c : Frame p)

/-- Forward invariant at degree `n`. -/
def Forward (n : ℕ) (P : Plane) : Prop :=
  -(ρ p / 100) - n * δ p ≤ c.lag (L' p) P

/-- Backward invariant at degree `n`. -/
def Target (n : ℕ) (P : Plane) : Prop :=
  0.8 + n * δ p ≤ c.ell P ∧
  P 0 ≤ 1.2 - n * δ p ∧
  c.lag (H p) P ≤ -(n * δ p)

/-- The anchor's momentum is here (inside its sector or small). -/
def Anchor (P : Plane) : Prop :=
  c.Iy.interior P ∨ p.M ^ 10 * ‖P‖ ≤ 1

/-- Each letter's momentum is here (inside the bit sector or small). -/
def Letter (P : Plane) : Prop :=
  c.Ix.interior P ∨ p.Z * ‖P‖ ≤ 1

/-- Consequences of a bound outside a sector from a holding wall. -/
lemma tiny {P : Plane} {ε : ℝ} (h : p.M ^ 4 * ‖P‖ ≤ ε) :
    |P 0| ≤ ε ∧ |c.ell P| ≤ ε ∧ ∀ t : ℝ, |t| ≤ 2 → |c.lag t P| ≤ ε := by
  have hM : 1 ≤ p.M := by linarith only [M_large p]
  refine ⟨le_trans (PiLp.norm_apply_le P 0) (le_trans ?_ h),
    (c.abs_ell_le _).trans (le_trans ?_ h),
    fun t ht ↦ (c.abs_lag_le ht _).trans h⟩
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) (by positivity)

private lemma tiny_anchor {P : Plane} (h : p.M ^ 10 * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ ρ p / 100 := by
  scl -generic unfold [ρ] only [h, p.q_lower, p.M_lower]

lemma tiny_letter {P : Plane} (h : p.Z * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ δ p := by
  scl -generic unfold [Params.Z, δ, Params.a, Params.k] only [h, p.lower]

lemma anchor_forward {P : Plane} (hy : c.Anchor P) : c.Forward 0 P := by
  have hr := (rates p).1
  have hl : 0 < L' p ∧ L' p ≤ 1 := by
    unfold L'
    constructor <;> linarith only [rates p]
  simp only [Forward, Nat.cast_zero, zero_mul, sub_zero]
  rcases hy with hy | hy
  · -- Here ell ≤ (1 + ρ²) s. Use (L') (1 + ρ²) ≤ 1.
    have hl' : L' p * (1 + ρ p ^ 2) ≤ 1 := by
      unfold L'
      have := mul_le_mul_of_nonneg_left (rates p).2.1 hr.le
      linarith only [this, pow_nonneg hr.le 3, hr]
    unfold lag
    have := mul_le_mul_of_nonneg_left (c.ell_anchor hy).2 hl.1.le
    linarith only [this, mul_le_mul_of_nonneg_right hl' hy.1.le, hr]
  · exact neg_le_of_abs_le ((c.tiny (tiny_anchor hy)).2.2 _ (by rw [abs_of_pos hl.1]; linarith))

lemma anchor_interior {P : Plane} (hy : c.Anchor P) (ht : c.Target 0 P) :
    c.Iy.interior P := by
  rcases hy with hy | hy
  · exact hy
  · have he := le_of_abs_le (c.tiny (tiny_anchor hy)).2.1
    have hlow : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [hlow, he, rates p]

lemma endpoint_target {P : Plane} (hs : P 0 ∈ Set.Icc 0.9 1.1) (hw : c.Iw.interior P) :
    c.Target (2 * p.k) P := by
  have he : 0.85 ≤ c.ell P := by
    apply le_trans _ (c.ell_output hw)
    refine le_trans (b := (0.99 : ℝ) * 0.9) (by norm_num) ?_
    exact mul_le_mul (by linarith only [rates p]) hs.1 (by norm_num) (by linarith only [rates p])
  have herr := (cum_slack p le_rfl).2
  refine ⟨by linarith only [he, herr, rates p], by linarith only [hs.2, herr, rates p], ?_⟩
  have hm := ((c.interior_output_iff hw.1).mp hw).2
  have hgap : ρ p / 2 ≤ H p - c.closeTime := by linarith only [c.output_times, rates p]
  have hr := (rates p).1
  have h := mul_le_mul hgap he (by norm_num) (by linarith only [hgap, hr])
  unfold lag
  linarith only [hm, h, hr, herr]

/-- In a transition, a letter can only increase `s` and `lag`, and decrease
`ell`, up to our one-step slack. -/
lemma letter_geometry {Q : Plane} (hq : c.Letter Q) :
    -δ p ≤ Q 0 ∧ c.ell Q ≤ δ p ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      -δ p ≤ c.lag t Q ∧
      (Q 0 ≤ p.a / 4 → c.lag t Q ≤ p.a / 2) ∧
      (4 * p.b ≤ Q 0 → 4 * p.b ≤ c.lag t Q) := by
  rcases hq with hx | hx
  · have ⟨hlo, hhi⟩ := c.ell_bit hx
    have hd : 0 < δ p := by linarith only [rates p]
    have hs := hx.1
    refine ⟨(neg_nonpos.mpr hd.le).trans hs.le, hhi.trans hd.le, fun t ht ↦ ?_⟩
    have hlow : Q 0 ≤ c.lag t Q := by
      unfold lag
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hhi]
    refine ⟨(neg_nonpos.mpr hd.le).trans (hs.le.trans hlow), fun h ↦ ?_, fun h ↦ h.trans hlow⟩
    unfold lag
    have h1 : ρ p ^ 2 ≤ 1 / 2 := by nlinarith only [(rates p).1, (rates p).2.1]
    linarith only [hlo, h, mul_le_mul_of_nonneg_right h1 hs.le,
      mul_le_mul_of_nonpos_right ht.2 hhi]
  · obtain ⟨hs, he, ht⟩ := c.tiny (tiny_letter hx)
    refine ⟨neg_le_of_abs_le hs, le_of_abs_le he, fun t ht' ↦ ?_⟩
    specialize ht t (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
    refine ⟨neg_le_of_abs_le ht, fun _ ↦
      (le_of_abs_le ht).trans (by linarith only [rates p]), fun h ↦ ?_⟩
    linarith only [le_of_abs_le hs, h, rates p]

lemma step {P Q : Plane} (hq : c.Letter Q) {n : ℕ} :
    (c.Forward n P → c.Forward (n + 1) (Q + P)) ∧
    (c.Target (n + 1) (Q + P) → c.Target n P) := by
  obtain ⟨hs, he, hlag⟩ := c.letter_geometry hq
  unfold Forward Target
  rw [c.lag_add, c.ell_add, c.lag_add]
  push_cast
  constructor
  · have hl : L' p ∈ Set.Icc (0 : ℝ) 2 := by
      unfold L'; constructor <;> linarith only [rates p]
    intro hf
    linarith only [(hlag _ hl).1, hf]
  · have hh : H p ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> linarith only [rates p]
    rintro ⟨hte, hts, htl⟩
    change Q 0 + P 0 ≤ _ at hts
    exact ⟨by linarith only [he, hte], by linarith only [hs, hts],
      by linarith only [htl, (hlag _ hh).1]⟩

/-- The two invariants together ensure `ell` remains in a bounded interval
away from zero, and the angular time `s / ell` remains in the time window. -/
lemma pin {P : Plane} {n : ℕ} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
      L p * c.ell P ≤ P 0 ∧ P 0 ≤ H p * c.ell P := by
  obtain ⟨he, hs, hlag⟩ := ht
  have herr := cum_slack p hn
  have he' : 0.8 ≤ c.ell P := by linarith only [he, herr.1]
  have hl : L p * c.ell P ≤ P 0 := by
    have hr := (rates p).1
    unfold L
    unfold Forward lag L' at hf
    linarith only [mul_le_mul_of_nonneg_left he' hr.le, hf, herr.2, hr]
  have he'' : 0.99 * c.ell P ≤ P 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [rates p]) (by linarith only [he'])) hl
  unfold lag at hlag
  exact ⟨⟨he', by linarith only [he'', hs, herr.1]⟩, hl, by linarith only [hlag, herr.1]⟩

end Frame

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma anchor_time {P : Plane} {i : g.Bin}
    (hy : c.Anchor P) (ht : c.Target 0 P) (hi : P ∈ g.fan.cover i) :
    g.time i ≤ 1 := by
  obtain ⟨⟨he, -⟩, hl, hh⟩ := c.pin (by omega) (c.anchor_forward hy) ht
  have he' : 0 < c.ell P := by linarith only [he]
  have hlag := (g.lag_of_cover he' hi hl hh).1
  apply (mul_le_mul_iff_left₀ he').mp
  rw [one_mul]
  exact (sub_nonneg.mp hlag).trans (c.ell_anchor (c.anchor_interior hy ht)).1

lemma tracked {P : Plane} {n : ℕ} {i : g.Bin} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) (hi : P ∈ g.fan.cover i) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ p.a / 10 := by
  obtain ⟨he, hl, hh⟩ := c.pin hn hf ht
  have e := g.lag_of_cover (by linarith only [he.1]) hi hl hh
  refine ⟨he, e.1, e.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ δ p by linarith only [rates p]), rates p]

/-- Displacement of a tracking transition. Comparing lag against the source
timestamp, the lag of the letter equals
`new lag + (displacement) * ell(target point) - old lag`.
Both tracking lags are close to zero; this gives speed comparison against
the horizontal momentum of the letter. -/
lemma speed {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  have hp := (g.tracked hn.le hf ((c.step hq).2 ht) hj).2
  have hr := g.tracked hn ((c.step hq).1 hf) ht hi
  have htime : g.time j ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith only [g.time_bounds j, rates p]
  have hl := ((c.letter_geometry hq).2.2 _ htime).2
  have hid := c.lag_sep (g.time j) (g.time i) (Q + P)
  rw [c.lag_add] at hid
  have he : 0 < c.ell (Q + P) := by linarith only [hr.1.1]
  constructor
  · intro hs
    apply (mul_lt_mul_iff_left₀ he).mp
    have ha := (rates p).2.2.1
    linarith only [hid, hl.1 hs, hp.2, hr.2.1, ha, mul_le_mul_of_nonneg_left hr.1.1 ha.le]
  · intro hs
    apply (mul_le_mul_iff_left₀ he).mp
    have hb : 0 ≤ p.b := by linarith only [rates p]
    linarith only [hid, hl.2 hs, hp.1, hr.2.2, rates p, mul_le_mul_of_nonneg_left hr.1.2 hb]

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
