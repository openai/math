module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.SpanAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Wall
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Stock.Etch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Flywheel

/-!
# Paying the pixel price at Echo intensity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Real _root_.Filter Pixel

section

variable [Burst] {K : Type} [Group K] [TopologicalSpace K]

open scoped Classical in
/-- Aim for `exp (-intensity p e)` error. -/
def intensity (p : ℕ) (e : Seam K) :=
  if Burst.high = true ∧ ∀ z, e z ≤ Real.log p then
    max ((p : ℝ)^2) ((p : ℝ)^10 / (Real.log p)^2)
  else (p : ℝ)^2

variable {p : ℕ} {e : Seam K}

lemma intensity_lo : (p : ℝ)^2 ≤ intensity p e := by
  unfold intensity
  split <;> simp

lemma intensity_nonneg : 0 ≤ intensity p e := (sq_nonneg _).trans intensity_lo

lemma intensity_hi (hp : 1 ≤ (p : ℝ)) (hl : 1 ≤ Real.log p) :
    |intensity p e| ≤ (p : ℝ)^10 := by
  rw [abs_of_nonneg intensity_nonneg]
  have h := pow_le_pow_right₀ hp (by decide : 2 ≤ 10)
  unfold intensity
  split
  · exact max_le h (div_le_self (by positivity) (one_le_pow₀ hl))
  · exact h

lemma intensity_uv (h : Burst.high = true) (b : ∀ z, e z ≤ Real.log p) :
    Real.exp (-intensity p e) ≤ Radar.ultraviolet p := by
  unfold intensity Radar.ultraviolet
  rw [ite_eq_left ⟨h, b⟩]
  exact exp_le_exp.mpr (neg_le_neg (le_max_right ..))

/-- Cost fits within sticker payment at chosen intensity. -/
lemma intensity_bill {C : ℝ}
    (hc : 1 ≤ C) (hp : C ≤ p) (hl : C ≤ Real.log p)
    (z : TimeGroup K) (height : e z ≤ (p : ℝ)^2) :
    C * intensity p e * e z ≤ (p : ℝ)^cost := by
  have c : 0 < C := by linarith
  have l := c.trans_le hl
  have base : C * (p : ℝ)^2 * e z ≤ (p : ℝ)^cost := calc
    _ ≤ C * (p : ℝ)^2 * p^2 := by gcongr
    _ ≤ p * (p : ℝ)^2 * p^2 := by gcongr
    _ = (p : ℝ)^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ (hc.trans hp) le_cost
  unfold intensity
  split
  · next h =>
      rcases max_choice ((p : ℝ)^2) ((p : ℝ)^10 / (Real.log p)^2) with q | q'
      · rw [q]; exact base
      rw [q', cost, ite_eq_left h.1]
      calc
        _ ≤ C * ((p : ℝ)^10 / (Real.log p)^2) * Real.log p := by
          gcongr
          exact h.2 _
        _ ≤ Real.log p * ((p : ℝ)^10 / (Real.log p)^2) * Real.log p := by gcongr
        _ = _ := by field_simp
  · exact base

end

lemma gain_sq : ∀ᶠ p : ℕ in atTop, gain (10*p) ≤ (p : ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1000] with p hp
  have h : (1000 : ℝ) ≤ p := by exact_mod_cast hp
  have h' : √(10 * (p : ℝ)) ≤ p / 10 := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  unfold gain
  push_cast
  calc
    _ ≤ 10 * (p : ℝ) * (p / 10) := by gcongr
    _ = _ := by ring

variable [Burst]

lemma sticker_width (S : Finset (Place ℚ)) (p : ℕ) :
    Pin.width (sticker S p) = S.card * (p : ℝ)^cost :=
  Rudder.fares_width _

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} {l m : LieQuotient K}

omit [Burst] in
private lemma discount (R : Rates K) [R.Valid] (m : LieQuotient K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 100 ≤ T → Cheap R m T (C*T) := by
  obtain ⟨C, h⟩ := (Pin.finite_range (vessel R m (exp 2) 1 1)).bddAbove
  refine ⟨max 1 (C * 10), le_max_left .., fun T t H hH x =>
    (vessel_scale R _ _ hH (by linarith) x).trans (mul_le_mul_of_nonneg_right ?_ hH)⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact (mul_le_mul_of_nonneg_right (h (Set.mem_range_self x)) (by norm_num)).trans
    (le_max_right ..)

variable [Fintype J]

/-- Uniformly over all short seams rendered at this Lie level, once
a Pixel fit is available, the sticker suffices for the wall
payment and we get a packet at the Pixel price. -/
lemma packet (rate : Rated r l) (m : LieQuotient K) :
    ∀ᶠ p : ℕ in atTop, ∀ {e : Seam K} {c A P},
      e.Sash (c-0.06) (c+0.06) ((p : ℝ)^2) → Print e P →
      Fits m A (intensity p e) P (fun ij : J × J => fun z => r.X z ij.1 ij.2) →
      ∃ comb, r.Reads p e comb ∧
        comb.r = scrip r.R m A (intensity p e) (sticker r.S p) := by
  let := rate.valid
  obtain ⟨C, hc, cheap⟩ := discount r.R m
  filter_upwards [gain_sq, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)]
    with p sq hp hl e c A P sash pr f
  let Y := sticker r.S p
  let s := f.stock none
  have yy : 0 ≤ Y := Rudder.fares_nonneg (by positivity)
  have pays : s.Pays r.R false Y := by
    refine wall_pays r.R f (fun ij => rate.letter ij.1 ij.2) pr
      ⟨c, fun z hz => (sash.span_center z hz.ne').trans (by norm_num)⟩
      (cheap _ f.high) yy ?_
    intro x
    by_cases h : x.rational ∈ r.S
    · right
      have v : Y x = (p : ℝ)^cost := (Rudder.fares_apply ..).trans (ite_eq_left h)
      intro z
      rw [v]
      exact intensity_bill hc hp hl z (sash.le _)
    · left
      exact rate.taxed _ h
  let comb := (s.echo r.R false Y).toComb
  have lim {v} (h : exp (- intensity p e) ≤ v) :
      comb.loss ≤ v ∧ ∀ i j, comb.Sampled (fun z => r.X z i j) (v / 2) := by
    refine ⟨(s.echo_loss ..).trans h, fun i j t z hz =>
      (s.echo_sampled _ _ _ (i, j) _ _ hz).trans
        (div_le_div_of_nonneg_right h (by norm_num))⟩
  have dv : exp (- intensity p e) ≤ Radar.delta p :=
    exp_le_exp.mpr (neg_le_neg (sq.trans intensity_lo))
  exact ⟨comb, ⟨s.ok pays, pr.eqn, rfl, rfl, (lim dv).1, (lim dv).2,
    fun h b => lim (intensity_uv h b)⟩, rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
