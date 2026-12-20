module

public import OAI.NumberTheory.BSD.C06.Pair.Param
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Trial selection for paired modules

Select two trials with common vertical scale from individual bandwise guarantees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair

/-- Forecast of a trial at fixed error parameter: all parameters except scale
and threshold. Thickness still to be multiplied by the scale. -/
structure Forecast (δ : ℚ) where
  band : Band
  r : ℚ
  h : ℝ
  small : Tiny δ
  r_pos : 0 < (r : ℝ)
  r_sq : IsSquare r
  band_min : (r : ℝ) ≤ (1 + δ) * band.lower
  band_max : band.upper ≤ (1 + (δ : ℝ)) * r
  h_pos : 0 < h
  thin : 2 * h ≤ (δ : ℝ)^2

structure Scale where
  s : ℚ
  pos : 0 < (s : ℝ)
  sq : IsSquare s

def Scale.one : Scale := ⟨1, by norm_num, IsSquare.one⟩

namespace Forecast
variable {δ : ℚ} (f : Forecast δ) (σ : Scale)

def B : Box := ⟨f.band, f.h * σ.s, mul_pos f.h_pos σ.pos⟩
def l : ℝ := 2 * f.r
def start : ℝ := (δ : ℝ) * f.r * σ.s
def stop : ℝ := (1 + (δ : ℝ)) * f.start σ
def step : ℝ := (δ : ℝ) * f.start σ

theorem start_pos : 0 < f.start σ :=
  mul_pos (mul_pos f.small.1 f.r_pos) σ.pos

theorem step_pos : 0 < f.step σ := mul_pos f.small.1 (f.start_pos σ)

theorem stop_sub : f.stop σ - f.step σ = f.start σ := by
  rw [stop, step]
  ring

theorem start_lt : f.start σ < f.stop σ := by
  rw [← f.stop_sub σ]
  exact sub_lt_self _ (f.step_pos σ)

theorem slope : f.band.upper ≤ f.l := by
  calc
    _ ≤ (1 + (δ : ℝ)) * f.r := f.band_max
    _ ≤ _ := mul_le_mul_of_nonneg_right (by cash only [f.small.2]) f.r_pos.le

def trial (e : ℝ) (he : e ∈ Set.Icc (f.start σ) (f.stop σ)) : Single δ σ.s where
  B := f.B σ
  r := f.r
  l := f.l
  e := e
  small := f.small
  s_pos := σ.pos
  s_sq := σ.sq
  r_pos := f.r_pos
  r_sq := f.r_sq
  band_min := f.band_min
  band_max := f.band_max
  slope := f.slope
  thin := by
    calc
      _ = (2 * f.h) * ((f.r : ℝ) * σ.s) := by simp only [B, l]; ring
      _ ≤ (δ : ℝ)^2 * ((f.r : ℝ) * σ.s) :=
        mul_le_mul_of_nonneg_right f.thin (mul_pos f.r_pos σ.pos).le
      _ = _ := by ring
  e_min := he.1
  e_max := he.2

def last : Single δ σ.s :=
  f.trial σ (f.stop σ) ⟨(f.start_lt σ).le, le_rfl⟩

end Forecast

private theorem exists_sq_rat {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ q : ℚ, IsSquare q ∧ a < q ∧ (q : ℝ) < b := by
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt ha hb)
  refine ⟨t * t, ⟨t, rfl⟩, ?_⟩
  push_cast
  have tpos := (Real.sqrt_nonneg a).trans_lt ht
  constructor
  · rw [← Real.mul_self_sqrt ha]
    gcongr
  · rw [← Real.mul_self_sqrt (ha.trans hb.le)]
    gcongr

theorem Scale.exists_small {ε : ℝ} (hε : 0 < ε) : ∃ σ : Scale, (σ.s : ℝ) < ε := by
  obtain ⟨q, hq, hp, he⟩ := exists_sq_rat le_rfl hε
  exact ⟨⟨q, hp, hq⟩, he⟩

private theorem exists_forecasts {δ : ℚ} (h : Tiny δ) (p : Nat.Primes) :
    ∃ lo hi : Forecast δ, hi.band = lo.band.shift (Real.log (p.val : ℝ)) ∧
      hi.h = 2 * lo.h := by
  have hd := h.1
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  obtain ⟨r, rs, rlo, rhi⟩ := exists_sq_rat hp.le
    (show (p.val : ℝ) < (1 + δ) * p.val by cash)
  let b : Band := {
    lo := 0
    hi := Real.log (1 + δ)
    lt := Real.log_pos (by cash)
    short := by
      have hi := Real.log_le_sub_one_of_pos (show 0 < 1 + (δ : ℝ) by positivity)
      cash only [hi, h.2] }
  have blo : b.lower = 1 := Real.exp_zero
  have bhi : b.upper = 1 + δ := Real.exp_log (by positivity)
  let c := b.shift (Real.log (p.val : ℝ))
  have clo : c.lower = p.val := by rw [Band.shift_lower, Real.exp_log hp, blo, one_mul]
  have chi : c.upper = (1 + δ) * p.val := by rw [Band.shift_upper, Real.exp_log hp, bhi]

  let lo : Forecast δ := {
    band := b
    r := 1
    h := (δ : ℝ)^2 / 4
    small := h
    r_pos := by norm_num
    r_sq := IsSquare.one
    band_min := by rw [blo]; push_cast; cash only [hd]
    band_max := by simp [bhi]
    h_pos := by positivity
    thin := by nlinarith only [sq_nonneg (δ : ℝ)] }
  let hi : Forecast δ := {
    band := c
    r := r
    h := 2 * ((δ : ℝ)^2 / 4)
    small := h
    r_pos := hp.trans rlo
    r_sq := rs
    band_min := by rw [clo]; exact rhi.le
    band_max := by rw [chi]; exact mul_le_mul_of_nonneg_left rlo.le (by positivity)
    h_pos := by positivity
    thin := le_of_eq (by ring) }
  exact ⟨lo, hi, rfl, rfl⟩

/-- Paired trials with a common scale from single-forecast existence at all
sufficiently small scales. -/
theorem exists_cross {δ : ℚ} (h : Tiny δ) (p : Nat.Primes)
    (P : ∀ {s}, Single δ s → Prop)
    (H : ∀ f : Forecast δ, ∃ t : ℝ, 0 < t ∧ ∀ σ : Scale, (σ.s : ℝ) < t →
      ∃ e he, P (f.trial σ e he)) :
    ∃ (s : ℚ) (lo hi : Single δ s), Cross p lo hi ∧ P lo ∧ P hi := by
  obtain ⟨a, b, hb, hh⟩ := exists_forecasts h p
  obtain ⟨t, tpos, ha⟩ := H a
  obtain ⟨u, upos, hc⟩ := H b
  obtain ⟨σ, hs⟩ := Scale.exists_small (lt_min tpos upos)
  obtain ⟨d, hd, hd'⟩ := ha σ (lt_min_iff.mp hs).1
  obtain ⟨e, he, he'⟩ := hc σ (lt_min_iff.mp hs).2
  refine ⟨σ.s, a.trial σ d hd, b.trial σ e he, ⟨hb, ?_⟩, hd', he'⟩
  change b.h * σ.s = 2 * (a.h * σ.s)
  rw [hh, mul_assoc]

end OAI.NumberTheory.BSD.C06.Pair
