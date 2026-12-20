module

public import OAI.NumberTheory.BSD.C07.Separator.Tune
import OAI.NumberTheory.RankCircuits.Cash

/-!
# A scalar separating signal

The phase enters via a single coordinate `x` extracted by weighting rates.
With dial tuning as in Tune and sufficiently large `m`, there is a positive
level interval of uniform width: throughout the box the signal is above
this interval at positive-margin phases and below it at negative-margin
phases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Separator
open Trial

def alpha : ℝ := 20401/10000

/-- Dial ratio. -/
def zeta (d : Dial) (t : ℝ) : ℝ := d.s / (Real.sqrt (Real.exp t) * d.r)

/-- Frequency/phase coefficient of the signal. -/
def coeff (d : Dial) (t x : ℝ) : ℝ :=
  alpha * (1 + zeta d t ^ 2) + zeta d t * x / 20000

/-- Weighted rate. -/
def signal (d : Dial) (e t u x : ℝ) : ℝ :=
  max (e - d.ell * u) 0 * coeff d t x / (64*d.c)

/-- Left endpoint of the separating level interval. -/
def base (d : Dial) (e : ℝ) : ℝ := e * alpha / (64*d.c)

/-- Width of the separating level interval. -/
def gap (m : ℝ) : ℝ := 1 / (K*m^2)

variable {m : ℝ} {B : Box} {d : Dial} {e t u x : ℝ}

lemma zeta_pos (d : Dial) (t : ℝ) : 0 < zeta d t := by
  have := d.r_pos
  have := d.s_pos
  unfold zeta; positivity

lemma zeta_sq (d : Dial) (t : ℝ) :
    zeta d t ^ 2 * (Real.exp t * d.a) = d.c := by
  have : (Real.exp t * d.a) ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' d.a_pos.ne'
  rw [zeta, div_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le,
    ← d.a_eq, ← d.c_eq, div_mul_cancel₀ _ this]

lemma coeff_pos (d : Dial) (t : ℝ) (hx : -1 ≤ x) : 0 < coeff d t x := by
  cash [zeta_pos d t, sq_nonneg (1 - zeta d t)] unfold [coeff, alpha]

@[fun_prop] lemma coeff_continuous {X : Type*} [TopologicalSpace X] (d : Dial)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y ↦ coeff d (f y) (g y)) := by
  have := d.r_pos
  unfold coeff zeta
  fun_prop (disch := intro y; positivity)

lemma base_pos (d : Dial) (he : 0 < e) : 0 < base d e := by
  have := d.c_pos
  unfold base alpha; positivity

lemma gap_pos (hm : 10 ≤ m) : 0 < gap m := by cash [K_pos] unfold [gap]

namespace Tuned

lemma zeta_bounds (H : Tuned m B d) (ht : t ∈ B.band.Ioo) :
    1/4 ≤ m * zeta d t ∧ m * zeta d t ≤ 2 := by
  have hp := B.band.lower_pos
  have hl : B.band.lower ≤ Real.exp t := Real.exp_le_exp.mpr ht.1.le
  have hu : Real.exp t ≤ 4 * B.band.lower :=
    (Real.exp_le_exp.mpr ht.2.le).trans (upper_le_four _)
  have h1 : Real.exp t * d.a ≤ 8 * (m^2 * d.c) := by cash [H.a.2, H.c.1, d.a_pos]
  have h2 : m^2 * d.c ≤ 2 * (Real.exp t * d.a) := by cash [H.a.1, H.c.2, d.a_pos]
  rw [← zeta_sq d t] at h1 h2
  have hs : 1/8 ≤ (m * zeta d t)^2 ∧ (m * zeta d t)^2 ≤ 2 := by
    constructor <;> cash only [h1, h2, mul_pos (Real.exp_pos t) d.a_pos]
  have hw : 0 < m * zeta d t := by cash only [H.ten, zeta_pos d t]
  constructor <;> cash only [hs, hw]

/-- Positive margin phases are above the level interval. -/
lemma signal_high (H : Tuned m B d) (he : low m B ≤ e)
    (ht : t ∈ B.band.Ioo) (hu : u ≤ B.h) (hx : 100000000 ≤ m * x) :
    base d e + gap m < signal d e t u x := by
  have hc : m^2 * alpha + 1000 ≤ m^2 * coeff d t x := by
    have : 25000000 ≤ m^2 * zeta d t * x := by cash only [hx, (H.zeta_bounds ht).1]
    cash only [this] unfold [coeff, alpha]
  have hp := H.low_pos.trans_le he
  have hm : 100 ≤ m^2 := by cash only [H.ten]
  let y := max (e - d.ell * u) 0
  have hy : m^2 * e - 5 * e ≤ m^2 * y := by
    have : d.ell * u ≤ 5 * B.band.lower * B.h := by cash only [hu, B.pos, H.ell_pos, H.ell.2]
    cash only [this, he, le_max_left (e - d.ell * u) (0 : ℝ)] unfold [low]
  have hy' : e / 2 ≤ y := by cash -zeta only [hp, hm, hy]
  have h : m^2 * (e * alpha) + 400 * e ≤ m^2 * (y * coeff d t x) := by
    cash -zeta only [hp, hy, hy', hc] unfold [alpha]
  have g : d.c ≤ 2 * K * e := by cash only [he, K_pos, H.c.2] unfold [low]
  change e * alpha / (64*d.c) + 1 / (K*m^2) < y * coeff d t x / (64*d.c)
  rw [add_comm, ← lt_sub_iff_add_lt, ← sub_div,
    div_lt_div_iff₀ (by cash only [K_pos, hm]) (by cash only [d.c_pos])]
  cash -zeta only [g, h, hp, K_pos]

/-- Negative margin phases are below the level interval. -/
lemma signal_low (H : Tuned m B d) (he : 0 < e)
    (ht : t ∈ B.band.Ioo) (hu : 0 ≤ u) (hx : m * x ≤ -100000000) :
    signal d e t u x < base d e := by
  have hz := zeta_pos d t
  have hc : coeff d t x < alpha := by
    have : alpha * zeta d t + x / 20000 < 0 := by
      cash only [hx, H.ten, (H.zeta_bounds ht).2] unfold [alpha]
    cash only [this, hz] unfold [coeff]
  rw [signal, base, div_lt_div_iff_of_pos_right (by cash only [d.c_pos])]
  cash only [hc, he, hu, H.ell_pos] unfold [alpha]

end Tuned
end OAI.NumberTheory.BSD.C07.Separator
