module

public import OAI.NumberTheory.BSD.C04.Box
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair

/-- The error parameter is small. -/
def Tiny (δ : ℚ) : Prop := 0 < (δ : ℝ) ∧ (δ : ℝ) < 1 / 100

/--
One of the two cone trials (parameters). The rational `r` approximates
the frequency across the band. `s` and `r*s` denote the scaling units for
vertical and horizontal widths respectively; both units are square.
`δ` approximates e / (r*s), the threshold in horizontal scaling units.
-/
structure Single (δ s : ℚ) where
  B : Box
  r : ℚ
  /-- Slope. -/
  l : ℝ
  /-- Threshold. -/
  e : ℝ
  small : Tiny δ
  s_pos : 0 < (s : ℝ)
  s_sq : IsSquare s
  r_pos : 0 < (r : ℝ)
  r_sq : IsSquare r
  band_min : (r : ℝ) ≤ (1 + δ) * B.band.lower
  band_max : B.band.upper ≤ (1 + (δ : ℝ)) * r
  slope : B.band.upper ≤ l
  thin : l * B.h ≤ (δ : ℝ) * (δ * r * s)
  e_min : (δ : ℝ) * r * s ≤ e
  e_max : e ≤ (1 + (δ : ℝ)) * (δ * r * s)

variable {δ s : ℚ}

/-- Relationship of boxes to use a crossing. -/
structure Cross (p : Nat.Primes) (lo hi : Single δ s) : Prop where
  band : hi.B.band = lo.B.band.shift (Real.log (p.val : ℝ))
  thick : hi.B.h = 2 * lo.B.h

/-- Common validity range in normalized diagonal coordinates of one edge. -/
def Fits (δ : ℚ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ (δ : ℝ) * (1 + δ)^2 * (a + b) < a * b

namespace Single
variable (x : Single δ s)

/-- Length normalization unit for a block with `n` edges. -/
def unit (n : ℕ) : ℝ :=
  x.B.m * ((δ : ℝ) * x.r * s^2)^n

/-- Vertical and horizontal scaling roots. -/
def dv : ℚ := x.s_sq.choose
def dh : ℚ := x.r_sq.choose * x.dv

theorem unit_pos (n : ℕ) : 0 < x.unit n := by
  have := x.small.1
  have := x.r_pos
  have := x.s_pos
  exact mul_pos x.B.m_pos (by positivity)

theorem dv_sq : x.dv ^ 2 = s := by
  rw [pow_two]
  exact x.s_sq.choose_spec.symm

theorem dh_sq : x.dh ^ 2 = x.r * s := by
  rw [dh, mul_pow, dv_sq, pow_two]
  exact congrArg (· * s) x.r_sq.choose_spec.symm

theorem l_pos : 0 < x.l := x.B.band.upper_pos.trans_le x.slope

theorem e_pos : 0 < x.e :=
  (mul_pos (mul_pos x.small.1 x.r_pos) x.s_pos).trans_le x.e_min

end Single

theorem Fits.symm {a b : ℝ} (h : Fits δ a b) : Fits δ b a := by
  unfold Fits at *
  rw [add_comm b a, mul_comm b a]
  exact ⟨h.2.1, h.1, h.2.2⟩

theorem Fits.mono {a b a' b' : ℝ} (h : Fits δ a b)
    (ha : a ≤ a') (hb : b ≤ b') : Fits δ a' b' := by
  have step {a b a' : ℝ} (h : Fits δ a b) (ha : a ≤ a') : Fits δ a' b := by
    rcases h with ⟨hu, hv, hi⟩
    refine ⟨hu.trans_le ha, hv, ?_⟩
    generalize (δ : ℝ) * (1 + δ)^2 = c at *
    have : c < b := by cash only [hi, hu, hv]
    cash only [this, ha, hi]
  exact (step (step h ha).symm hb).symm

theorem Tiny.fits (h : Tiny δ) {a b : ℝ}
    (ha : 3 * (δ : ℝ) ≤ a) (hb : 3 * (δ : ℝ) ≤ b) : Fits δ a b := by
  apply Fits.mono _ ha hb
  have : (1 + (δ : ℝ))^2 < 3 / 2 := by cash unfold [Tiny]
  have hd := h.1
  refine ⟨by positivity, by positivity, ?_⟩
  calc
    _ < (δ : ℝ) * (3 / 2) * (3 * δ + 3 * δ) := by gcongr
    _ = _ := by ring

theorem Tiny.fits_default (h : Tiny δ) : Fits δ (1 / 2) (1 / 2) :=
  h.fits (by cash unfold [Tiny]) (by cash unfold [Tiny])

theorem Single.e_lt (x : Single δ s) {a b : ℝ} (h : Fits δ a b) :
    let A := x.B.band.lower * ((s : ℝ) * a)
    let C := (x.r : ℝ) * s * b
    x.e < A * C / (A + C) := by
  dsimp only
  rcases h with ⟨ha, hb, hi⟩
  have hd := x.small.1
  have hr := x.r_pos
  have hs := x.s_pos
  let v := x.B.band.lower
  have hv : 0 < v := x.B.band.lower_pos
  have hv' := x.B.band.lower_pos
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ ((1 + (δ : ℝ)) * (δ * x.r * s)) *
          (((1 + (δ : ℝ)) * v) * (s * a) + ((1 + (δ : ℝ)) * v) * s * b) := by
      have h1 : x.B.band.lower ≤ (1 + (δ : ℝ)) * v := by
        change v ≤ _
        cash only [hv, hd]
      have h2 := x.band_min
      have h3 := x.e_max
      gcongr
    _ = ((δ : ℝ) * (1 + δ)^2 * (a + b)) * (v * x.r * s^2) := by ring
    _ < (a * b) * (v * x.r * s^2) := by gcongr
    _ = _ := by dsimp [v]; ring

end OAI.NumberTheory.BSD.C06.Pair
