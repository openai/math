module
public import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.Cone.Geometry

/-!
## Making small equal-mass sectors

Continuation of `OAI.NumberTheory.Beal.Angle`. Establish the equalities by solving for
the three endpoint pairs separately by continuity. Keep all three near 0.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Angle
open Cone

private def sin (u : ℝ) := u / Real.sqrt (1+u^2)

private lemma abs_error (u : ℝ) : |sin u - u| ≤ |u|^3 := by
  let s := Real.sqrt (1+u^2)
  change |u/s - u| ≤ _
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have hsq : s^2 = 1 + u^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by linarith
  rw [div_sub' hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  calc |u - s*u| = |u| * (s-1) := by
        rw [abs_sub_comm, show s*u - u = u * (s-1) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hs)]
    _ ≤ |u| * u^2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ ≤ |u| ^ 3 * s := by
        rw [← sq_abs u, ← pow_succ']
        exact le_mul_of_one_le_right (by positivity) hs

variable {η R : ℝ}

private lemma interval
    (he : 0 < η) (hR : R = (1+η)*(η^2/100)) (hR' : R ≤ η/24)
    (c : ℝ) (hc : |c| ≤ η/8) :
    ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have err (u : ℝ) (hu : |u| ≤ η/6) : |sin u - u| ≤ (η/6)^3 :=
    (abs_error u).trans (pow_le_pow_left₀ (abs_nonneg _) hu 3)
  let f (r : ℝ) := (sin (c+r) - sin (c-r))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  have high : η^2/100 < f R := by
    have h₁ := err (c+R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    have h₂ := err (c-R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    unfold f
    linarith [abs_le.mp h₁, abs_le.mp h₂, pow_pos he 3]
  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ :=
    intermediate_value_Ioo hR0.le cont.continuousOn ⟨low, high⟩
  refine ⟨⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c, by simpa using hr',
    (Sector.mass_eq _).trans hm⟩

private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R)
    (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R)
    (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)] -- both sides
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith

theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) :
    ∃ g : Angle, g.η = η := by
  obtain ⟨R,hReq⟩ := @exists_eq ℝ ((1+η)*(η^2/100))
  have hR0 : 0 < R := by rw [hReq]; positivity
  have hR' : R ≤ η^2/50 := by
    rw [hReq]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg η)]
  have hR : R ≤ η/24 := by linarith [mul_le_mul_of_nonneg_left he' he.le]
  obtain ⟨l, l₁, l₂, lm⟩ := interval he hReq hR (-η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨r, r₁, r₂, rm⟩ := interval he hReq hR (η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨m, m₁, m₂, mm⟩ := interval he hReq hR 0 (by rw [abs_zero]; positivity)
  exact ⟨{
    η := η
    pos := he
    small := he'
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := m
    wide := ⟨-R,R,by linarith⟩

    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := by simp only [Sector.le_iff]; constructor <;> linarith
    wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp; linarith
    wide_lt_right := by dsimp; linarith
    mass_left := lm
    mass_right := rm
    mass_mid := mm
    mass_wide_le := by
      rw [Sector.mass_eq, ← hReq]
      simp only [neg_sq, neg_div]
      have : R / Real.sqrt (1 + R^2) ≤ R :=
        div_le_self hR0.le (Real.one_le_sqrt.mpr (by nlinarith))
      linarith
    mean_lo := by dsimp; linarith
    mean_hi := by dsimp; linarith
    radii_wide := fun hx hy hz =>
      share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2
  }, rfl⟩

/-- Choose an angle with specified parameter. -/
def of (η : ℝ) (he : 0 < η) (he' : η ≤ 1/10) : Angle :=
  (exists_angle he he').choose

@[simp] theorem of_eta (he : 0 < η) (he' : η ≤ 1/10) : (of η he he').η = η :=
  (exists_angle he he').choose_spec

instance : Nonempty Angle := ⟨of (1/10) (by norm_num) le_rfl⟩

end OAI.NumberTheory.Beal.Angle
