module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Level
public import Mathlib.Analysis.MeanInequalitiesPow


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

/-- Exponent of a growth level. -/
@[ext] structure Power where
  val : ℝ
  pos : 0 < val
  le : val ≤ 1

def linear : Power := ⟨1, one_pos, le_rfl⟩

@[simp] lemma linear_val : linear.val = 1 := rfl

/-- Sublinear exponent, for the colimit over growth levels. -/
abbrev Slow := {ρ : Power // ρ.val < 1}

def half : Slow := ⟨⟨1/2, by norm_num, by norm_num⟩, show (1:ℝ)/2 < 1 by norm_num⟩

lemma half_val : half.val.val = 1/2 := rfl

/-- Growth rate (log radius) at depth `x`. Reciprocal convention
at negative depths as in `Speed.atDepth`. -/
def geo (ρ : Power) (s : Speed) (x : ℝ) : ℝ :=
  s * (max x 0)^ρ.val - (s : ℝ)⁻¹ * (max (-x) 0)^ρ.val

lemma geo_pos (ρ : Power) (s : Speed) {x : ℝ} (hx : 0 ≤ x) :
    geo ρ s x = s * x^ρ.val := by
  rw [geo, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), Real.zero_rpow ρ.pos.ne',
    mul_zero, sub_zero]

lemma geo_linear (s : Speed) {x : ℝ} (hx : 0 ≤ x) :
    geo linear s x = s * x := by rw [geo_pos _ _ hx, linear_val, Real.rpow_one]

lemma geo_half (s : Speed) : geo half s = s.atDepth := by
  have h (x : ℝ) : √(max x 0) = √x := by
    rcases le_total x 0 with hx|hx
    · rw [max_eq_right hx, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hx]
    · rw [max_eq_left hx]
  funext x
  rw [geo, half_val, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, h, h]
  rfl

lemma geo_mono (ρ : Power) {s t : Speed} (h : s ≤ t) (x : ℝ) :
    geo ρ s x ≤ geo ρ t x :=
  sub_le_sub (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (le_max_right ..) _))
    (mul_le_mul_of_nonneg_right (inv_anti₀ s.pos h) (Real.rpow_nonneg (le_max_right ..) _))

variable {ρ σ : Power}

lemma absorb (h : ρ.val < σ.val) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ D, ∀ x : ℝ, 0 ≤ x → a * x^ρ.val ≤ b * x^σ.val + D := by
  let T := (a/b)^((σ.val - ρ.val)⁻¹)
  have t : 0 < T := by unfold T; positivity
  refine ⟨a * T^ρ.val, fun x hx => ?_⟩
  rcases le_total x T with h'|h'
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h' ρ.pos.le) ha.le).trans
      (le_add_of_nonneg_left (by positivity))
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hdom : a ≤ b * x^(σ.val - ρ.val) := by
      rw [← div_le_iff₀' hb, ← Real.rpow_inv_rpow
        (div_pos ha hb).le (sub_pos.mpr h).ne']
      exact Real.rpow_le_rpow t.le h' (sub_pos.mpr h).le
    refine (mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hx ρ.val)).trans ?_
    rw [mul_assoc, ← Real.rpow_add (t.trans_le h'), sub_add_cancel]

lemma geo_race (h : ρ.val < σ.val) (s t : Speed) :
    ∃ D, ∀ x, 0 ≤ x → geo ρ s x ≤ geo σ t x + D := by
  obtain ⟨D,H⟩ := absorb h s.pos t.pos
  refine ⟨D, fun x hx => ?_⟩
  rw [geo_pos _ _ hx, geo_pos _ _ hx]; exact H x hx

variable {l : Label} {s t : Speed}

/-- Strict admissibility at nonnegative depths: propagation delay has slack
in the chosen gauges; for linear powers the input speed respects the budget. -/
def Fits (ρ : Power) (s t : Speed) (l : Label) : Prop :=
  s * Real.exp (-l.a * ρ.val) < (t:ℝ) ∧ (ρ.val = 1 → s * l.K < 1)

lemma fits_half :
    Fits half s t l ↔ s * Real.exp (-l.a / 2) < (t:ℝ) := by
  simp [Fits, half_val, ← div_eq_mul_inv]

lemma fits_linear :
    Fits linear s t l ↔ s * Real.exp (-l.a) < (t:ℝ) ∧ s * l.K < 1 := by
  simp [Fits]

lemma fits_self :
    Fits ρ s s l ↔ 0 < l.a ∧ (ρ.val = 1 → s * l.K < 1) := by
  simp only [Fits, mul_lt_iff_lt_one_right s.pos, Real.exp_lt_one_iff,
    neg_mul, neg_neg_iff_pos, mul_pos_iff_of_pos_right ρ.pos]

-- A lossless version at linear speed.
lemma linear_price {s t : ℝ} (hs : 0 < s) (hg : s * Real.exp (-l.a) < t)
    (hk : s * l.K < 1) :
    ∃ c > 0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      s*x + l.phi x y - t*y ≤ -c * (x+y) := by
  rw [← lt_div_iff₀ l.pos] at hk
  let r := Real.exp (-l.a)
  have rp : 0 < r := Real.exp_pos _
  let c := min ((t - s*r)/(r+1)) (1/l.K - s)
  have cp : 0 < c := lt_min
    (div_pos (sub_pos.mpr hg) (by positivity : 0 < r+1)) (sub_pos.mpr hk)
  have c₁ : (s+c)*r ≤ t-c := by
    have : c * (r+1) ≤ t - s*r := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
    linarith only [this]
  have c₂ : s+c ≤ 1/l.K := le_sub_iff_add_le'.mp (min_le_right ..)
  refine ⟨c,cp,fun x y _ hy => ?_⟩
  rw [Label.phi, l.s_of_nonneg hy]
  change s*x + -(max (x-r*y) 0 / l.K) - _ ≤ _
  have h := (mul_le_mul_of_nonneg_left (le_max_left (x-r*y) 0) (add_pos hs cp).le).trans
    (mul_le_mul_of_nonneg_right c₂ (le_max_right ..))
  rw [one_div_mul_eq_div] at h
  linarith only [h, mul_le_mul_of_nonneg_right c₁ hy]

/-! Sublinear estimates. Write `P(x)=(x₊)^ρ`. -/

private def posPow (ρ : Power) (x : ℝ) := (max x 0)^ρ.val

private lemma posPow_nonneg (ρ : Power) (x : ℝ) : 0 ≤ posPow ρ x :=
  Real.rpow_nonneg (le_max_right ..) _

private lemma posPow_zero (ρ : Power) {x : ℝ} (hx : x ≤ 0) : posPow ρ x = 0 := by
  rw [posPow, max_eq_right hx, Real.zero_rpow ρ.pos.ne']

private lemma absPow (ρ : Power) (x : ℝ) :
    |x|^ρ.val = posPow ρ x + posPow ρ (-x) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, posPow_zero ρ (neg_nonpos.mpr h), add_zero,
      posPow, max_eq_left h]
  · rw [abs_of_nonpos h, posPow_zero ρ h, zero_add,
      posPow, max_eq_left (neg_nonneg.mpr h)]

private lemma posPow_triangle (ρ : Power) {x y z : ℝ} (h : x ≤ y+z) :
    posPow ρ x ≤ posPow ρ y + posPow ρ z := by
  refine le_trans ?_ (Real.rpow_add_le_add_rpow (le_max_right y 0)
    (le_max_right z 0) ρ.pos.le ρ.le)
  exact Real.rpow_le_rpow (le_max_right ..) (max_le
    (h.trans (add_le_add (le_max_left ..) (le_max_left ..)))
    (add_nonneg (le_max_right ..) (le_max_right ..))) ρ.pos.le

private lemma posPow_mul (ρ : Power) (a x : ℝ) :
    posPow ρ (Real.exp a * x) = Real.exp (a * ρ.val) * posPow ρ x := by
  have sx : max (Real.exp a * x) 0 = Real.exp a * max x 0 := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos a).le, mul_zero]
  rw [posPow, sx, Real.mul_rpow (Real.exp_pos _).le (le_max_right ..), ← Real.exp_mul]
  rfl

private lemma in_price (ρ : Power) {c : ℝ} (cp : 0 < c)
    (hc : ((s:ℝ)+c)*Real.exp (-l.a*ρ.val) ≤ t-c) (x y : ℝ) :
    ((s:ℝ)+c) * posPow ρ x ≤
      ((s:ℝ)+c) * posPow ρ (x - l.s y) + (t-c) * posPow ρ y := by
  have e : posPow ρ (l.s y) = Real.exp (-l.a*ρ.val) * posPow ρ y := by
    rcases le_total 0 y with h|h
    · rw [l.s_of_nonneg h, posPow_mul]
    · rw [l.s_of_nonpos h, posPow_mul, posPow_zero _ h, mul_zero, mul_zero]
  refine (mul_le_mul_of_nonneg_left (posPow_triangle ρ
    (sub_add_cancel x (l.s y)).symm.le) (add_pos s.pos cp).le).trans ?_
  rw [mul_add, e, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (posPow_nonneg ..))

private lemma out_price (ρ : Power) {c : ℝ} (cp : 0 < c)
    (hc : (t:ℝ)⁻¹+c ≤ ((s:ℝ)⁻¹-c)*Real.exp (-l.b*ρ.val)) (x y : ℝ) :
    ((t:ℝ)⁻¹+c) * posPow ρ (-y) ≤
      ((s:ℝ)⁻¹-c) * (posPow ρ (x - l.s y) + posPow ρ (-x)) := by
  have h : 0 ≤ (s:ℝ)⁻¹ - c :=
    nonneg_of_mul_nonneg_left ((add_pos (inv_pos.mpr t.pos) cp).le.trans hc) (Real.exp_pos _)
  refine (mul_le_mul_of_nonneg_right hc (posPow_nonneg ..)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h
  rcases le_total 0 y with hy|hy
  · rw [posPow_zero _ (neg_nonpos.mpr hy), mul_zero]
    exact add_nonneg (posPow_nonneg ..) (posPow_nonneg ..)
  rw [← posPow_mul, mul_neg, ← l.s_of_nonpos hy]
  apply posPow_triangle; linarith only

private lemma shield {b : ℝ} (hρ : ρ.val < 1) (l : Label) (hb : 0 < b) :
    ∃ D, ∀ x y, l.phi x y + b * posPow ρ (x-l.s y) ≤ D := by
  obtain ⟨D,H⟩ := absorb (σ := linear) hρ hb (one_div_pos.mpr l.pos)
  refine ⟨D, fun x y => ?_⟩
  specialize H (max (x-l.s y) 0) (le_max_right ..)
  rw [linear_val, Real.rpow_one, one_div_mul_eq_div] at H
  rw [Label.phi, neg_add_le_iff_le_add]
  exact H

/-- Credit estimate: strictness gains simultaneous decay in
input and output depths. -/
lemma Fits.price (h : Fits ρ s t l) :
    ∃ c > 0, ∃ D : ℝ, ∀ x y, 0 ≤ x → 0 ≤ y →
      geo ρ s x + l.phi x y - geo ρ t y ≤ D - c * (|x|^ρ.val + |y|^ρ.val) := by
  rcases ρ.le.eq_or_lt with hp|hp
  · obtain rfl : ρ = linear := Power.ext hp
    obtain ⟨ha,hk⟩ := fits_linear.mp h
    obtain ⟨c,hc,H⟩ := linear_price s.pos ha hk
    refine ⟨c,hc,0,fun x y hx hy => ?_⟩
    rw [geo_linear _ hx, geo_linear _ hy, linear_val, Real.rpow_one, Real.rpow_one,
      abs_of_nonneg hx, abs_of_nonneg hy, zero_sub, ← neg_mul]
    exact H x y hx hy
  set R := Real.exp (-l.a * ρ.val)
  have rp := Real.exp_pos (-l.a * ρ.val)
  let c := ((t:ℝ)-s*R)/(R+1)
  have den : 0 < R+1 := add_pos rp one_pos
  have cp : 0 < c := div_pos (sub_pos.mpr h.1) den
  have hc : ((s:ℝ)+c)*R ≤ t-c := by
    have : c*(R+1) = (t:ℝ)-s*R := div_mul_cancel₀ _ den.ne'
    linarith only [this]
  obtain ⟨D,H⟩ := shield hp l (add_pos s.pos cp)
  refine ⟨c,cp,D,fun x y hx hy => ?_⟩
  rw [geo_pos _ _ hx, geo_pos _ _ hy, abs_of_nonneg hx, abs_of_nonneg hy]
  have u := in_price ρ cp (l := l) hc x y
  rw [posPow, max_eq_left hx, show posPow ρ y = y^ρ.val by rw [posPow,max_eq_left hy]] at u
  linarith only [u,H x y]

/-- With signed depths too, some output speed gives
decay. -/
lemma race_signed (β : Slow) (l : Label) (s : Speed) :
    ∃ (t : Speed), ∃ c > 0, ∃ D : ℝ, ∀ x y,
      geo β s x + l.phi x y - geo β t y ≤
        D - c * (|x|^β.val.val + |y|^β.val.val) := by
  let rb := Real.exp (-l.b * β.val.val)
  have rp : 0 < rb := Real.exp_pos _
  let c := ((s:ℝ)⁻¹ * rb)/(2+rb)
  have cp : 0 < c := div_pos (mul_pos (inv_pos.mpr s.pos) rp) (by positivity)
  have ce : c*(2+rb) = (s:ℝ)⁻¹ * rb := div_mul_cancel₀ _ (by positivity)
  let T := ((s:ℝ)+c)*Real.exp (-l.a * β.val.val) + c
  let t : Speed := ⟨max T c⁻¹, (inv_pos.mpr cp).trans_le (le_max_right ..)⟩
  have a : ((s:ℝ)+c)*Real.exp (-l.a * β.val.val) ≤ t-c :=
    le_sub_iff_add_le.mpr (le_max_left T _)
  have b : (t:ℝ)⁻¹+c ≤ ((s:ℝ)⁻¹-c)*rb := by
    have : (t:ℝ)⁻¹ ≤ c := by
      simpa using inv_anti₀ (inv_pos.mpr cp) (show c⁻¹ ≤ (t:ℝ) from le_max_right ..)
    linarith only [this,ce]
  obtain ⟨D,H⟩ := shield β.property l (add_pos s.pos (inv_pos.mpr s.pos))
  refine ⟨t,c,cp,D,fun x y => ?_⟩
  have g (s : Speed) (x : ℝ) : geo β s x = s * posPow β x - (s:ℝ)⁻¹ * posPow β (-x) := rfl
  rw [g,g,absPow,absPow]
  linarith only [in_price β cp a x y, out_price β cp (l := l) b x y,H x y]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
