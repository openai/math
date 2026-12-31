module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TrigBox

/-!
# Bridge: leading meridian geometry

On the limiting ray with axial pitch c, angular time from the equator is
`lap c y` at latitude y (before a turning point). The radial function of the
bridge pencil is `ridge a y` where a = radial coordinate at y = 0. For
comparison, `arch` gives the unperturbed position of the arch at the same
latitude; the actual arch has two distinct arms there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith RealLinear TrigBox

open Real Set

def lap (c y : ℝ) : ℝ := arcsin (sin y / Real.sqrt (1 - c^2))

def lapRate (c y : ℝ) : ℝ := cos y / Real.sqrt (cos y ^ 2 - c^2)

def ridge (a y : ℝ) : ℝ := 0.5 + (a - 0.5) * cosh (lap 0.5 y)

def arch (y : ℝ) : ℝ := 0.08 - 0.075 * cosh (π/2 - lap 0.08 y) / cosh (π/2)

def rate (a y : ℝ) : ℝ := (a - 0.5) * sinh (lap 0.5 y) * lapRate 0.5 y

def archRate (y : ℝ) : ℝ :=
  0.075 * sinh (π/2 - lap 0.08 y) * lapRate 0.08 y / cosh (π/2)

lemma lap_neg (c y : ℝ) : lap c (-y) = -lap c y := by simp [lap, neg_div]

lemma lap_zero (c : ℝ) : lap c 0 = 0 := by simp [lap]

lemma ridge_zero (a : ℝ) : ridge a 0 = a := by
  rw [ridge, lap_zero, cosh_zero]
  karith

lemma ridge_neg (a y : ℝ) : ridge a (-y) = ridge a y := by
  simp only [ridge, lap_neg, cosh_neg]

lemma secant {f f' : ℝ → ℝ} {x y : ℝ} (h : x ≤ y)
    (d : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t) :
    ∃ t ∈ Icc x y, f y - f x = f' t * (y - x) := by
  rcases h.eq_or_lt with rfl|h
  · exact ⟨_,left_mem_Icc.mpr le_rfl,by simp⟩
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  exact ⟨t,Ioo_subset_Icc_self ht,(div_eq_iff (sub_pos.mpr h).ne').mp e.symm⟩

variable {a b c x y : ℝ}

section

variable (hc : c ∈ Icc (-0.501) 0.501) (hy : y ∈ Icc (-0.97) 0.97)
include hc hy

lemma lap_arg : -1 < sin y / Real.sqrt (1 - c^2) ∧ sin y / Real.sqrt (1 - c^2) < 1 := by
  trigbox [hc, hy]

lemma sin_lap : sin (lap c y) = sin y / Real.sqrt (1 - c^2) :=
  sin_arcsin (lap_arg hc hy).1.le (lap_arg hc hy).2.le

lemma lap_bounds : lap c y ∈ Icc (-1.27) 1.27 := by
  unfold lap
  trigbox [hc, hy]

lemma cos_lap :
    cos (lap c y) = Real.sqrt (cos y ^ 2 - c^2) / Real.sqrt (1 - c^2) := by
  have h : 0 < 1 - c^2 := by trigbox [hc]
  rw [lap, cos_arcsin, div_pow, Real.sq_sqrt h.le,
    ← Real.sqrt_div (by trigbox [hc,hy])]
  congr 1
  rw [one_sub_div h.ne']
  congr 1
  karith [sin_sq_add_cos_sq y]

lemma lap_deriv : HasDerivAt (lap c) (lapRate c y) y := by
  have h : Real.sqrt (1 - c^2) ≠ 0 := ne_of_gt (by trigbox [hc])
  have q := (hasDerivAt_arcsin (lap_arg hc hy).1.ne' (lap_arg hc hy).2.ne).comp y
    ((hasDerivAt_sin y).div_const _)
  apply q.congr_deriv
  unfold lapRate
  have e := cos_lap hc hy
  unfold lap at e
  rw [← cos_arcsin, e]
  field_simp

lemma lapRate_bounds : lapRate c y ∈ Icc 1 4 := by
  have nn : 0 < cos y := by trigbox [hy]
  unfold lapRate
  constructor
  · rw [le_div_iff₀ (by trigbox [hc,hy]), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨nn.le, sub_le_self _ (sq_nonneg _)⟩
  · trigbox [hc,hy]

lemma lap_strong (hx : x ∈ Icc (-0.97) 0.97) (h : x ≤ y) :
    y - x ≤ lap c y - lap c x := by
  obtain ⟨t,ht,e⟩ := secant h (f' := lapRate c) (fun t ht =>
    lap_deriv hc (Icc_subset_Icc hx.1 hy.2 ht))
  rw [e]
  exact le_mul_of_one_le_left (sub_nonneg.mpr h) (lapRate_bounds hc (by rlinear [hx,hy,ht])).1

end

lemma rate_deriv (a : ℝ) (hy : y ∈ Icc (-0.97) 0.97) :
    HasDerivAt (ridge a) (rate a y) y := by
  unfold rate
  rw [mul_assoc]
  exact ((lap_deriv (by rlinear) hy).cosh.const_mul _).const_add _

lemma arch_deriv (hy : y ∈ Icc (-0.97) 0.97) :
    HasDerivAt arch (archRate y) y := by
  have h := ((((lap_deriv (c := 0.08) (by rlinear) hy).const_sub (π/2)).cosh.const_mul
    0.075).div_const (cosh (π/2))).const_sub 0.08
  apply h.congr_deriv
  unfold archRate
  karith

lemma ridge_mono (h : a ≤ b) (y : ℝ) : ridge a y ≤ ridge b y :=
  add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (sub_le_sub h le_rfl) (cosh_pos _).le)

lemma ridge_bound (ha : a ≤ 0.5) (y : ℝ) : ridge a y ≤ a := by
  unfold ridge
  karith [ha * one_le_cosh (lap 0.5 y)]

/-- Uniform downward-crossing estimate even near the equator. -/
lemma ridge_arch_rate (ha : a ≤ 0.25) (hy : y ∈ Icc 0 0.97) :
    rate a y ≤ archRate y - 0.01 := by
  have h : y ∈ Icc (-0.97) 0.97 := by rlinear [hy]
  have p : (0.5:ℝ) ∈ Icc (-0.501) 0.501 := by rlinear
  have v := lap_strong p h (by rlinear) hy.1
  rw [lap_zero, sub_zero, sub_zero] at v
  have : rate a y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by rlinear [ha])
        (sinh_nonneg_iff.mpr (hy.1.trans v)))
      (zero_le_one.trans (lapRate_bounds p h).1)
  apply this.trans
  unfold archRate
  have p' : (0.08:ℝ) ∈ Icc (-0.501) 0.501 := by rlinear
  have s : lap 0.08 y ∈ Icc (-0.01) 1 := by unfold lap; trigbox [hy]
  trigbox [s, lapRate_bounds p' h]

lemma ridge_arch_floor (ha : a ∈ Icc 0.071 0.241) (hy : y ∈ Icc 0 0.38) :
    arch y + 0.001 ≤ ridge a y := by
  unfold arch ridge lap
  trigbox [ha,hy]

lemma ridge_arch_ceil (ha : a ∈ Icc 0.071 0.241) (hy : y ∈ Icc 0.93 0.97) :
    ridge a y ≤ arch y - 0.001 := by
  unfold arch ridge lap
  trigbox [ha,hy]

lemma ridge_arch_top (ha : a ∈ Icc 0.2399 0.2401)
    (hy : y ∈ Icc 0 0.918) : arch y + 0.0001 ≤ ridge a y := by
  unfold arch ridge lap
  trigbox [ha,hy]

lemma ridge_arch_bottom (ha : a ∈ Icc 0.071 0.073)
    (hy : y ∈ Icc 0.42 0.97) : ridge a y ≤ arch y - 0.001 := by
  unfold arch ridge lap
  trigbox [ha,hy]

/-! ## Wall comparison -/

def wallGap (v y : ℝ) :=
  0.116 * cosh (π/2-y) + v * sinh (π/2-y) - ridge 0.24 y

def wallGapRate (v y : ℝ) :=
  -0.116 * sinh (π/2-y) - v * cosh (π/2-y) - rate 0.24 y

lemma wallGap_deriv (v : ℝ) (hy : y ∈ Icc (-0.97) 0.97) :
    HasDerivAt (wallGap v) (wallGapRate v y) y := by
  have d := (hasDerivAt_id' y).const_sub (π/2)
  apply (((d.cosh.const_mul 0.116).add (d.sinh.const_mul v)).sub
    (rate_deriv 0.24 hy)).congr_deriv
  unfold wallGapRate
  karith

section

variable {v : ℝ} (hv : v ∈ Icc (-0.00011) 0.00011)
include hv

lemma wallGapRate_pos (hy : y ∈ Icc 0.54 0.97) : 0.06 ≤ wallGapRate v y := by
  unfold wallGapRate rate lap lapRate
  trigbox 4 [hv,hy]

lemma wallGap_strong (hx : 0.54 ≤ x) (hy : y ≤ 0.97) (h : x ≤ y) :
    0.06*(y-x) ≤ wallGap v y - wallGap v x := by
  obtain ⟨t,ht,e⟩ := secant h (f' := wallGapRate v)
    (fun t ht => wallGap_deriv v (by rlinear [ht,hx,hy]))
  rw [e]
  exact mul_le_mul_of_nonneg_right (wallGapRate_pos hv (by rlinear [ht,hx,hy]))
    (sub_nonneg.mpr h)

lemma wallGap_low (hy : y ∈ Icc 0.39 0.54) : wallGap v y ≤ -0.001 := by
  rcases le_total y 0.46 with h|h
  · have s : wallGap v 0.39 ≤ -0.005 := by unfold wallGap ridge lap; trigbox [hv]
    obtain ⟨t,ht,e⟩ := secant hy.1 (f' := wallGapRate v)
      (fun t ht => wallGap_deriv v (by rlinear [ht,h]))
    have ht' : t ∈ Icc 0.39 0.46 := ⟨ht.1,ht.2.trans h⟩
    have k : wallGapRate v t ≤ 0.04 := by
      unfold wallGapRate rate lap lapRate
      trigbox [hv,ht']
    karith [e,k*hy.1,s,h]
  · have s : wallGap v 0.54 ≤ -0.002 := by unfold wallGap ridge lap; trigbox [hv]
    obtain ⟨t,ht,e⟩ := secant hy.2 (f' := wallGapRate v)
      (fun t ht => wallGap_deriv v (by rlinear [ht,h]))
    have ht' : t ∈ Icc 0.46 0.54 := ⟨h.trans ht.1,ht.2⟩
    have k : 0 ≤ wallGapRate v t := by
      unfold wallGapRate rate lap lapRate
      trigbox [hv,ht']
    karith [e,k*hy.2,s]

end

/-! ## Leading envelope of bridge and first overlay -/

/-- First overlay: cross late enough to leave the bridge exposed through
low latitudes. -/
def first (p y : ℝ) :=
  let c := 0.5 + p^7
  c + (0.24 - c)*cosh (lap c y) +
    p^4 * sinh (lap c y - lap c 0.49)

lemma first_zero (y : ℝ) : first 0 y = ridge 0.24 y := by
  simp [first, ridge]

def peak (p y : ℝ) : ℝ := max (ridge 0.24 y) (first p y)

/-- Height for use in specifying screens. `q` is sine-latitude. -/
def rise (p q : ℝ) := peak p (arcsin (min (sin 0.96) |q|))

def firstRate (p y : ℝ) :=
  let c := 0.5 + p^7
  ((0.24-c)*sinh (lap c y) + p^4 * cosh (lap c y - lap c 0.49)) * lapRate c y

lemma first_deriv {p : ℝ} (hp : p ∈ Icc 0 0.001)
    (hy : y ∈ Icc (-0.97) 0.97) : HasDerivAt (first p) (firstRate p y) y := by
  have d := lap_deriv (c := 0.5 + p^7) (by trigbox [hp]) hy
  apply (((d.cosh.const_mul (0.24 - (0.5+p^7))).const_add (0.5+p^7)).add
      (((d.sub_const (lap (0.5+p^7) 0.49)).sinh).const_mul (p^4))).congr_deriv
  unfold firstRate
  dsimp
  karith

lemma lip_first_arcsin {p : ℝ} (hp : p ∈ Icc 0 0.001)
    (hx : x ∈ Icc 0 (sin 0.96)) (hy : y ∈ Icc 0 (sin 0.96)) :
    |first p (arcsin y) - first p (arcsin x)| ≤ 100 * |y - x| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y]
    exact this hy hx (le_of_not_ge h)
  obtain ⟨t,ht,u⟩ := secant (f := first p ∘ arcsin)
    (f' := fun t => firstRate p (arcsin t) * (1 / √(1 - t^2))) h (by
      intro t ht
      have tt := Icc_subset_Icc hx.1 hy.2 ht
      exact (first_deriv hp (by trigbox [tt])).comp t
        (hasDerivAt_arcsin (ne_of_gt (by trigbox [tt])) (ne_of_lt (by trigbox [tt]))))
  have tt := Icc_subset_Icc hx.1 hy.2 ht
  simp only [Function.comp] at u
  rw [u, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simp only [firstRate, lap, lapRate]
  trigbox [hp, tt]

lemma lip_rise {p : ℝ} (hp : p ∈ Icc 0 0.001) (x y : ℝ) :
    |rise p y - rise p x| ≤ 100 * |y-x| := by
  have h (z : ℝ) : min (sin 0.96) |z| ∈ Icc 0 (sin 0.96) :=
    ⟨le_min (by trigbox) (abs_nonneg z), min_le_left _ _⟩
  have l : |min (sin 0.96) |y| - min (sin 0.96) (abs x)| ≤ |y - x| :=
    (abs_min_sub_min_le_max ..).trans (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _)
      (abs_abs_sub_abs_le_abs_sub y x))
  unfold rise peak
  rw [← first_zero, ← first_zero]
  exact (abs_max_sub_max_le_max ..).trans ((max_le
      (lip_first_arcsin (p:=0) (by rlinear) (h x) (h y))
      (lip_first_arcsin hp (h x) (h y))).trans
      (mul_le_mul_of_nonneg_left l (by rlinear)))

lemma rise_bound {p : ℝ} (hp : p ∈ Icc 0 0.001) (x : ℝ) :
    rise p x ∈ Icc (-1) 1 := by
  have hx : min (sin 0.96) |x| ∈ Icc 0 (sin 0.96) :=
    ⟨le_min (by trigbox) (abs_nonneg _), min_le_left _ _⟩
  have b (p) (hp : p ∈ Icc (0:ℝ) 0.001) :
      first p (arcsin (min (sin 0.96) |x|)) ∈ Icc (-1) 1 := by
    simp only [first, lap]
    trigbox [hp, hx]
  rw [rise, peak, ← first_zero]
  exact ⟨(b p hp).1.trans (le_max_right ..), max_le (b 0 (by rlinear)).2 (b p hp).2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
