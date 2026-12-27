module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Comets

/-!
# Normalization and parity

By the flurry convention, parity projection of coefficients does
not affect the Eisenstein series. The lack of absolute convergence in weights one
and two costs nothing special. This is used to write normalized
series with real coefficients while keeping raw symbol formulas.

`ruche`: canonical coefficient of a high A-form.
`amp`: corresponding parity-projected row amplitude.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open scoped Real
open Complex (I)

def factor (D t : ℕ) : ℂ :=
  (D : ℂ)^t * (t+1).factorial / (2*π*I)^(t+2)

lemma factor_bar (D t : ℕ) : conj (factor D t) = (-1)^(t+2) * factor D t := by
  simp only [factor, map_div₀, map_pow, map_mul, map_natCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, inv_neg, ← inv_pow, neg_pow]
  ring

lemma factor_ne (D t : ℕ) [NeZero D] : factor D t ≠ 0 := by
  simp [factor, Real.pi_ne_zero, Nat.factorial_ne_zero, NeZero.ne]

variable {D : ℕ} [NeZero D] {m : ℕ} {c c' : Tile D → ℚ} {z : ℂ}

/-- With mean-zero chart Fourier coefficients. -/
lemma ice_flurry_glint (hm : 0 < m) (hc : c 0 = 0) (M : Label D) (hz : 0 < z.im) :
    HasFlurry (comet m (glint M c) z) (ice m (glint M c) z) :=
  ice_flurry hm (glint_sum_zero hc M) hz


lemma ice_glint_zero (hm : 0 < m) (M : Label D) (hz : 0 < z.im) :
    ice m (glint M 0) z = 0 :=
  (ice_flurry_glint (c := 0) hm rfl M hz).unique
    (HasFlurry.zero.congr fun v => by simp [comet])

lemma ice_glint_add (hm : 0 < m) (hc : c 0 = 0) (hc' : c' 0 = 0)
    (M : Label D) (hz : 0 < z.im) :
    ice m (glint M (c+c')) z = ice m (glint M c) z + ice m (glint M c') z := by
  have hh : (c+c') 0 = 0 := by simp [hc,hc']
  refine (ice_flurry_glint hm hh M hz).unique
    (((ice_flurry_glint hm hc M hz).add (ice_flurry_glint hm hc' M hz)).congr fun v => ?_)
  simp [comet, add_div]

lemma ice_glint_smul (hm : 0 < m) (hc : c 0 = 0) (q : ℚ)
    (M : Label D) (hz : 0 < z.im) :
    ice m (glint M (q • c)) z = q • ice m (glint M c) z := by
  have hh : (q • c) 0 = 0 := by simp [hc]
  rw [Rat.smul_def]
  refine (ice_flurry_glint hm hh M hz).unique
    (((ice_flurry_glint hm hc M hz).smul (q : ℂ)).congr fun v => ?_)
  simp [comet, Rat.smul_def, mul_div_assoc]


lemma HasFlurry.evenize {G : Type} [AddCommGroup G]
    {f : G → ℂ} {x} (h : HasFlurry f x) :
    HasFlurry (fun v => (f v + f (-v))/2) x := by
  have hc := h.comp (AddEquiv.neg G)
  have h' : HasFlurry (fun v => f (-v)) x := hc
  simpa only [smul_eq_mul, ← div_eq_inv_mul, add_self_div_two]
    using ((h.add h').smul (2⁻¹ : ℂ))

lemma ice_flurry_even (hm : 0 < m) (hc : c 0 = 0)
    (M : Label D) (hz : 0 < z.im) :
    HasFlurry (comet m (glint M (polarize m c)) z) (ice m (glint M c) z) := by
  refine (ice_flurry_glint hm hc M hz).evenize.congr fun v => ?_
  have e : vz (-v) z = -vz v z := by simp [vz]; ring
  rw [comet, comet, comet, map_neg, e, glint_polarize]
  simp only [div_eq_mul_inv, ← inv_pow, inv_neg]
  rw [neg_pow ((vz v z)⁻¹)]
  ring

lemma ice_polarize (hm : 0 < m) (hc : c 0 = 0)
    (M : Label D) (hz : 0 < z.im) :
    ice m (glint M (polarize m c)) z = ice m (glint M c) z :=
  (ice_flurry_glint hm (by simp [polarize_def,hc]) M hz).unique (ice_flurry_even hm hc M hz)


lemma glint_bar_polarize (M : Label D) (m : ℕ) (c : Tile D → ℚ) (v) :
    conj (glint M (polarize m c) v) = (-1)^m * glint M (polarize m c) v := by
  rw [glint_bar, glint_polarize, glint_polarize, neg_neg, ← mul_div_assoc, mul_add,
      ← mul_assoc _ ((-1 : ℂ)^m), ← mul_pow]
  simp [add_comm]

/-- Normalized high series. -/
def ruche (t : ℕ) (c : Tile D → ℚ) (M : Label D) (z : ℂ) : ℂ :=
  factor D t * ice (t+2) (glint M c) z

/-- Real amplitude for row kernel. -/
def amp (t : ℕ) (c : Tile D → ℚ) (M : Label D) (v : Tile D) : ℂ :=
  factor D t * glint M (polarize (t+2) c) v

lemma amp_real (t) (c : Tile D → ℚ) (M : Label D) (v) :
    conj (amp t c M v) = amp t c M v := by
  rw [amp, map_mul, factor_bar, glint_bar_polarize, mul_mul_mul_comm, ← mul_pow]
  simp

lemma amp_sum (t) (hc : c 0 = 0) (M : Label D) : ∑ v, amp t c M v = 0 := by
  simp [amp, ← Finset.mul_sum, glint_sum, polarize_def, hc]


lemma amp_cov (t) (c : Tile D → ℚ) (M : Label D) (g : Step D) (v) :
    amp t c (M * incl D g) (display (incl D g) v) = amp t c M v := by
  simp [amp, glint_cov]

lemma ruche_flurry (t) (hc : c 0 = 0) (M : Label D) (hz : 0 < z.im) :
    HasFlurry (comet (t+2) (amp t c M) z) (ruche t c M z) := by
  refine ((ice_flurry_even (m := t+2) (by omega) hc M hz).smul (factor D t)).congr fun v => ?_
  simp [comet, amp, mul_div_assoc]

lemma ruche_eq (t) (hc : c 0 = 0) (M : Label D) (hz : 0 < z.im) :
    ruche t c M z = ice (t+2) (amp t c M) z :=
  (ruche_flurry t hc M hz).unique (ice_flurry (by omega) (amp_sum _ hc M) hz)

lemma ruche_analytic (t) (hc : c 0 = 0) (M : Label D) (hz : 0 < z.im) :
    AnalyticAt ℂ (ruche t c M) z :=
  analyticAt_const.mul (ice_analytic (by omega) (glint_sum_zero hc M) hz)


lemma ruche_zero (t) (M : Label D) (hz : 0 < z.im) :
    ruche t 0 M z = 0 := by rw [ruche, ice_glint_zero (by omega) _ hz, mul_zero]

lemma ruche_add (t) (hc : c 0 = 0) (hc' : c' 0 = 0) (M : Label D) (hz : 0 < z.im) :
    ruche t (c+c') M z = ruche t c M z + ruche t c' M z := by
  rw [ruche, ice_glint_add (by omega) hc hc' M hz, mul_add]
  rfl

lemma ruche_smul (t) (hc : c 0 = 0) (q : ℚ) (M : Label D) (hz : 0 < z.im) :
    ruche t (q • c) M z = q • ruche t c M z := by
  rw [ruche, ice_glint_smul (by omega) hc q M hz, ruche]
  simp [Rat.smul_def, mul_left_comm]

variable {h R : Tile D}

/-- Rescale the edge-symbol formula by a rational. -/
lemma ruche_burr {t} (o : Off h R) {M : Label D} (hz : 0 < z.im)
    {a : ℂ} (ha : HasFlurry (crystal t h R M z) a) :
    ruche t (burr (t+1) h R) M z =
      (D^t * (t+1).factorial : ℚ) • (a / (2*π*I)^(t+2)) := by
  have e : ice (t+2) (glint M (burr (t+1) h R)) z = a := by
    rw [funext (crystal_glint t h R M z)] at ha
    exact (ice_flurry_glint (by omega) (burr_zero o _) M hz).unique ha
  rw [ruche, e, factor, Rat.smul_def]
  push_cast
  ring

lemma wintry_flurry (o : Off h R) (M : Label D) (hz : 0 < z.im) :
    HasFlurry (wintry h R M z) (ice 1 (glint M (flake h R)) z) := by
  rw [wintry_eq]
  exact ice_flurry_glint (by omega) (flake_leaf o).zero M hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
