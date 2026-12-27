module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.FieldTheory.IsSepClosed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Eval

/-!
# One-dimensional shtuka in formal series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent


open PowerSeries

def digit (p : Nat.Primes) (m : ℕ) : ℕ := (p : ℕ)^m

lemma digit_large (p : Nat.Primes) {m : ℕ} (hm : 0 < m) : 1 < digit p m :=
  one_lt_pow₀ p.2.one_lt hm.ne'

variable {F G : Type*} [Field F] [Field G]

lemma map_cc (σ : F →+* G) (f : F⟦X⟧) : constantCoeff (map σ f) = σ (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff]

lemma map_deriv (σ : F →+* G) (f : F⟦X⟧) :
    map σ (derivative f) = derivative (map σ f) := by
  ext n
  rw [coeff_map, coeff_derivative, coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]

def tab (t : F) : F⟦X⟧ := X - C t

lemma tab_cc (t : F) : constantCoeff (tab t) = -t := by simp [tab]

lemma map_tab (σ : F →+* G) (t : F) : map σ (tab t) = tab (σ t) := by simp [tab]

lemma coeff_tab_step (n : ℕ) (t : F) (f : F⟦X⟧) :
    coeff (n+1) (tab t * f) = coeff n f - t * coeff (n+1) f := by
  rw [tab, sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul]

lemma unit_of_cc {f : F⟦X⟧} (h : constantCoeff f ≠ 0) : IsUnit f :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

lemma exists_div {f : F⟦X⟧} (h : constantCoeff f ≠ 0) (g : F⟦X⟧) : ∃ x, g = x * f := by
  obtain ⟨u, e⟩ := (unit_of_cc h).exists_right_inv
  exact ⟨g * u, by rw [mul_assoc, mul_comm u, e, mul_one]⟩

variable (p : Nat.Primes) (m : ℕ) [CharP F p] [CharP G p]

def tau : F →+* F :=
  letI : Fact (p : ℕ).Prime := ⟨p.2⟩
  iterateFrobenius F p m

lemma tau_apply (x : F) : tau p m x = x ^ digit p m := rfl

/-- Coefficientwise q-Frobenius for q = p^m. -/
def wind : F⟦X⟧ →+* F⟦X⟧ := map (tau p m)

lemma coeff_wind (f : F⟦X⟧) (n : ℕ) :
    coeff n (wind p m f) = (coeff n f)^digit p m :=
  coeff_map (tau p m) n f

lemma cc_wind (f : F⟦X⟧) : constantCoeff (wind p m f) = (constantCoeff f)^digit p m := by
  rw [← coeff_zero_eq_constantCoeff, coeff_wind]

lemma wind_map (f : F⟦X⟧) (σ : F →+* G) : wind p m (map σ f) = map σ (wind p m f) := by
  ext n
  rw [coeff_wind, coeff_map, coeff_map, coeff_wind, map_pow]

lemma wind_zero (f : F⟦X⟧) : wind p 0 f = f := by
  ext n; rw [coeff_wind, digit, pow_zero, pow_one]

lemma wind_twice (f : F⟦X⟧) (n : ℕ) : wind p m (wind p n f) = wind p (n+m) f := by
  ext k; rw [coeff_wind, coeff_wind, coeff_wind, ← pow_mul]; simp [digit, pow_add]

/-- Unit series solving a Lang equation. -/
structure Spool (t : F) where
  f : F⟦X⟧
  cc : constantCoeff f ≠ 0
  rule : wind p m f = tab t * f

lemma spool_exists [IsSepClosed F] (hm : 0 < m) {t : F} (ht : t ≠ 0) :
    Nonempty (Spool p m t) := by
  have hq := digit_large p hm
  have h0 : (digit p m : F) = 0 := by
    rw [digit, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hm.ne']
  have : NeZero ((digit p m - 1 : ℕ) : F) := ⟨by
    rw [Nat.cast_sub hq.le, h0]
    simp⟩
  obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq (-t) (digit p m - 1)
  choose s hs using fun x => IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    1 t (-x) h0 hq ht
  let a : ℕ → F := Nat.rec b (fun _ x => s x)
  have cc : constantCoeff (mk a) = b := by
    rw [← coeff_zero_eq_constantCoeff, coeff_mk]
    rfl
  refine ⟨⟨mk a, ?_, ?_⟩⟩
  · rw [cc]
    intro hn
    rw [hn, zero_pow (by omega)] at hb
    exact neg_ne_zero.mpr ht hb.symm
  ext n
  rw [coeff_wind]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, tab_cc, cc, ← hb, ← pow_succ,
      Nat.sub_add_cancel hq.le]
  | succ n =>
    rw [coeff_tab_step, coeff_mk, coeff_mk, eq_sub_iff_add_eq, ← sub_eq_zero]
    have := hs (a n)
    rwa [one_mul, ← sub_eq_add_neg] at this

namespace Spool

variable {p m} {t : F} (S : Spool p m t)

lemma unit : IsUnit S.f := unit_of_cc S.cc

lemma step (n : ℕ) :
    coeff (n+1) S.f ^ digit p m = coeff n S.f - t * coeff (n+1) S.f := by
  rw [← coeff_wind, S.rule, coeff_tab_step]

/-- Translation ratio. -/
def ticket (σ : F →+* F) : F⟦X⟧ := (exists_div S.cc (map σ S.f)).choose

lemma ticket_spec (σ : F →+* F) : map σ S.f = S.ticket σ * S.f :=
  (exists_div S.cc (map σ S.f)).choose_spec

lemma ticket_cc (σ : F →+* F) : constantCoeff (S.ticket σ) ≠ 0 := by
  have := congrArg constantCoeff (S.ticket_spec σ)
  intro hn
  rw [map_cc, map_mul, hn, zero_mul, _root_.map_eq_zero] at this
  exact S.cc this

lemma ticket_fixed {σ : F →+* F} (h : σ t = t) :
    wind p m (S.ticket σ) = S.ticket σ := by
  apply (S.unit.map (wind p m)).mul_right_cancel
  rw [← map_mul, ← S.ticket_spec, wind_map, S.rule, map_mul, map_tab, h, S.ticket_spec]
  ring

lemma ticket_digit {σ : F →+* F} (h : σ t = t) (n : ℕ) :
    (coeff n (S.ticket σ)) ^ digit p m = coeff n (S.ticket σ) := by
  rw [← coeff_wind, S.ticket_fixed h]

lemma ticket_product {σ θ : F →+* F} (h : θ t = t)
    (hσ : ∀ x : F, x ^ digit p m = x → σ x = x) :
    S.ticket (σ.comp θ) = S.ticket σ * S.ticket θ := by
  have hfix : map σ (S.ticket θ) = S.ticket θ := by
    ext; rw [coeff_map]; exact hσ _ (S.ticket_digit h _)
  apply S.unit.mul_right_cancel
  rw [← S.ticket_spec, map_comp, RingHom.comp_apply, S.ticket_spec, map_mul, hfix, S.ticket_spec]
  ring

def image (φ : F →+* G) : Spool p m (φ t) where
  f := map φ S.f
  cc := by simp [map_cc, S.cc]
  rule := by rw [wind_map, S.rule, map_mul, map_tab]

lemma ticket_image {φ : F →+* G} {σ : F →+* F} {θ : G →+* G}
    (h : θ.comp φ = φ.comp σ) :
    (S.image φ).ticket θ = map φ (S.ticket σ) := by
  apply (S.image φ).unit.mul_right_cancel
  rw [← ticket_spec]
  change map θ (map φ S.f) = map φ (S.ticket σ) * map φ S.f
  rw [← map_mul, ← ticket_spec]
  ext
  simp only [coeff_map]
  exact DFunLike.congr_fun h _

/-- If the ticket is trivial, negative-power Artin–Schreier data have
solutions fixed by this automorphism. Key logarithmic derivative computation. -/
lemma lang_solution {σ : F →+* F} (ht : t ≠ 0) (h : S.ticket σ = 1) (n : ℕ) :
    ∃ y, y ^ digit p m - y = (t⁻¹) ^ (n+1) ∧ σ y = y := by
  obtain ⟨g, hg⟩ := exists_div S.cc (-(derivative S.f))
  have hf : map σ S.f = S.f := by rw [ticket_spec, h, one_mul]
  have hgfix : map σ g = g := by
    have := congrArg (map σ) hg
    rw [map_mul, map_neg, map_deriv, hf, hg] at this
    exact S.unit.mul_right_cancel this.symm
  have dt : derivative (tab t) = 1 := by simp [tab]
  have key : tab t * (wind p m g - g) = -1 := by
    have h1 : wind p m g * wind p m S.f = -(derivative (wind p m S.f)) := by
      rw [← map_mul, ← hg, map_neg]
      exact congrArg Neg.neg (map_deriv _ _)
    rw [S.rule, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dt,
      neg_eq_iff_eq_neg.mp hg] at h1
    apply S.unit.mul_right_cancel
    rw [mul_sub, sub_mul, mul_comm (tab t), mul_assoc, h1]
    ring
  refine ⟨coeff n g, ?_, by rw [← coeff_map, hgfix]⟩
  rw [← coeff_wind, ← map_sub]
  induction n with
  | zero =>
    apply mul_left_cancel₀ ht
    have := congrArg constantCoeff key
    rw [coeff_zero_eq_constantCoeff, pow_one, mul_inv_cancel₀ ht]
    simpa [tab_cc] using this
  | succ n ih =>
    have := congrArg (coeff (n+1)) key
    rw [coeff_tab_step, ih, map_neg, coeff_one, _root_.ite_eq_right (by omega), neg_zero] at this
    apply mul_left_cancel₀ ht
    rw [← sub_eq_zero.mp this, pow_succ' _ (n+1), ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- Decreasing the residue degree. -/
def down {n : ℕ} (c : ℕ) (e : m = n*c) : Spool p n t where
  f := ∏ i ∈ Finset.range c, wind p (n*i) S.f
  cc := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => by
      rw [cc_wind]; exact pow_ne_zero _ S.cc
  rule := by
    rw [map_prod]
    simp_rw [wind_twice, ← Nat.mul_succ]
    apply S.unit.mul_right_cancel
    calc
      _ = ∏ i ∈ Finset.range (c+1), wind p (n*i) S.f := by
        rw [Finset.prod_range_succ', mul_zero, wind_zero]
      _ = _ := by
        rw [Finset.prod_range_succ, ← e, S.rule]; ring

lemma ticket_down {n : ℕ} (c : ℕ) (e : m = n*c) (σ : F →+* F) :
    (S.down c e).ticket σ = ∏ i ∈ Finset.range c, wind p (n*i) (S.ticket σ) := by
  apply (S.down c e).unit.mul_right_cancel
  rw [← ticket_spec]
  dsimp only [down]
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_mul, ← S.ticket_spec, wind_map]

end Spool

section
variable {p m} {K : Type*} [NormedField K] {x y t : K} {f g : PowerSeries K}

def Start (f : K⟦X⟧) (d : ℕ) := (∀ i < d, coeff i f = 0) ∧ coeff d f ≠ 0

lemma start_some (hf : f ≠ 0) : ∃ d, Start f d := by
  classical
  have h : ∃ i, coeff i f ≠ 0 := by
    by_contra! hn
    apply hf
    ext; simp [hn]
  exact ⟨Nat.find h, fun i hi => not_not.mp (Nat.find_min h hi), Nat.find_spec h⟩

lemma read_close [IsUltrametricDist K] (hf : Readout t f x) (hg : Readout t g y)
    (ht : t ≠ 0) {n : ℕ} (h : ∀ i ≤ n, coeff i f = coeff i g) :
    ‖x - y‖ < ‖t‖^n := by
  obtain ⟨z, hz, e, _⟩ := (hf.sub hg).low (n := n+1)
    (fun i hi => by rw [map_sub, h i (by omega), sub_self])
  rw [e, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) hz).trans_lt
    (pow_lt_pow_right_of_lt_one₀ (by positivity) hf.disk (by omega))

lemma read_const_close (hf : Readout t f x) : ‖x - constantCoeff f‖ < 1 := by
  obtain ⟨_, _, rfl, h⟩ := hf.low (n := 0) (by simp)
  simpa [coeff_zero_eq_constantCoeff] using h

lemma norm_one_of_digit (hm : 0 < m) (hx : x ^ digit p m = x) (hne : x ≠ 0) :
    ‖x‖ = 1 := by
  have h : ‖x‖ ^ digit p m = ‖x‖^1 := by rw [pow_one, ← norm_pow, hx]
  rcases lt_trichotomy ‖x‖ 1 with hlt|heq|hgt
  · exact (pow_lt_pow_right_of_lt_one₀ (by positivity) hlt (digit_large p hm)).ne h |>.elim
  · exact heq
  · exact (pow_lt_pow_right₀ hgt (digit_large p hm)).ne h.symm |>.elim

lemma norm_le_of_digit (hm : 0 < m) (hx : x ^ digit p m = x) : ‖x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (norm_one_of_digit hm hx h).le

variable [CharP K p]

lemma fixed_digits (h : wind p m f = f) (n : ℕ) : (coeff n f) ^ digit p m = coeff n f := by
  rw [← coeff_wind, h]

lemma light_fixed (hm : 0 < m) (h : wind p m f = f) : Light f :=
  fun _ => norm_le_of_digit hm (fixed_digits h _)

variable [IsUltrametricDist K]

lemma start_norm (hm : 0 < m) (h : wind p m f = f) {d : ℕ} (hd : Start f d)
    (hr : Readout t f x) : ‖x‖ = ‖t‖^d :=
  hr.leading hd.1 (norm_one_of_digit hm (fixed_digits h _) hd.2)

lemma read_unit (hm : 0 < m) (h : wind p m f = f) (hr : Readout t f x) :
    ‖x‖ = 1 ↔ constantCoeff f ≠ 0 := by
  constructor
  · intro hx hn
    have hlt := read_const_close hr
    rw [hn, sub_zero] at hlt
    exact hlt.ne hx
  · intro hn
    simpa using start_norm hm h (d := 0)
      ⟨by simp, by simpa [coeff_zero_eq_constantCoeff]⟩ hr

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
