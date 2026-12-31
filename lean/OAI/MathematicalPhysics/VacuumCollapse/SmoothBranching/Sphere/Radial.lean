module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shot
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Radial momentum changes

The covector parameter is `z > 0`, energy
`e = energy q z = (z²/2 - q)/z` as in CLK S1 (`q = -V/2`).
Here are some common changes of variables for spherical calculations.

* `integral_band`: a compact energy band away from turns. Using
  **positive** energies as labels, one branch has (signed) parameter
  `z₊(e) = e + √(e²+2q)`, and the other
  `z₋(e) = e - √(e²+2q)`; i.e. the second branch uses `|z₋|` with energy
  **negative** when `q > 0` (`z₋ < 0`). It contributes zero at `q = 0`.
* `integral_turn`: for `q < 0`, change to the regular signed turn parameter
  `d = z-e`, so `z = d + √(d²-2q)`, `e = √(d²-2q)`. No band needed.
* `integral_reverse`: at `q > 0`, `z → 2q/z` on radial chart reversal.

These integrals are for arbitrary test functions on `z > 0`. We also give
algebraic relations and differential formulas. In particular, when `q < 0`,
`plus (-q)` is the turn map, with the same formulas as `plus q`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped FastInstances

open scoped RealArith

def disc (q e : ℝ) : ℝ := √(e^2 + 2*q)

def plus (q e : ℝ) : ℝ := e + disc q e

def minus (q e : ℝ) : ℝ := e - disc q e

variable {q e z : ℝ}

lemma energy_mul (q : ℝ) (hz : z ≠ 0) : energy q z * z = z^2 / 2 - q :=
  div_mul_cancel₀ _ hz

lemma energy_eq_iff (hz : z ≠ 0) :
    energy q z = e ↔ z^2 / 2 - q = e * z :=
  div_eq_iff hz

lemma energy_neg (q z : ℝ) : energy q (-z) = -energy q z := by
  rw [energy, energy, neg_sq, div_neg]

lemma energy_sq (q : ℝ) (hz : z ≠ 0) :
    (energy q z)^2 + 2*q = (z - energy q z)^2 := by
  rarith [energy_mul q hz]

lemma energy_sub_neg (q : ℝ) (hz : z ≠ 0) :
    z - energy q z = energy (-q) z := by
  symm
  rw [energy_eq_iff hz]
  rarith [energy_mul q hz]

lemma disc_sq (h : 0 ≤ e^2 + 2*q) : disc q e ^ 2 = e^2 + 2*q :=
  Real.sq_sqrt h

lemma disc_pos (h : 0 < e^2 + 2*q) : 0 < disc q e :=
  Real.sqrt_pos.2 h

lemma disc_nonneg (q e : ℝ) : 0 ≤ disc q e :=
  Real.sqrt_nonneg _

lemma disc_neg (q e : ℝ) : disc q (-e) = disc q e := by rw [disc, neg_sq]; rfl

lemma plus_neg (q e : ℝ) : plus q (-e) = -minus q e := by
  rw [plus, disc_neg, minus]; rarith

lemma minus_neg (q e : ℝ) : minus q (-e) = -plus q e := by
  rw [minus, disc_neg, plus]; rarith

lemma plus_mul_minus (h : 0 ≤ e^2 + 2*q) :
    plus q e * minus q e = -2*q := by
  unfold plus minus
  rarith [disc_sq h]

lemma plus_pos (q : ℝ) (he : 0 < e) : 0 < plus q e :=
  add_pos_of_pos_of_nonneg he (disc_nonneg _ _)

lemma abs_lt_disc (hq : 0 < q) (e : ℝ) : |e| < disc q e := by
  have hd : 0 < e^2 + 2*q := by rarith [sq_nonneg e, hq]
  apply lt_of_pow_lt_pow_left₀ 2 (disc_nonneg q e)
  rw [sq_abs, disc_sq hd.le]
  rarith [hq]

lemma plus_pos_of_pos (hq : 0 < q) (e : ℝ) : 0 < plus q e := by
  unfold plus
  rarith [(abs_lt.mp (abs_lt_disc hq e)).1]

lemma minus_neg_of_pos (hq : 0 < q) (e : ℝ) : minus q e < 0 :=
  sub_neg_of_lt (abs_lt.mp (abs_lt_disc hq e)).2

lemma minus_pos (hq : q < 0) (he : 0 < e) : 0 < minus q e := by
  by_cases h : 0 ≤ e^2 + 2*q
  · have hz : 0 < plus q e * minus q e := by rw [plus_mul_minus h]; rarith [hq]
    exact pos_of_mul_pos_right hz (plus_pos q he).le
  rw [minus, disc, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), sub_zero]
  exact he

lemma minus_zero (he : 0 ≤ e) : minus 0 e = 0 := by
  rw [minus, disc, mul_zero, add_zero, Real.sqrt_sq he, sub_self]

lemma minus_ne (hq : q ≠ 0) (he : 0 < e) : minus q e ≠ 0 :=
  hq.lt_or_gt.elim (fun h => (minus_pos h he).ne') (fun h => (minus_neg_of_pos h e).ne)

lemma minus_eq (he : 0 < e) (h : 0 ≤ e^2 + 2*q) :
    minus q e = -2*q / plus q e := by
  rw [eq_div_iff (plus_pos q he).ne', mul_comm, plus_mul_minus h]

lemma abs_minus_lt (he : 0 < e) (h : 0 < e^2 + 2*q) :
    |minus q e| < plus q e := by
  unfold minus plus
  rw [abs_lt]
  exact ⟨by rarith [he], by rarith [disc_pos h]⟩

lemma energy_plus' (hz : plus q e ≠ 0) (h : 0 ≤ e^2 + 2*q) :
    energy q (plus q e) = e := by
  rw [energy_eq_iff hz, plus]
  rarith [disc_sq h]

lemma energy_minus' (hz : minus q e ≠ 0) (h : 0 ≤ e^2 + 2*q) :
    energy q (minus q e) = e := by
  rw [energy_eq_iff hz, minus]
  rarith [disc_sq h]

lemma energy_plus (he : 0 < e) (h : 0 ≤ e^2 + 2*q) :
    energy q (plus q e) = e :=
  energy_plus' (plus_pos q he).ne' h

lemma energy_minus (hq : q ≠ 0) (he : 0 < e) (h : 0 ≤ e^2 + 2*q) :
    energy q (minus q e) = e :=
  energy_minus' (minus_ne hq he) h

lemma abs_energy_abs_minus (hq : q ≠ 0) (he : 0 < e) (h : 0 ≤ e^2 + 2*q) :
    |energy q (|minus q e|)| = e := by
  rcases abs_choice (minus q e) with hh|hh
  · rw [hh, energy_minus hq he h, abs_of_pos he]
  · rw [hh, energy_neg, abs_neg, energy_minus hq he h, abs_of_pos he]

lemma disc_energy (q : ℝ) (hz : z ≠ 0) :
    disc q (energy q z) = |z - energy q z| := by
  rw [disc, energy_sq q hz, Real.sqrt_sq_eq_abs]

lemma plus_energy (hz : z ≠ 0) (he : energy q z ≤ z) :
    plus q (energy q z) = z := by
  rw [plus, disc_energy q hz, abs_of_nonneg (sub_nonneg.mpr he)]
  rarith

lemma minus_energy (hz : z ≠ 0) (he : z ≤ energy q z) :
    minus q (energy q z) = z := by
  rw [minus, disc_energy q hz, abs_of_nonpos (sub_nonpos.mpr he)]
  rarith

lemma energy_classify (q : ℝ) (hz : 0 < z) :
    z = plus q |energy q z| ∨ z = |minus q (|energy q z|)| := by
  rcases le_total 0 (energy q z) with h|h
  · rw [abs_of_nonneg h]
    rcases le_total (energy q z) z with h'|h'
    · exact .inl (plus_energy hz.ne' h').symm
    · right
      rw [minus_energy hz.ne' h', abs_of_pos hz]
  right
  rw [abs_of_nonpos h, minus_neg, abs_neg, plus_energy hz.ne' (h.trans hz.le), abs_of_pos hz]

lemma energy_lt (hq : 0 ≤ q) (hz : 0 < z) : energy q z < z := by
  rw [energy, div_lt_iff₀ hz]
  rarith [hz * hz, hq]

lemma energy_pos (hq : q ≤ 0) (hz : 0 < z) : 0 < energy q z := by
  rw [energy]
  exact div_pos (by rarith [hq, hz * hz]) hz

lemma rev_rev (hq : q ≠ 0) (z : ℝ) : 2*q / (2*q / z) = z :=
  div_div_cancel₀ (mul_ne_zero (by norm_num) hq)

lemma energy_rev (hq : q ≠ 0) (z : ℝ) : energy q (2*q / z) = -energy q z := by
  by_cases hz : z = 0
  · simp [energy, hz]
  unfold energy
  field_simp
  rarith

lemma rev_plus (hq : 0 < q) (e : ℝ) : 2*q / plus q e = -minus q e := by
  rw [div_eq_iff (plus_pos_of_pos hq e).ne']
  have he : 0 ≤ e^2 + 2*q := by rarith [hq, sq_nonneg e]
  rarith [plus_mul_minus he]

lemma rev_minus (hq : 0 < q) (e : ℝ) : 2*q / minus q e = -plus q e := by
  have := rev_rev hq.ne' (plus q e)
  rw [rev_plus hq, div_neg] at this
  rarith [this]

lemma energy_plus_of_pos (hq : 0 < q) (e : ℝ) :
    energy q (plus q e) = e :=
  energy_plus' (plus_pos_of_pos hq e).ne' (by rarith [hq, sq_nonneg e])

lemma energy_turn (hq : q < 0) (d : ℝ) :
    energy q (plus (-q) d) = disc (-q) d := by
  have h := energy_sub_neg (-q) (plus_pos_of_pos (neg_pos.mpr hq) d).ne'
  rw [neg_neg] at h
  rw [← h, energy_plus_of_pos (neg_pos.mpr hq), plus]
  rarith

/-! ## Differential formulas -/

lemma deriv_disc {x : ℝ} {Q E : ℝ → ℝ} {Q' E' : ℝ}
    (hQ : HasDerivAt Q Q' x) (hE : HasDerivAt E E' x) (h : 0 < E x ^ 2 + 2*Q x) :
    HasDerivAt (fun t => disc (Q t) (E t)) ((E x*E'+Q') / disc (Q x) (E x)) x := by
  apply ((((hE.pow 2).add (hQ.const_mul 2)).sqrt h.ne')).congr_deriv
  change _ / (2 * disc (Q x) (E x)) = _
  norm_num
  rw [← div_div]
  congr 1
  rarith

lemma deriv_plus {x : ℝ} {Q E : ℝ → ℝ} {Q' E' : ℝ}
    (hQ : HasDerivAt Q Q' x) (hE : HasDerivAt E E' x) (h : 0 < E x ^ 2 + 2*Q x) :
    HasDerivAt (fun t => plus (Q t) (E t))
      ((plus (Q x) (E x)*E'+Q') / disc (Q x) (E x)) x := by
  apply (hE.add (deriv_disc hQ hE h)).congr_deriv
  rw [plus, eq_div_iff (disc_pos h).ne', add_mul,
    div_mul_cancel₀ _ (disc_pos h).ne']
  rarith

lemma deriv_minus {x : ℝ} {Q E : ℝ → ℝ} {Q' E' : ℝ}
    (hQ : HasDerivAt Q Q' x) (hE : HasDerivAt E E' x) (h : 0 < E x ^ 2 + 2*Q x) :
    HasDerivAt (fun t => minus (Q t) (E t))
      ((-minus (Q x) (E x)*E'-Q') / disc (Q x) (E x)) x := by
  apply (hE.sub (deriv_disc hQ hE h)).congr_deriv
  rw [minus, eq_div_iff (disc_pos h).ne', sub_mul,
    div_mul_cancel₀ _ (disc_pos h).ne']
  rarith

lemma deriv_energy {x : ℝ} {Q Z : ℝ → ℝ} {Q' Z' : ℝ}
    (hQ : HasDerivAt Q Q' x) (hZ : HasDerivAt Z Z' x) (hz : Z x ≠ 0) :
    HasDerivAt (fun t => energy (Q t) (Z t))
      (((Z x-energy (Q x) (Z x))*Z'-Q') / Z x) x := by
  apply ((((hZ.pow 2).div_const 2).sub hQ).div hZ hz).congr_deriv
  norm_num
  rw [sq (Z x), ← div_div]
  congr 1
  rw [div_eq_iff hz]
  rarith [energy_mul (Q x) hz * Z']

lemma deriv_plus_const (h : 0 < e^2 + 2*q) :
    HasDerivAt (plus q) (plus q e / disc q e) e := by
  have hh := deriv_plus (hasDerivAt_const e q) (hasDerivAt_id' e) h
  rwa [mul_one, add_zero] at hh

lemma deriv_minus_const (h : 0 < e^2 + 2*q) :
    HasDerivAt (minus q) (-minus q e / disc q e) e := by
  have hh := deriv_minus (hasDerivAt_const e q) (hasDerivAt_id' e) h
  rwa [mul_one, sub_zero] at hh

lemma deriv_abs_minus_const (he : 0 < e) (h : 0 < e^2 + 2*q) :
    HasDerivAt (fun a => |minus q a|) (-|minus q e| / disc q e) e := by
  have hd := deriv_minus_const h
  rcases lt_trichotomy q 0 with hq|rfl|hq
  · rw [abs_of_pos (minus_pos hq he)]
    exact hd.congr_of_eventuallyEq ((lt_mem_nhds he).mono fun _ ha => abs_of_pos (minus_pos hq ha))
  · rw [abs_of_nonneg (minus_zero he.le).ge]
    exact hd.congr_of_eventuallyEq ((le_mem_nhds he).mono fun _ ha => abs_of_nonneg (minus_zero ha).ge)
  · rw [abs_of_neg (minus_neg_of_pos hq e), neg_div]
    exact hd.neg.congr_of_eventuallyEq (.of_forall fun _ => abs_of_neg (minus_neg_of_pos hq _))

section
open scoped ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {Q E Z : X → ℝ}
    {n : ℕ∞ω}

lemma contDiffAt_disc (hq : ContDiffAt ℝ n Q x) (he : ContDiffAt ℝ n E x)
    (h : 0 < E x ^ 2 + 2*Q x) :
    ContDiffAt ℝ n (fun t => disc (Q t) (E t)) x :=
  ((he.pow 2).add (contDiffAt_const.mul hq)).sqrt h.ne'

lemma contDiffAt_plus (hq : ContDiffAt ℝ n Q x) (he : ContDiffAt ℝ n E x)
    (h : 0 < E x ^ 2 + 2*Q x) :
    ContDiffAt ℝ n (fun t => plus (Q t) (E t)) x :=
  he.add (contDiffAt_disc hq he h)

lemma contDiffAt_minus (hq : ContDiffAt ℝ n Q x) (he : ContDiffAt ℝ n E x)
    (h : 0 < E x ^ 2 + 2*Q x) :
    ContDiffAt ℝ n (fun t => minus (Q t) (E t)) x :=
  he.sub (contDiffAt_disc hq he h)

lemma contDiffAt_energy (hq : ContDiffAt ℝ n Q x) (hz : ContDiffAt ℝ n Z x)
    (h : Z x ≠ 0) :
    ContDiffAt ℝ n (fun t => energy (Q t) (Z t)) x :=
  (((hz.pow 2).div_const _).sub hq).div hz h

end

/-! ## Integral formulas -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

private lemma cov {B : Set ℝ} {g dg w : ℝ → ℝ}
    (hm : MeasurableSet B)
    (hd : ∀ x ∈ B, HasDerivAt g (dg x) x)
    (hw : ∀ x ∈ B, |dg x| = w x)
    (hi : InjOn g B) :
    (∫ y in g '' B, f y) = (∫ x in B, w x • f (g x)) ∧
    (IntegrableOn f (g '' B) ↔ IntegrableOn (fun x => w x • f (g x)) B) := by
  have hd' := fun x hx => (hd x hx).hasDerivWithinAt (s := B)
  have he : EqOn (fun x => |dg x| • f (g x)) (fun x => w x • f (g x)) B :=
    fun x hx => congrArg (· • f (g x)) (hw x hx)
  refine ⟨(integral_image_eq_integral_abs_deriv_smul hm hd' hi f).trans ?_, ?_⟩
  · exact setIntegral_congr_fun hm he
  · exact (integrableOn_image_iff_integrableOn_abs_deriv_smul hm hd' hi f).trans
      ⟨fun h => h.congr_fun he hm, fun h => h.congr_fun he.symm hm⟩

/-- A two-branch integral over a compact band away from turns. At `q = 0`
the second term is zero. -/
theorem integral_band {B : Set ℝ}
    (hB : IsCompact B) (he : ∀ e ∈ B, 0 < e) (hd : ∀ e ∈ B, 0 < e^2 + 2*q)
    (hf : IntegrableOn f (Ioi 0))
    (hs : ∀ z : ℝ, 0 < z → f z ≠ 0 → |energy q z| ∈ B) :
    (∫ z in Ioi 0, f z) =
      ∫ e in B, (plus q e / disc q e) • f (plus q e) +
        (|minus q e| / disc q e) • f (|minus q e|) := by
  have hm := hB.measurableSet
  have pp e h := plus_pos q (he e h)
  have mp : plus q '' B ⊆ Ioi 0 := by
    rintro _ ⟨e, h, rfl⟩
    exact pp e h
  have lp : LeftInvOn (fun z => |energy q z|) (plus q) B := by
    intro e h
    change |energy q (plus q e)| = _
    rw [energy_plus (he e h) (hd e h).le, abs_of_pos (he e h)]
  have cp := cov (f := f) (w := fun e => plus q e / disc q e) hm
    (fun e h => deriv_plus_const (hd e h))
    (fun e h => abs_of_pos (div_pos (pp e h) (disc_pos (hd e h)))) lp.injOn
  by_cases hq : q = 0
  · subst q
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi mp, cp.1]
    · exact setIntegral_congr_fun hm fun e h => by simp only [minus_zero (he e h).le, abs_zero,
        zero_div, zero_smul, add_zero]
    intro z hz
    by_contra h
    apply hz.2
    have hm' := hs z hz.1 h
    rcases energy_classify 0 hz.1 with hh|hh
    · exact ⟨_, hm', hh.symm⟩
    · rw [minus_zero (he _ hm').le, abs_zero] at hh
      exact ((mem_Ioi.mp hz.1).ne' hh).elim
  let g e := |minus q e|
  have mm : g '' B ⊆ Ioi 0 := by
    rintro _ ⟨e,h,rfl⟩
    exact abs_pos.mpr (minus_ne hq (he e h))
  have lm : LeftInvOn (fun z => |energy q z|) g B :=
    fun e h => abs_energy_abs_minus hq (he e h) (hd e h).le
  have dm := fun e h => deriv_abs_minus_const (he e h) (hd e h)
  have cm := cov (f := f) (g := g) (w := fun e => |minus q e| / disc q e) hm dm
    (fun e _ => by rw [abs_div, abs_neg, abs_abs, abs_of_nonneg (disc_nonneg q e)]) lm.injOn
  have im : MeasurableSet (g '' B) :=
    (hB.image_of_continuousOn (f := g)
      (fun e h => (dm e h).continuousAt.continuousWithinAt)).measurableSet
  have disj : Disjoint (plus q '' B) (g '' B) := by
    rw [disjoint_left]
    rintro _ ⟨e,h,rfl⟩ ⟨e',h',eq⟩
    have heq : e' = e :=
      (lm h').symm.trans ((congrArg (fun z => |energy q z|) eq).trans (lp h))
    subst e'
    exact (abs_minus_lt (he e h) (hd e h)).ne eq
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (union_subset mp mm),
    setIntegral_union disj im (hf.mono_set mp) (hf.mono_set mm), cp.1, cm.1,
    ← integral_add (cp.2.mp (hf.mono_set mp)) (cm.2.mp (hf.mono_set mm))]
  intro z hz
  by_contra h
  apply hz.2
  have hm' := hs z hz.1 h
  rcases energy_classify q hz.1 with hh|hh
  · exact .inl ⟨_, hm', hh.symm⟩
  · exact .inr ⟨_, hm', hh.symm⟩

theorem integral_band_odd {B : Set ℝ}
    (hB : IsCompact B) (he : ∀ e ∈ B, 0 < e) (hd : ∀ e ∈ B, 0 < e^2 + 2*q)
    (hf : IntegrableOn f (Ioi 0))
    (hs : ∀ z : ℝ, 0 < z → f z ≠ 0 → |energy q z| ∈ B)
    (hodd : ∀ z, f (-z) = -f z) :
    (∫ z in Ioi 0, f z) =
      ∫ e in B, (plus q e / disc q e) • f (plus q e) +
        (minus q e / disc q e) • f (minus q e) := by
  rw [integral_band hB he hd hf hs]
  apply setIntegral_congr_fun hB.measurableSet
  intro e _
  dsimp only
  rcases abs_choice (minus q e) with h|h
  · rw [h]
  · rw [h, hodd, neg_div, neg_smul, smul_neg, neg_neg]

lemma turn_image (hq : q < 0) : plus (-q) '' univ = Ioi 0 := by
  have h := neg_pos.mpr hq
  ext z
  constructor
  · rintro ⟨d,_,rfl⟩
    exact plus_pos_of_pos h d
  rintro (hz : 0 < z)
  exact ⟨_, trivial, plus_energy hz.ne' (energy_lt h.le hz).le⟩

private lemma turn_aux (hq : q < 0) (f : ℝ → E) :
    (∫ z in Ioi 0, f z) =
     (∫ d, (plus (-q) d / disc (-q) d) • f (plus (-q) d)) ∧
    (IntegrableOn f (Ioi 0) ↔
      Integrable (fun d => (plus (-q) d / disc (-q) d) • f (plus (-q) d))) := by
  have h := neg_pos.mpr hq
  have p (d : ℝ) : 0 < d^2 + 2*(-q) := by rarith [hq, sq_nonneg d]
  have l : LeftInvOn (energy (-q)) (plus (-q)) univ :=
    fun d _ => energy_plus_of_pos h d
  have hh := cov (f := f) (w := fun d => plus (-q) d / disc (-q) d)
    MeasurableSet.univ (fun d _ => deriv_plus_const (p d))
    (fun d _ => abs_of_pos (div_pos (plus_pos_of_pos h d) (disc_pos (p d)))) l.injOn
  simpa only [turn_image hq, setIntegral_univ, integrableOn_univ] using hh

/-- Integral in turn coordinates. -/
theorem integral_turn (hq : q < 0) (f : ℝ → E) :
    (∫ z in Ioi 0, f z) =
     (∫ d, (plus (-q) d / disc (-q) d) • f (plus (-q) d)) :=
  (turn_aux hq f).1

theorem integrable_turn (hq : q < 0) (f : ℝ → E) :
    IntegrableOn f (Ioi 0) ↔ Integrable (fun d =>
      (plus (-q) d / disc (-q) d) • f (plus (-q) d)) :=
  (turn_aux hq f).2

private lemma reverse_aux (hq : 0 < q) (f : ℝ → E) :
    (∫ z in Ioi 0, f z) = (∫ z in Ioi 0, (2*q / z^2) • f (2*q/z)) ∧
    (IntegrableOn f (Ioi 0) ↔
      IntegrableOn (fun z => (2*q / z^2) • f (2*q/z)) (Ioi 0)) := by
  let g z := 2*q/z
  have hp : 0 < 2*q := by rarith [hq]
  have im : g '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨w,h,rfl⟩
      exact div_pos hp h
    · exact fun h => ⟨g z, div_pos hp h, rev_rev hq.ne' z⟩
  have l : LeftInvOn g g (Ioi 0) := fun z _ => rev_rev hq.ne' z
  have d : ∀ z ∈ Ioi 0, HasDerivAt g (-(2*q/z^2)) z := by
    rintro z (hz : 0 < z)
    have := (hasDerivAt_const z (2*q)).div (hasDerivAt_id' z) hz.ne'
    rwa [zero_mul, mul_one, zero_sub, neg_div] at this
  have hh := cov (f := f) (w := fun z => 2*q/z^2) measurableSet_Ioi d
    (fun z _ => by rw [abs_neg, abs_of_nonneg (div_nonneg hp.le (sq_nonneg z))]) l.injOn
  rwa [im] at hh

theorem integral_reverse (hq : 0 < q) (f : ℝ → E) :
    (∫ z in Ioi 0, f z) = (∫ z in Ioi 0, (2*q / z^2) • f (2*q/z)) :=
  (reverse_aux hq f).1

theorem integrable_reverse (hq : 0 < q) (f : ℝ → E) :
    IntegrableOn f (Ioi 0) ↔
      IntegrableOn (fun z => (2*q / z^2) • f (2*q/z)) (Ioi 0) :=
  (reverse_aux hq f).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
