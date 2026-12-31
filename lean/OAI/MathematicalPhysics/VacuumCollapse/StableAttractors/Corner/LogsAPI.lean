module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.RegularAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Planet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Dilation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereGreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import Mathlib.Topology.Algebra.Polynomial -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Homogeneous-log terms for corner expansions ([V] K3)

See `Expansion` for the setup. `Logs G h d u`:
a field (on a punctured space over a time interval) of radial degree d
with finitely many log powers; coefficients regular in the angular and
time variables with bounds in gauge G. As usual this is a statement on
a sequence; e.g., the regularity controls include internal smoothness.
Tests off `h.cone` use extension by zero.

This file develops the algebra and estimates of such terms, including:

* `slack`, `sharp`: conormal estimates.
* Canonical coefficients (`Dictionary` below). Extract at arbitrary
  basepoints, not just unit radius, so that each coefficient field
  is again Logs. Applying this representation:
  * `scale`: uniform family under normalized dilation with admissible logs;
  * `unique`: pointwise ray-vanishing criterion;
  * `pd_time`, `pd_space`: stability under time and r-weighted spatial derivatives,
    by differentiating the dilation identity in the basepoint.
* `primitive`, `primitiveLap`: the two indicial inversions. Use one little
  engine (`Rule`), which only needs the indicial polynomial action, a
  regular partial inverse (at the given degree), and a compatible resonance
  correction. This sends each canonical coefficient to its contribution
  to the solution and sums. Then verify these inputs for
  * Euler plus a constant (degree arbitrary; scalar resonance correction),
  * radial-square times spatial Laplacian (degree integral;
    use the Laplace inversion toolkit on the sphere).

We build inversion *operators* on single functions, though `Logs`
and the specs are external. Using canonical coefficient extraction
avoids any dependence on a presentation or a bound on log degree;
also a uniform truncation suffices for each primitive sum
eventually along the sequence. In that regime the operators preserve
vanishing on individual rays
(Euler) or time slices (Laplacian); `Rule.zone` describes the angular
locality relevant in each application.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set MeasureTheory Filter
open scoped ContDiff Topology

section
namespace Logs

/-!
## Algebra
-/

open Gauge

variable {G : Gauge} {h : Hub} {d e : ℝ} {u v : ℋ W}

-- begin internal

variable {x : Pt}

lemma unit_mem (hx : x ∈ h.unit) : x ∈ h.cone :=
  ⟨hx.1, hx.2.symm ▸ zero_lt_one⟩

lemma logMono_mem (d : ℝ) (k : ℕ) (a : W) (hx : x ∈ h.cone) :
    logMono h d k a x = (rad x ^ d * Real.log (rad x) ^ k) • a (hat x) :=
  chop_mem hx

lemma logMono_out (d : ℝ) (k : ℕ) (a : W) (hx : x ∉ h.cone) : logMono h d k a x = 0 :=
  chop_out hx

lemma factor_smooth (d : ℝ) (k : ℕ) (hx : 0 < rad x) :
    CAt ⊤ (fun x => rad x ^ d * Real.log (rad x) ^ k) x := by
  have hf := cat_rad hx
  unfold CAt at *
  exact (hf.rpow_const_of_ne hx.ne').mul ((hf.log hx.ne').pow k)

lemma mono_smooth (d : ℝ) (k : ℕ) {a : W} (ha : COn ⊤ a h.unit) :
    COn ⊤ (logMono h d k a) h.cone := by
  intro x hx
  exact CAt.congr ((factor_smooth d k hx.2).smul
    ((ha _ (Hub.hat_unit hx)).chain (cat_hat hx.2))) (chop_germ hx)

lemma transform (hu : Logs G h d u) (L : ℋ (ℂ →L[ℝ] ℂ))
    (hr : ∀ {a : ℋ W}, Regular G h.unit a → Regular G h.unit (fun x => L (a x))) :
    Logs G h d (fun x => L (u x)) := by
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha =>
    apply (Logs.mono k _ (hr ha)).congr
    evt []
    funext x
    by_cases hx : x ∈ h.cone
    · rw [logMono_mem _ _ _ hx, logMono_mem _ _ _ hx, map_smul]
    · rw [logMono_out _ _ _ hx, logMono_out _ _ _ hx, map_zero]
  | add _ _ p q =>
    apply (p.add q).congr
    evt []
    funext
    rw [Pi.add_apply, Pi.add_apply, map_add]
  | congr _ eq p => apply p.congr; evt [eq]; rw [eq]

lemma smul {r : ℋ ℝ} (hr : G.Dom r 1) (hu : Logs G h d u) : Logs G h d (r • u) :=
  hu.transform (r • ContinuousLinearMap.id ℝ ℂ) (fun ha => (Regular.const hr).smul ha)

-- end internal

public lemma zero : Logs G h d 0 := /-impl-/ by
  apply (Logs.mono 0 0 Regular.zero).congr
  evt []
  funext x
  by_cases hx : x ∈ h.cone
  · simp [logMono_mem _ _ _ hx]
  · exact logMono_out _ _ _ hx

public lemma outside (hu : Logs G h d u) : Ev (∀ x, x ∉ h.cone → u x = 0) := /-impl-/ by
  change @Logs G h d @u at hu
  induction hu with
  | mono => evt []; exact fun _ hx => logMono_out _ _ _ hx
  | add a b p q =>
    evt [p, q]
    intro x hx
    rw [Pi.add_apply, p x hx, q x hx, zero_add]
  | congr _ eq ih => evt [eq, ih]; rwa [← eq]

public lemma cOn (hu : Logs G h d u) : Ev (COn ⊤ u h.cone) := /-impl-/ by
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha => exact ha.cOn.mono fun ha => mono_smooth d k ha
  | add _ _ p q => evt [p, q]; exact fun x hx => (p x hx).add (q x hx)
  | congr _ eq p => evt [p, eq]; rwa [← eq]

public lemma clm (hu : Logs G h d u) (L : ℂ →L[ℝ] ℂ) : Logs G h d (fun x => L (u x)) := /-impl-/
  hu.transform L (fun ha => ha.clm L)

public lemma mul (hu : Logs G h d u) (hv : Logs G h e v) : Logs G h (d+e) (u*v) := /-impl-/ by
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha =>
    change @Logs G h e @v at hv
    induction hv with
    | mono l b hb =>
      apply (Logs.mono (k+l) _ (ha.mul hb)).congr
      evt []
      funext x
      by_cases hx : x ∈ h.cone
      · simp only [logMono_mem _ _ _ hx, Pi.mul_apply, Real.rpow_add hx.2, pow_add,
          smul_mul_smul_comm]
        rw [mul_mul_mul_comm]
      · simp only [logMono_out _ _ _ hx, Pi.mul_apply, mul_zero]
    | add _ _ p q => simpa only [mul_add] using p.add q
    | congr _ eq p => apply p.congr; evt [eq]; rw [eq]
  | add _ _ p q => simpa only [add_mul] using p.add q
  | congr _ eq p => apply p.congr; evt [eq]; rw [eq]

-- begin internal

lemma regular (hu : Logs G h d u) : Regular G h.unit u := by
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha =>
    let K := h.barrel 1 ∩ {x | rad x = 1}
    have sub : h.unit ⊆ K := fun x hx => ⟨h.barrel_mem hx.1 hx.2.le, hx.2⟩
    have cp : IsCompact K := (h.compact_barrel _).inter_right
      (isClosed_eq continuous_rad continuous_const)
    have pos : ∀ x ∈ K, 0 < rad x := by
      intro x hx
      rw [show rad x = 1 from hx.2]
      exact one_pos
    have hh : Regular G h.unit hat :=
      .inside sub cp fun x hx => cat_hat (pos x hx)
    have hm := ha.comp hh (by evt []; exact fun _ hx => Hub.hat_unit (unit_mem hx))
    have hf : Regular G h.unit (fun x => rad x ^ d * Real.log (rad x) ^ k) :=
      .inside sub cp fun x hx => factor_smooth d k (pos x hx)
    apply (hf.smul hm).locality
    evt []
    exact fun _ hx => chop_germ (unit_mem hx)
  | add _ _ p q => exact p.add q
  | congr _ eq p =>
    apply p.locality
    evt [eq]
    rw [eq]
    exact fun _ _ => EventuallyEq.refl _ _

/-! ## Estimates -/

variable {x : ℋ Pt}

lemma log_sym (hx : Ev (0 < rad x)) :
    G.Sym ⊤ (fun y => Real.log (rad y)) x (cost x) (1 + |Real.log (rad x)|) := by
  have h := (sym_rad (G := G) hx).drift.log Dom.refl (hx.mono fun h => h.ne')
  refine (h.mono ?_).sym (Dom.of_le (Ev.all ?_))
  · apply Dom.of_le
    evt []; rw [norm_one]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)

lemma bounds (hu : Logs G h d u) (hx : Ev (x ∈ h.cone)) {r : ℋ ℝ}
    (hr : ∀ k : ℕ, G.Dom ((1 + |Real.log (rad x)|)^k) r) :
    G.Sym ⊤ u x (cost x) (rad x ^ d * r) := by
  have pos : Ev (0 < rad x) := hx.mono fun h => h.2
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha =>
    have hh := ha.estimates (hat x) (hx.mono fun h => Hub.hat_unit h)
    have ang := hh.comp (drift_hat pos).fits_one
    have rad' := (sym_rad_pow (G := G) pos d).mul (((log_sym pos).pow k).mono (hr k))
    have all := rad'.smul ang
    simp only [mul_one] at all
    apply all.congr
    evt [hx]
    exact chop_germ hx
  | add _ _ p q => exact p.add q
  | congr _ eq p =>
    apply p.congr; evt [eq]; rw [eq]

lemma log_pow (δ : ℝ) (ne : δ ≠ 0) (k : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → 1 ≤ r ^ δ → ‖(1 + |Real.log r|)^k‖ ≤ C * |r ^ δ| := by
  refine ⟨(k.factorial * Real.exp |δ|) / |δ| ^ k, ?_⟩
  intro r hr h
  rw [Real.rpow_def_of_pos hr] at h ⊢
  rw [abs_of_pos (Real.exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos (abs_pos.mpr ne) _), Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1 + |Real.log r|)^k),
    ← mul_pow, add_mul, one_mul, ← abs_mul, abs_of_nonneg (Real.one_le_exp_iff.mp h),
    mul_assoc, ← Real.exp_add, mul_comm (k.factorial : ℝ),
    ← div_le_iff₀ (by exact_mod_cast k.factorial_pos : (0 : ℝ) < k.factorial)]
  exact Real.pow_div_factorial_le_exp _ (add_nonneg (abs_nonneg _) (Real.one_le_exp_iff.mp h)) k

-- end internal

/-- Sharp bounds when log losses are affordable. -/
public lemma sharp (hu : Logs G h d u) {x : ℋ Pt} (hx : Ev (x ∈ h.cone))
    (small : G.Dom (Real.log (rad x)) 1) :
    G.Sym ⊤ u x (cost x) (rad x ^ d) := /-impl-/ by
  have hr (k : ℕ) : G.Dom ((1 + |Real.log (rad x)|)^k) 1 := by
    simpa only [one_pow, Real.norm_eq_abs] using ((Dom.const (1 : ℝ)).add small.norm).pow k
  simpa only [mul_one] using bounds hu hx hr

/-- Conormal bounds, with power slack for logarithms. -/
public lemma slack (hu : Logs G h d u) {x : ℋ Pt} (hx : Ev (x ∈ h.cone)) {δ : ℝ}
    (ne : δ ≠ 0) (big : Ev (1 ≤ rad x ^ δ)) :
    G.Sym ⊤ u x (cost x) (rad x ^ (d+δ)) := /-impl-/ by
  have hr (k : ℕ) : G.Dom ((1 + |Real.log (rad x)|)^k) (rad x ^ δ) := by
    obtain ⟨C, hC⟩ := log_pow δ ne k
    apply Dom.of_const (C := C); evt [hx, big]
    exact hC _ hx.2 big
  apply (bounds hu hx hr).mono
  apply Dom.refl.congr_right; evt [hx]; rw [Real.rpow_add hx.2]

-- begin internal

lemma sum {ι : Type} (S : Finset ι) {F : ℋ (ι → W)} (hf : ∀ i, Logs G h d (F i)) :
    Logs G h d (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-! ## Canonical dilation law

We extract coefficients by polynomial identity on positive rays. Use all basepoints
(not just radius one), so the coefficients are again Logs and we can differentiate
the identity.
-/

open Polynomial

def Represents (d : ℝ) (a : W) (x : Pt) (p : Polynomial ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → a (dilate s x) = s ^ d • p.eval (Real.log s : ℂ)

def poly (d : ℝ) (a : W) (x : Pt) : Polynomial ℂ :=
  Classical.epsilon (Represents d a x)

def coef (d : ℝ) (a : W) (k : ℕ) : W :=
  fun x => (poly d a x).coeff k

lemma Represents.eq {a : W} {x : Pt} {p : Polynomial ℂ}
    (hp : Represents d a x p) : poly d a x = p := by
  have h : Represents d a x (poly d a x) := Classical.epsilon_spec ⟨p, hp⟩
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t, rfl⟩
  have h' := (h _ (Real.exp_pos t)).symm.trans (hp _ (Real.exp_pos t))
  rw [Real.log_exp] at h'
  exact smul_right_injective _ (Real.rpow_pos_of_pos (Real.exp_pos t) d).ne' h'

lemma mono_rep (h : Hub) (d : ℝ) (a : W) (k : ℕ) (x : Pt) :
    Represents d (logMono h d k a) x
      (C (logMono h d 0 a x) * (Polynomial.X + C (Real.log (rad x) : ℂ)) ^ k) := by
  intro s hs
  rw [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_C]
  by_cases hx : x ∈ h.cone
  · rw [logMono_mem _ _ _ ((Hub.dilate_cone hs).mpr hx), hat_dilate hs,
      logMono_mem _ _ _ hx, rad_dilate hs.le, Real.mul_rpow hs.le hx.2.le,
      Real.log_mul hs.ne' hx.2.ne', pow_zero, mul_one]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
    ring
  · rw [logMono_out _ _ _ (mt (Hub.dilate_cone hs).mp hx), logMono_out _ _ _ hx,
      zero_mul, smul_zero]

lemma mono_coef (h : Hub) (d : ℝ) (a : W) (k i : ℕ) :
    coef d (logMono h d k a) i = (k.choose i : ℝ) • logMono h d (k-i) a := by
  funext x
  rw [coef, (mono_rep h d a k x).eq, coeff_C_mul, coeff_X_add_C_pow, Pi.smul_apply]
  by_cases hx : x ∈ h.cone
  · simp only [logMono_mem _ _ _ hx, pow_zero, mul_one, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  · simp only [logMono_out _ _ _ hx, zero_mul, smul_zero]

/-- Canonical dictionary of log coefficients: globally on the cone
(and indeed with extension by zero). The coefficients at x represent
the field at dilates of x. The strict degree bound N is a convenient
summation endpoint, not part of the choice of coefficients. -/
structure Dictionary (d : ℝ) (a : W) (N : ℕ) : Prop where
  rep (x : Pt) : Represents d a x (poly d a x)
  bound (x : Pt) : (poly d a x).natDegree < N

namespace Dictionary

variable {a b : W} {M N : ℕ}

lemma plus (ha : Dictionary d a M) (hb : Dictionary d b N) (x : Pt) :
    Represents d (a+b) x (poly d a x + poly d b x) := by
  intro s hs
  rw [eval_add, smul_add, Pi.add_apply, ha.rep x s hs, hb.rep x s hs]

lemma add (ha : Dictionary d a M) (hb : Dictionary d b N) :
    Dictionary d (a+b) (max M N) := by
  constructor
  · intro x
    rw [(ha.plus hb x).eq]; exact ha.plus hb x
  · intro x
    rw [(ha.plus hb x).eq]
    exact (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr
      ⟨(ha.bound x).trans_le (le_max_left ..), (hb.bound x).trans_le (le_max_right ..)⟩)

lemma dilate_sum (ha : Dictionary d a N) (x : Pt) {s : ℝ} (hs : 0 < s) :
    a (dilate s x) = ∑ k ∈ Finset.range N,
      (s ^ d * Real.log s ^ k) • coef d a k x := by
  rw [ha.rep x s hs, eval_eq_sum_range' (ha.bound x), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coef, mul_smul, Complex.real_smul, Complex.ofReal_pow]
  rw [mul_comm ((poly d a x).coeff k)]

lemma tail (ha : Dictionary d a N) {k : ℕ} (hk : N ≤ k) : coef d a k = 0 :=
  funext fun x => coeff_eq_zero_of_natDegree_lt ((ha.bound x).trans_le hk)

end Dictionary

lemma coef_ray_zero {a : W} {x : Pt} (ha : ∀ s : ℝ, 0 < s → a (dilate s x) = 0)
    (k : ℕ) : coef d a k x = 0 := by
  have h : Represents d a x 0 := fun s hs => by rw [ha s hs, eval_zero, smul_zero]
  rw [coef, h.eq, coeff_zero]

lemma dictionary (hu : Logs G h d u) :
    (∃ N, Ev (Dictionary d u N)) ∧ ∀ i, Logs G h d (coef d u i) := by
  change @Logs G h d @u at hu
  induction hu with
  | mono k a ha =>
    refine ⟨⟨k+1, ?_⟩, fun i => ?_⟩
    · evt []
      constructor
      · intro x; rw [(mono_rep h d a k x).eq]; exact mono_rep h d a k x
      · intro x; rw [(mono_rep h d a k x).eq]
        apply Nat.lt_succ_of_le
        refine (natDegree_C_mul_le ..).trans (natDegree_pow_le.trans ?_)
        rw [natDegree_X_add_C, mul_one]
    · simp only [mono_coef]
      exact smul (Dom.const _) (Logs.mono _ _ ha)
  | add _ _ p q =>
    obtain ⟨⟨M, p⟩, hp⟩ := p
    obtain ⟨⟨N, q⟩, hq⟩ := q
    refine ⟨⟨max M N, ?_⟩, fun i => ((hp i).add (hq i)).congr ?_⟩
    · evt [p, q]; exact p.add q
    · evt [p, q]; funext x; simp only [coef, Pi.add_apply, (p.plus q x).eq, coeff_add]
  | congr _ eq p =>
    obtain ⟨⟨M, p⟩, hp⟩ := p
    refine ⟨⟨M, ?_⟩, fun i => (hp i).congr ?_⟩
    · evt [p, eq]; rwa [← eq]
    · evt [eq]; rw [eq]

lemma poly_zero (p : Polynomial ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ z : ℂ, R ≤ ‖z‖ ∧ ‖p.eval z‖ ≤ ε) :
    p = 0 := by
  rcases le_or_gt p.degree 0 with hd | hd
  · have hz : p.coeff 0 = 0 := by
      apply norm_le_zero_iff.mp
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨z, -, hz⟩ := h ε hε 0
      rw [eq_C_of_degree_le_zero hd, eval_C] at hz
      rwa [zero_add]
    rw [eq_C_of_degree_le_zero hd, hz, map_zero]
  · let l : Filter ℂ := comap norm atTop
    have ht := p.tendsto_norm_atTop hd (z := id) (l := l) tendsto_comap
    obtain ⟨S, hS, hS'⟩ := ht.eventually (eventually_gt_atTop 1)
    obtain ⟨R, hR⟩ := mem_atTop_sets.mp hS
    obtain ⟨z, hz, hz'⟩ := h 1 one_pos R
    exact False.elim (not_lt_of_ge hz' (hS' (a := z) (hR _ hz)))

/-- Differentiate in basepoint first, then take the normalized basepoint on the shell. -/
lemma Dictionary.pd_sum {a : W} {N : ℕ} (ha : Dictionary d a N)
    (hc : ∀ k ∈ Finset.range N, COn ⊤ (coef d a k) h.unit) (i : Fin 4) :
    ∑ k ∈ Finset.range N, logMono h d k (pd i (coef d a k)) =
      chop h (fun x => Dilation.factor (rad x) i • pd i a x) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ h.cone
  · rw [chop_mem hx]
    let f k := (rad x ^ d * Real.log (rad x) ^ k) • coef d a k
    have law : a ∘ dilate (rad x) = fun y => ∑ k ∈ Finset.range N, f k y :=
      funext fun y => ha.dilate_sum y hx.2
    have dc k hk := (hc k hk _ (Hub.hat_unit hx)).diff le_top
    have dp := Dilation.pd_dilate (u := a) (y := hat x) hx.2.ne' i
    rw [law, StableAttractors.pd_sum i (f := f)
      (fun k hk => (dc k hk).const_smul (rad x ^ d * Real.log (rad x) ^ k)), dilate_hat] at dp
    rw [← dp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [logMono_mem _ _ _ hx]
    simp only [f, pd_const_real_smul, Pi.smul_apply]
  · rw [chop_out hx]
    exact Finset.sum_eq_zero fun k _ => logMono_out _ _ _ hx

lemma weighted_pd (hu : Logs G h d u) (i : Fin 4) :
    Logs G h d (chop h fun x => Dilation.factor (rad x) i • pd i u x) := by
  obtain ⟨⟨N, rep⟩, hc⟩ := dictionary hu
  have reg (k : ℕ) := regular (hc k)
  have ev : Ev (∀ k ∈ Finset.range N, COn ⊤ (coef d u k) h.unit) := by
    exact (eventually_all_finset _ (p := fun k n => COn ⊤ (coef d (@u n) k) h.unit)).mpr
      fun k _ => (reg k).cOn
  apply (sum (Finset.range N) (F := fun k => logMono h d k (pd i (coef d u k)))
    (fun k => Logs.mono k _ ((reg k).pd i))).congr
  evt [rep, ev]
  exact rep.pd_sum ev i

-- end internal

/-- Normalized change of scale. -/
public lemma scale (hu : Logs G h d u) (s : ℋ ℝ)
    (hs : Ev (0 < s)) (hl : G.Dom (Real.log s) 1) :
    Logs G h d (fun x => s ^ (-d) • u (dilate s x)) := /-impl-/ by
  obtain ⟨⟨N, rep⟩, hcoef⟩ := dictionary hu
  have hpow (k : ℕ) : G.Dom (Real.log s ^ k) 1 := by
    simpa only [one_pow] using hl.pow k
  apply (sum (Finset.range N) (F := fun k => Real.log s ^ k • coef d u k)
    (fun k => smul (hpow k) (hcoef k))).congr
  evt [rep, hs]
  funext x
  rw [rep.dilate_sum x hs, Finset.smul_sum, Finset.sum_apply, Real.rpow_neg hs.le]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hs d).ne']
  rfl

/-- Decay test on a spatial ray. -/
public lemma unique {w : W} (hw : Logs ordinary h d w) {x : Pt} (hx : x ∈ h.cone)
    (test : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ s : ℝ, 0 < s ∧
      R ≤ |Real.log (rad (dilate s x))| ∧
      ‖w (dilate s x)‖ ≤ ε * rad (dilate s x) ^ d) :
    w x = 0 := /-impl-/ by
  obtain ⟨⟨N, rep⟩, -⟩ := dictionary hw
  have hp := (Ev.const_iff.mp rep).rep (hat x)
  have hz : poly d w (hat x) = 0 := by
    apply poly_zero
    intro ε hε R
    obtain ⟨s, hs, hR, hwt⟩ := test ε hε R
    let r := rad (dilate s x)
    have hr : 0 < r := ((Hub.dilate_cone hs).mpr hx).2
    have eq : dilate r (hat x) = dilate s x := by
      nth_rw 1 [← hat_dilate hs]; exact dilate_hat
    refine ⟨Real.log r, by simpa [r] using hR, ?_⟩
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr d)
    rw [← norm_smul_of_nonneg (Real.rpow_pos_of_pos hr d).le, ← hp r hr, eq, mul_comm _ ε]
    exact hwt
  have := hp _ hx.2
  rwa [dilate_hat, hz, eval_zero, smul_zero] at this

public lemma pd_time (hu : Logs G h d u) : Logs G h d (chop h (pd 0 u)) := /-impl-/ by
  simpa [Dilation.factor] using weighted_pd hu 0

public lemma pd_space (hu : Logs G h d u) (i : Fin 3) :
    Logs G h d (chop h fun x => rad x • pd i.succ u x) := /-impl-/ by
  simpa [Dilation.factor] using weighted_pd hu i.succ

end Logs
end

-- begin internal

section
namespace Logs

/-!
## Indicial inverse by generalized eigenvectors

The indicial family is quadratic in radial exponent:
`I(d+z) = I(d) + q z + r z²`. On radial log powers, `z`
acts as lowering. The parametrix has angular maps `bulk` and
`res` with

`I(d) bulk a = a - q res a`, `I(d) res a = 0`.

Use bulk at the same log degree and res at the *next*
degree. Remaining errors have strictly lower log degree.
Then sum these solutions on the canonical coefficients.
-/

open Gauge

/-- Divided-power radial factor, index k+1 for log-degree k. -/
def weightR (d : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k+1 => fun r => r ^ d * Real.log r ^ k / k.factorial

def term (h : Hub) (d : ℝ) (n : ℕ) (a : W) : W :=
  chop h fun x => weightR d n (rad x) • a (hat x)

variable {G : Gauge} {h : Hub} {d : ℝ} {x : Pt}

lemma term_mem (d : ℝ) (n : ℕ) (a : W) (hx : x ∈ h.cone) :
    term h d n a x = weightR d n (rad x) • a (hat x) :=
  chop_mem hx

lemma term_zero (h : Hub) (d : ℝ) (a : W) : term h d 0 a = 0 := by
  funext x
  by_cases hx : x ∈ h.cone
  · rw [term_mem d _ _ hx, weightR, zero_smul, Pi.zero_apply]
  · exact chop_out hx

lemma term_succ (h : Hub) (d : ℝ) (k : ℕ) (a : W) :
    term h d (k+1) a = (k.factorial : ℝ)⁻¹ • logMono h d k a := by
  funext x
  rw [Pi.smul_apply]
  by_cases hx : x ∈ h.cone
  · simp only [term_mem d _ _ hx, weightR, logMono_mem _ _ _ hx, smul_smul, div_eq_inv_mul]
  · rw [logMono_out _ _ _ hx, smul_zero]
    exact chop_out hx

lemma smooth_term (d : ℝ) (n : ℕ) {a : W} (ha : COn ⊤ a h.unit) :
    COn ⊤ (term h d n a) h.cone := by
  cases n with
  | zero => rw [term_zero]; exact fun _ _ => CAt.const 0
  | succ k =>
    rw [term_succ]
    exact fun x hx => (CAt.const _).smul (mono_smooth d k ha x hx)

lemma logs_term (d : ℝ) (n : ℕ) {a : ℋ W} (ha : Regular G h.unit a) :
    Logs G h d (term h d n a) := by
  cases n with
  | zero => simp only [term_zero]; exact zero
  | succ k =>
    simp only [term_succ]
    exact smul (Dom.const _) (Logs.mono k _ ha)

/-- Operator, indicial family, partial inverse and resonance providers,
and angular source zone used for locality. -/
structure Rule where
  op : W → W
  ind : W → W
  q : ℝ
  r : ℝ
  bulk : W → W
  res : W → W
  zone : Pt → Set Pt

namespace Rule

variable (R : Rule)

structure Works (G : Gauge) (h : Hub) (d : ℝ) : Prop where
  add {a b : W} : COn ⊤ a h.cone → COn ⊤ b h.cone → ∀ x ∈ h.cone,
    R.op (a+b) x = R.op a x + R.op b x
  scale (a : W) (c : ℝ) (x) :
    R.op (c • a) x = c • R.op a x
  law {a : W} : COn ⊤ a h.unit → ∀ n, ∀ x ∈ h.cone,
    R.op (term h d n a) x =
      term h d n (R.ind a) x + R.q • term h d (n-1) a x + R.r • term h d (n-2) a x
  lead {a : W} : COn ⊤ a h.unit → ∀ y ∈ h.unit,
    R.ind (R.bulk a) y = a y - R.q • R.res a y ∧ R.ind (R.res a) y = 0
  regular {a : ℋ W} : Regular G h.unit a →
    Regular G h.unit (R.bulk a) ∧ Regular G h.unit (R.res a)

  hat_mem {x : Pt} : x ∈ h.cone → hat x ∈ R.zone x
  locality {a : W} {x : Pt} : EqOn a 0 (R.zone x) →
    EqOn (R.bulk a) 0 (R.zone x) ∧ EqOn (R.res a) 0 (R.zone x)

/-- Solve one divided-power monomial by descending the log degrees. -/
def solve (h : Hub) (d : ℝ) : ℕ → W → W
  | 0, _ => 0
  | n+1, a =>
      term h d (n+1) (R.bulk a) + term h d (n+2) (R.res a)
        + (-R.q) • solve h d n (R.bulk a)
        + (-R.r) • solve h d (n-1) (R.bulk a)
        + (-R.r) • solve h d n (R.res a)
termination_by n _ => n

def piece (h : Hub) (d : ℝ) (a : W) (k : ℕ) : W :=
  (k.factorial : ℝ) • R.solve h d (k+1) (coef d a k)

/-- Primitive, using the log representation based at unit radius
(`solve` feeds on unit-sphere coefficients via `term` in the concrete rules). -/
def primitive (h : Hub) (d : ℝ) (a : W) : W :=
  ∑ᶠ k, R.piece h d a k

variable {R} (good : R.Works G h d)
include good

/-- Exact internal locality. -/
lemma solve_local (n : ℕ) {a : W} (ha : EqOn a 0 (R.zone x)) :
    R.solve h d n a x = 0 := by
  have hz (k) {b} (hb : EqOn b 0 (R.zone x)) : term h d k b x = 0 := by
    by_cases hx : x ∈ h.cone
    · rw [term_mem _ _ _ hx, hb (good.hat_mem hx), Pi.zero_apply, smul_zero]
    · exact chop_out hx
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => rw [solve]; rfl
    | succ n =>
      obtain ⟨hb, hr⟩ := good.locality ha
      rw [solve]
      simp only [Pi.add_apply, Pi.smul_apply, hz _ hb, hz _ hr,
        ih n (by omega) hb, ih (n-1) (by omega) hb, ih n (by omega) hr,
        smul_zero, add_zero]

lemma solve_zero (n : ℕ) : R.solve h d n 0 = 0 :=
  funext fun _ => solve_local good _ (fun _ _ => rfl)

lemma primitive_eq {a : W} {N : ℕ} (ha : Dictionary d a N) :
    R.primitive h d a = ∑ k ∈ Finset.range N, R.piece h d a k := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  suffices k < N from Finset.mem_range.mpr this
  by_contra! ge
  exact hk (by rw [piece, ha.tail ge, solve_zero good, smul_zero])

lemma primitive_local {a : W} {N : ℕ} (ha : Dictionary d a N)
    (van : ∀ y ∈ R.zone x, ∀ s : ℝ, 0 < s → a (dilate s y) = 0) :
    R.primitive h d a x = 0 := by
  rw [primitive_eq good ha, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [piece, Pi.smul_apply, solve_local good, smul_zero]
  exact fun _ hy => coef_ray_zero (van _ hy) k

/-! ### Linear bookkeeping

`Pair` witnesses a Logs solution paired with its source term. Use linearity
of `op` on smooth fields, so pairs are closed under sums and real multiples.
This makes it easy to use the indicial operator law: get a parametrix on a
single log degree, solve away all errors at lower log degrees, and sum on
that canonical dictionary. See `pair_solve`, `pair_primitive`.
-/

omit good in
structure Pair (G : Gauge) (h : Hub) (d : ℝ) (R : Rule) (a b : ℋ W) : Prop where
  logs : Logs G h d a
  eq : Ev (∀ x ∈ h.cone, R.op a x = b x)

namespace Pair

variable {a b u v : ℋ W}

lemma add (p : Pair G h d R a b) (q : Pair G h d R u v) :
    Pair G h d R (a + u) (b + v) := by
  refine ⟨p.logs.add q.logs, ?_⟩
  evt [cOn p.logs, cOn q.logs, p.eq, q.eq] with h1 h2 hp hq
  intro x hx
  rw [good.add h1 h2 x hx, hp x hx, hq x hx, Pi.add_apply]

lemma scale (p : Pair G h d R a b) (c : ℝ) : Pair G h d R (c • a) (c • b) := by
  refine ⟨smul (Dom.const _) p.logs, ?_⟩
  evt [p.eq] with eq
  intro x hx
  rw [good.scale, eq x hx, Pi.smul_apply]

lemma trivial : Pair G h d R 0 0 := by
  refine ⟨zero, ?_⟩
  evt []
  intro x _
  have := good.scale 0 0 x
  rwa [zero_smul, zero_smul] at this

lemma sum {f g : ℋ (ℕ → W)} (p : ∀ k, Pair G h d R (f k) (g k)) (N : ℕ) :
    Pair G h d R (∑ k ∈ Finset.range N, f k) (∑ k ∈ Finset.range N, g k) := by
  induction N with
  | zero => simpa only [Finset.sum_range_zero] using trivial good
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add good (p N)

omit good in
lemma congr (p : Pair G h d R a b) (ha : Ev (a = u))
    (hb : Ev (∀ x ∈ h.cone, b x = v x)) : Pair G h d R u v := by
  refine ⟨p.logs.congr ha, ?_⟩
  evt [ha, hb, p.eq] with ha hb eq
  rw [← ha]; exact fun x hx => (eq x hx).trans (hb x hx)

end Pair

lemma parametrix (n : ℕ) {a : ℋ W} (ha : Regular G h.unit a) :
    Pair G h d R
      (term h d (n+1) (R.bulk a) + term h d (n+2) (R.res a))
      (term h d (n+1) a + R.r • term h d n (R.res a)
        + R.r • term h d (n-1) (R.bulk a) + R.q • term h d n (R.bulk a)) := by
  obtain ⟨hb, hr⟩ := good.regular ha
  refine ⟨(logs_term d _ hb).add (logs_term d _ hr), ?_⟩
  evt [ha.cOn, hb.cOn, hr.cOn] with ca cb cr
  intro x hx
  obtain ⟨e₁, e₂⟩ := good.lead ca _ (Hub.hat_unit hx)
  have e₃ : term h d (n+1) (R.ind (R.bulk a)) x =
      term h d (n+1) a x - R.q • term h d (n+1) (R.res a) x := by
    simp only [term_mem _ _ _ hx, e₁, smul_sub, smul_comm R.q (weightR _ _ _)]
  have e₄ : term h d (n+2) (R.ind (R.res a)) x = 0 := by
    rw [term_mem _ _ _ hx, e₂, smul_zero]
  rw [good.add (smooth_term _ _ cb) (smooth_term _ _ cr) x hx,
    good.law cb _ x hx, good.law cr _ x hx, e₃, e₄, show n+1-2 = n-1 by omega]
  simp only [Nat.add_sub_cancel, show n+2-1 = n+1 by omega, Pi.add_apply, Pi.smul_apply]
  abel

lemma pair_solve (n : ℕ) {a : ℋ W} (ha : Regular G h.unit a) :
    Pair G h d R (R.solve h d n a) (term h d n a) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => simpa only [solve, term_zero] using Pair.trivial good
    | succ n =>
      obtain ⟨hb, hr⟩ := good.regular ha
      have p := (parametrix good n ha).add good ((ih n (by omega) hb).scale good (-R.q))
      replace p := p.add good ((ih (n-1) (by omega) hb).scale good (-R.r))
      replace p := p.add good ((ih n (by omega) hr).scale good (-R.r))
      apply p.congr
      · evt []
        exact (solve.eq_2 ..).symm
      · evt []
        intro x hx
        simp only [neg_smul, add_neg_cancel_right]

lemma pair_primitive {a : ℋ W} (ha : Logs G h d a) :
    Pair G h d R (R.primitive h d a) a := by
  obtain ⟨⟨N, dic⟩, hc⟩ := dictionary ha
  have p (k : ℕ) : Pair G h d R (R.piece h d a k) (logMono h d k (coef d a k)) := by
    have nz : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simpa only [piece, term_succ, smul_smul, mul_inv_cancel₀ nz, one_smul] using
      (pair_solve good (k+1) (regular (hc k))).scale good (k.factorial : ℝ)
  apply (Pair.sum good (f := R.piece h d a) (g := fun k => logMono h d k (coef d a k))
    p N).congr
  · evt [dic]; exact (primitive_eq good dic).symm
  · evt [dic]
    intro x hx
    simpa only [Finset.sum_apply, logMono_mem _ _ _ hx, dilate_hat] using
      (dic.dilate_sum (hat x) hx.2).symm

lemma primitive_spec {a : ℋ W} (ha : Logs G h d a) :
    Logs G h d (R.primitive h d a) ∧
    Ev (let v := R.primitive h d a
        ∀ x ∈ h.cone, R.op v x = a x ∧
          ((∀ y ∈ R.zone x, ∀ s : ℝ, 0 < s → a (dilate s y) = 0) → v x = 0)) := by
  obtain ⟨⟨N, dic⟩, -⟩ := dictionary ha
  obtain ⟨logs, eq⟩ := pair_primitive good ha
  refine ⟨logs, ?_⟩
  evt [dic, eq]
  exact fun x hx => ⟨eq x hx, primitive_local good dic⟩

end Rule

/-! ### Radial derivatives -/

def nextR (d : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  d * weightR d n r + weightR d (n-1) r

lemma weightR_der (d : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (weightR d n) (nextR d n r / r) r := by
  cases n with
  | zero => simpa [weightR, nextR] using hasDerivAt_const r (0 : ℝ)
  | succ k =>
    have h := ((Real.hasDerivAt_rpow_const (p := d) (.inl hr.ne')).mul
      ((Real.hasDerivAt_log hr.ne').pow k)).div_const (k.factorial : ℝ)
    rw [Real.rpow_sub_one hr.ne'] at h
    refine h.congr_deriv ?_
    cases k with
    | zero => simp [weightR, nextR, mul_div_assoc]
    | succ k =>
      simp only [Pi.pow_apply, nextR, weightR, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp

lemma term_ray (d : ℝ) (n : ℕ) (a : W) (hx : x ∈ h.unit) {r : ℝ} (hr : 0 < r) :
    term h d n a (dilate r x) = weightR d n r • a x := by
  rw [term_mem _ _ _ ((Hub.dilate_cone hr).mpr (unit_mem hx)), rad_dilate hr.le,
    hat_dilate hr, hat_of_unit hx.2, hx.2, mul_one]

lemma ray_der (d : ℝ) (n : ℕ) (a : W) (hx : x ∈ h.unit) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => term h d n a (dilate r x)) ((nextR d n r / r) • a x) r := by
  apply ((weightR_der d n hr).smul_const _).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  exact term_ray _ _ _ hx hs

lemma dilate_der (x : Pt) (r : ℝ) :
    HasDerivAt (fun s => dilate s x) (X.cons 0 (X.tail x)) r := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hasDerivAt_const r (x 0)
  | succ i => exact ((hasDerivAt_id' r).mul_const (x i.succ)).congr_deriv (one_mul _)

lemma euler_rad {a : W} (x : Pt) (r : ℝ) (ha : DifferentiableAt ℝ a (dilate r x)) :
    (∑ i : Fin 3, dilate r x i.succ • pd i.succ a (dilate r x)) =
      r • deriv (fun s => a (dilate s x)) r := by
  have dr := (ha.hasFDerivAt.comp_hasDerivAt r (dilate_der x r)).deriv
  change deriv (fun s => a (dilate s x)) r = _ at dr
  conv => rhs; rw [dr, fderiv_eq_sum, Fin.sum_univ_succ]
  rw [show Axes.coord (0 : Fin 4) (X.cons 0 (X.tail x)) = 0 by rfl]
  rw [zero_smul, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  rfl

/-! ### Euler inverse -/

def eulerOp (c : ℝ) (a : W) (x : Pt) : ℂ :=
  (∑ i : Fin 3, x i.succ • pd i.succ a x) + c • a x

lemma euler_law (d c : ℝ) {a : W} (ha : COn ⊤ a h.unit) (n : ℕ) (hx : x ∈ h.cone) :
    eulerOp c (term h d n a) x = term h d n ((d+c) • a) x + term h d (n-1) a x := by
  have er := euler_rad (hat x) (rad x) ((smooth_term d n ha _ (by rwa [dilate_hat])).diff le_top)
  rw [dilate_hat, (ray_der d n a (Hub.hat_unit hx) hx.2).deriv, smul_smul,
    mul_div_cancel₀ _ hx.2.ne'] at er
  rw [eulerOp, er]
  simp only [term_mem _ _ _ hx, nextR, Pi.smul_apply]
  module

def eulerRule (d c : ℝ) : Rule where
  op := eulerOp c
  ind a := (d+c) • a
  q := 1
  r := 0
  bulk a := (d+c)⁻¹ • a
  res a := (1 - (d+c)*(d+c)⁻¹) • a
  zone x := {hat x}

lemma regular_c {a : ℋ W} (ha : Regular G h.unit a) (c : ℝ) :
    Regular G h.unit (c • a) :=
  (Regular.fixed c).smul ha

lemma eqOn_c {a : W} {S : Set Pt} (ha : EqOn a 0 S) (c : ℝ) :
    EqOn (c • a) 0 S :=
  fun x hx => by simp [ha hx]

lemma euler_works (G : Gauge) (h : Hub) (d c : ℝ) : (eulerRule d c).Works G h d where
  add {a b} ha hb x hx := by
    have sum (i : Fin 4) : pd i (a+b) x = pd i a x + pd i b x :=
      pd_add i ((ha x hx).diff le_top) ((hb x hx).diff le_top)
    simp only [eulerRule, eulerOp, sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  scale a s x := by
    simp only [eulerRule, eulerOp, pd_const_real_smul, Pi.smul_apply, smul_add,
      Finset.smul_sum, smul_comm _ s]
  law ha n x hx := by
    simpa only [eulerRule, one_smul, zero_smul, add_zero] using euler_law d c ha n hx
  lead ha y _ := by
    simp only [eulerRule, Pi.smul_apply, one_mul, smul_smul]
    constructor
    · rw [sub_smul, one_smul, sub_sub_cancel]
    · by_cases hz : d+c = 0
      · rw [hz, zero_mul, zero_smul]
      · rw [mul_inv_cancel₀ hz, sub_self, mul_zero, zero_smul]
  regular ha := ⟨regular_c ha _, regular_c ha _⟩
  hat_mem _ := rfl
  locality ha := ⟨eqOn_c ha _, eqOn_c ha _⟩

end Logs
end

section
namespace Logs

/-!
## Integer-degree Laplacian inverse

Uses the angular Green operators from `Calc.Sphere.Green` (including at
resonant degrees). Regularity and bounds pass under the compact Spin
integrals. The polar identity gives exactly the quadratic Rule.
-/

open Spin Gauge

variable {G : Gauge} {h : Hub} {d : ℝ} {x : Pt}

def cut (a : W) (t : ℝ) (y : X 3) := a (X.cons t y)

def zone (h : Hub) (x : Pt) : Set Pt := {y ∈ h.unit | y 0 = x 0}

lemma cons_unit (hx : x ∈ h.cyl) {y : X 3} (hy : y ∈ shell 3) :
    X.cons (x 0) y ∈ h.unit := ⟨hx, hy⟩

lemma cut_cOn (hx : x ∈ h.unit) {a : W} (ha : COn ⊤ a h.unit) :
    COn 2 (cut a (x 0)) (shell 3) :=
  fun _ hy => ((ha _ (cons_unit hx.1 hy)).lower le_top).slice

def average (K : Kernel) (a : W) : W :=
  fun x => K.eval (fun p => a (actT p x))

lemma act_mem' (hx : x ∈ h.unit) {p : X 4} (hp : p ∈ shell 4) : actT p x ∈ h.unit :=
  cons_unit hx.1 (act_mem hp (show X.tail x ∈ shell 3 from hx.2))

lemma average_local (K : Kernel) {a : W} (ha : EqOn a 0 (zone h x)) :
    EqOn (average K a) 0 (zone h x) := by
  intro y hy
  have eq : EqOn (fun p => a (actT p y)) (fun _ => 0) (shell 4) :=
    fun _ hp => ha ⟨act_mem' hy.1 hp, hy.2⟩
  rw [average, K.eval_congr eq]
  simp [Kernel.eval]

lemma evenly_integral {a : ℋ W} (ha : Evenly G h.unit a)
    (μ : Measure (X 4)) [IsFiniteMeasure μ] (supp : ∀ᵐ p ∂μ, p ∈ shell 4) :
    Evenly G h.unit (fun x => ∫ p, a (actT p x) ∂μ) := by
  let f : Pt × X 4 → Pt := fun z => actT z.2 z.1
  have hf : Regular G (h.unit ×ˢ shell 4) f := by
    apply Regular.inside _ ((h.compact_barrel 1).prod (isCompact_shell _))
    · intro z _
      unfold CAt f actT
      fun_prop
    · exact fun z hz => ⟨h.barrel_mem hz.1.1 hz.1.2.le, hz.2⟩
  have hm : MapsTo f (h.unit ×ˢ shell 4) h.unit :=
    fun _ hz => act_mem' hz.1 hz.2
  have joint := ha.comp hf.estimates (Ev.const_iff.mpr hm)
  intro x hx
  have both (p : ℋ (X 4)) (hp : Ev (p ∈ shell 4)) := joint (x, p) (hx.and hp)
  refine Sym.mono (s := μ.real univ * 1) ?_ (Dom.const _)
  apply sym_integral_compact_measure (s := shell 4) (f := fun x p => a (actT p x))
  · exact Ev.const_iff.mpr (isCompact_shell 4)
  · exact Ev.const_iff.mpr inferInstance
  · exact Ev.const_iff.mpr supp
  · exact fun p hp => (both p hp).uc
  · intro p hp
    have fit : G.Fits ⊤ (fun y => (y, p)) x (fun _ => 1) (fun _ => 1) := by
      have he : (fun _ : Fin 4 ⊕ Fin 4 => (1 : ℝ)) =
          Sum.elim (fun _ => 1) (fun _ => 1) := by funext i; cases i <;> rfl
      rw [he]
      exact Fits.id.prodMk (Fits.const p)
    exact (both p hp).comp (f := fun y => (y, p)) fit

lemma regular_average (K : Kernel) {a : ℋ W} (ha : Regular G h.unit a) :
    Regular G h.unit (average K a) := by
  constructor
  · exact (evenly_integral ha.estimates K.pos K.ae_pos).sub
      (evenly_integral ha.estimates K.neg K.ae_neg)
  · evt [ha.smooth] with h
    exact (evenly_integral h K.pos K.ae_pos).sub (evenly_integral h K.neg K.ae_neg)

def bulk (l : ℕ) (a : W) : W :=
  (4 : ℝ) • average (green (2*l)).2 a

def resPart (l : ℕ) (d : ℝ) (a : W) : W :=
  (2*d+1)⁻¹ • average (green (2*l)).1 a

def indicial (l : ℕ) (a : W) (x : Pt) : ℂ :=
  angShift l (cut a (x 0)) (X.tail x)

lemma cut_back (a : W) (x : Pt) : cut a (x 0) (X.tail x) = a x := by simp [cut]

lemma cut_bulk (l : ℕ) (a : W) (t : ℝ) :
    cut (bulk l a) t = angSolve l (cut a t) := rfl

lemma cut_resPart (l : ℕ) (d : ℝ) (a : W) (t : ℝ) :
    cut (resPart l d a) t = fun y => (2*d+1)⁻¹ • angProj l (cut a t) y := rfl

lemma leading (l : ℕ) (ne : 2*d+1 ≠ 0) {a : W} (ha : COn ⊤ a h.unit) (hx : x ∈ h.unit) :
    indicial l (bulk l a) x = a x - (2*d+1) • resPart l d a x ∧
      indicial l (resPart l d a) x = 0 := by
  have hy : X.tail x ∈ shell 3 := hx.2
  have hc := cut_cOn hx ha
  constructor
  · rw [indicial, cut_bulk, shift_angSolve _ hc hy, cut_back,
      ← cut_back (resPart _ _ _) x, cut_resPart, smul_smul, mul_inv_cancel₀ ne, one_smul]
  · rw [indicial, cut_resPart, angShift,
      angLap_const_smul _ (cOn_angProj l hc _ hy),
      smul_comm (angEig _ _) (2*d+1)⁻¹, ← smul_add, ← angShift,
      shift_angProj _ hc hy, smul_zero]

/-! ### Laplacian rule -/

def lap (a : W) (x : Pt) : ℂ :=
  rad x ^ 2 • ∑ i : Fin 3, pd i.succ (pd i.succ a) x

lemma pd2_cut {a : W} (ha : COn ⊤ a h.cone) {t : ℝ} {y : X 3} (hx : X.cons t y ∈ h.cone)
    (i : Fin 3) : pd i (pd i (cut a t)) y = pd i.succ (pd i.succ a) (X.cons t y) := by
  rw [← pd_slice i ((ha _ hx).pd i.succ le_top).diff1]
  have cont : Continuous (X.cons (d := 3) t) := by fun_prop
  apply pd_congr
  filter_upwards [cont.continuousAt.eventually (h.open_cone.eventually_mem hx)] with z hz
  exact pd_slice i ((ha _ hz).diff le_top)

lemma lap_ray {a : W} (ha : COn ⊤ a h.cone) (hx : x ∈ h.unit) {r : ℝ} (hr : 0 < r) :
    lap a (dilate r x) =
      r ^ 2 • (deriv (deriv (fun s => a (dilate s x))) r +
        (2 / r) • deriv (fun s => a (dilate s x)) r) +
      angLap (fun y => cut a (x 0) (r • y)) (X.tail x) := by
  rw [lap, rad_dilate hr.le, hx.2, mul_one]
  have hc := (Hub.dilate_cone hr).mpr (unit_mem hx)
  unfold dilate at hc ⊢
  have reg : CAt 2 (cut a (x 0)) (r • X.tail x) := ((ha _ hc).lower le_top).slice
  simp only [← pd2_cut ha hc]
  rw [lap_polar hr.ne' hx.2 reg, show ((3 : ℕ) : ℝ)-1 = 2 by norm_num, smul_add, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  rfl

lemma term_ang (d : ℝ) (n : ℕ) {a : W} (ha : COn ⊤ a h.unit)
    (hx : x ∈ h.unit) {r : ℝ} (hr : 0 < r) :
    angLap (fun y => cut (term h d n a) (x 0) (r • y)) (X.tail x) =
      weightR d n r • angLap (cut a (x 0)) (X.tail x) := by
  have hc := (Hub.dilate_cone hr).mpr (unit_mem hx)
  unfold dilate at hc
  have reg : CAt 2 (cut (term h d n a) (x 0)) (r • X.tail x) :=
    ((smooth_term d n ha _ hc).lower le_top).slice
  have hy : X.tail x ∈ shell 3 := hx.2
  have ca := cut_cOn hx ha _ hy
  rw [← angLap_const_smul _ ca]
  apply angLap_congr hy
  · exact reg.chain (f := fun y => r • y) (by unfold CAt; fun_prop)
  · exact (CAt.const _).smul ca
  · filter_upwards [self_mem_nhdsWithin] with y hyy
    exact term_ray d n _ (cons_unit hx.1 hyy) hr

def radial2 (d : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ((d * (nextR d n r / r) + nextR d (n-1) r / r) * r - nextR d n r * 1) / r ^ 2

lemma radial2_eq (d : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (radial2 d n r + (2/r) * (nextR d n r / r)) =
      d * (d+1) * weightR d n r + (2*d+1) * weightR d (n-1) r + weightR d (n-2) r := by
  unfold radial2
  field_simp
  simp only [nextR, show n-1-1 = n-2 by omega]
  ring

lemma term_deriv2 (d : ℝ) (n : ℕ) (a : W) (hx : x ∈ h.unit) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s => term h d n a (dilate s x))) r =
      radial2 d n r • a x := by
  have hn := ((weightR_der d n hr).const_mul d).add (weightR_der d (n-1) hr)
  have hd : HasDerivAt (fun s => nextR d n s / s) (radial2 d n r) r :=
    hn.div (hasDerivAt_id' _) hr.ne'
  apply HasDerivAt.deriv
  apply (hd.smul_const _).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  exact (ray_der _ _ _ hx hs).deriv

lemma lap_law_ray (l : ℕ) (eig : angEig 3 l = d * (d+1)) (n : ℕ)
    {a : W} (ha : COn ⊤ a h.unit) (hx : x ∈ h.unit) {r : ℝ} (hr : 0 < r) :
    lap (term h d n a) (dilate r x) =
      term h d n (indicial l a) (dilate r x)
        + (2*d+1) • term h d (n-1) a (dilate r x) + term h d (n-2) a (dilate r x) := by
  rw [lap_ray (smooth_term _ _ ha) hx hr,
    term_deriv2 d n a hx hr, (ray_der d n a hx hr).deriv, term_ang d n ha hx hr,
    smul_smul (2/r), ← add_smul, smul_smul, radial2_eq d n hr]
  simp only [term_ray _ _ _ hx hr, indicial, angShift, cut_back, eig]
  module

def level (d : ℝ) : ℕ := Classical.epsilon fun l => angEig 3 l = d * (d+1)

lemma parameters (int : ∃ m : ℤ, d = m) :
    angEig 3 (level d) = d * (d+1) ∧ 2*d+1 ≠ 0 := by
  obtain ⟨m, rfl⟩ := int
  constructor
  · apply Classical.epsilon_spec (p := fun l => angEig 3 l = m * (m+1 : ℝ))
    cases m with
    | ofNat n =>
      refine ⟨n, ?_⟩
      change angEig 3 n = ((n : ℤ) : ℝ) * ((n : ℤ) + 1 : ℝ)
      simp only [angEig, Nat.cast_ofNat, Int.cast_natCast]
      ring
    | negSucc n =>
      refine ⟨n, ?_⟩
      simp only [angEig, Nat.cast_ofNat, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      ring
  · exact_mod_cast (by omega : 2*m+1 ≠ 0)

def lapRule (h : Hub) (d : ℝ) : Rule where
  op := lap
  ind := indicial (level d)
  q := 2*d+1
  r := 1
  bulk := bulk (level d)
  res := resPart (level d) d
  zone := zone h

lemma lap_works (G : Gauge) (h : Hub) (int : ∃ m : ℤ, d = m) :
    (lapRule h d).Works G h d where
  add {a b} ha hb x hx := by
    change lap (a+b) x = lap a x + lap b x
    rw [lap, lap, lap, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      pds_add [i.succ, i.succ] ((ha x hx).lower le_top) ((hb x hx).lower le_top)
  scale a s x := by
    change lap (s • a) x = s • lap a x
    rw [lap, lap, smul_comm s, Finset.smul_sum (r := s)]
    simp only [pd_const_real_smul, Pi.smul_apply]
  law ha n x hx := by
    simpa only [lapRule, dilate_hat, one_smul] using
      lap_law_ray _ (parameters int).1 n ha (Hub.hat_unit hx) hx.2
  lead ha _ hx := leading _ (parameters int).2 ha hx
  regular ha :=
    ⟨regular_c (regular_average _ ha) _, regular_c (regular_average _ ha) _⟩
  hat_mem hx := ⟨Hub.hat_unit hx, rfl⟩
  locality ha :=
    ⟨eqOn_c (average_local _ ha) _, eqOn_c (average_local _ ha) _⟩

end Logs
end

-- end internal

open Logs -- internal

public section

/-! ## Inversion results -/

/-- Primitive for Euler plus a constant. -/
def primE (h : Hub) (d c : ℝ) (u : W) : W := /-impl-/
  (eulerRule d c).primitive h d u

/-- Primitive for radial-square times Laplacian. -/
def primLap (h : Hub) (d : ℝ) (u : W) : W := /-impl-/
  (lapRule h d).primitive h d u

variable {G : Gauge} {h : Hub} {d : ℝ} {u : ℋ W}

/-- Euler plus constant: solve, preserving ray-wise vanishing. -/
theorem Logs.primitive (hu : Logs G h d u) (c : ℝ) :
    Logs G h d (primE h d c u) ∧
    Ev (let v := primE h d c u
        ∀ x ∈ h.cone,
          (∑ i : Fin 3, x i.succ • pd i.succ v x) + c • v x = u x ∧
          ((∀ s : ℝ, 0 < s → u (dilate s x) = 0) → v x = 0)) := /-impl-/ by
  obtain ⟨hl, he⟩ := Rule.primitive_spec (euler_works G h d c) hu
  refine ⟨hl, ?_⟩
  evt [he]
  intro v x hx
  refine ⟨(he x hx).1, fun van => (he x hx).2 ?_⟩
  rintro _ rfl s hs
  have e : dilate s (hat x) = dilate (s / rad x) x := by
    calc
      _ = dilate (s / rad x * rad x) (hat x) := by rw [div_mul_cancel₀ _ hx.2.ne']
      _ = _ := by rw [dilate_mul, dilate_hat]
  rw [e]
  exact van _ (div_pos hs hx.2)

/-- Laplacian: solve at integral degree, preserving time-slice vanishing. -/
theorem Logs.primitiveLap (hu : Logs G h d u) (int : ∃ m : ℤ, d = m) :
    Logs G h d (primLap h d u) ∧
    Ev (let v := primLap h d u
        ∀ x ∈ h.cone,
          rad x ^ 2 • (∑ i : Fin 3, pd i.succ (pd i.succ v) x) = u x ∧
          ((∀ y ∈ h.cone, y 0 = x 0 → u y = 0) → v x = 0)) := /-impl-/ by
  obtain ⟨hl, he⟩ := Rule.primitive_spec (lap_works G h int) hu
  refine ⟨hl, ?_⟩
  evt [he]
  intro v x hx
  refine ⟨(he x hx).1, fun van => (he x hx).2 ?_⟩
  intro y hy s hs
  exact van _ ((Hub.dilate_cone hs).mpr (unit_mem hy.1)) hy.2

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
