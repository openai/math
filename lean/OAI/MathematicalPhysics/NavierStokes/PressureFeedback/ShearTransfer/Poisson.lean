module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
public import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Arctan
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Tactic.LinearCombination

/-!
# Poisson anomaly

Classically, the kernel `v / (u² + v²)` concentrates a mass π as v tends to zero
through positive values. In our application we want to extrapolate this by
sampling v only in a fixed octave.

We work in 𝓡. Let width and centre be respectively s h and d h;
extrapolate from h ∈ [1/2,1] to h = 0 by a quadrature exact on Tate
functions of h. The resulting *density*, supported at the octave
scale max(‖s‖, ‖d‖), has mass π. It has vanishing moments of all positive
orders, so it tests as π times point evaluation even on functions Tate
only at this scale (`Tester.reproduces`). No limit v → 0 is needed.
Naturally we let the kernel be a linear combination of even and odd
parts, with coefficients analytic in h and the odd one vanishing at 0
(then the mass is π times the even coefficient at 0).

This is the positive-speed case of Paper III §RL.o.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ShearTransfer.Poisson
open Analysis.AsymptoticField Set IsUltrametricDist

variable [Scale] {v : 𝓡} {f : 𝓡 → 𝓡}

open scoped FastCol

theorem denom (hv : 0 < v) (u : 𝓡) : 0 < u^2 + v^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hv _)

theorem norm_denom (u v : 𝓡) :
    ‖u^2 + v^2‖ = max (‖u‖^2) (‖v‖^2) := by
  rw [um_add_nonneg (sq_nonneg _) (sq_nonneg _), norm_pow, norm_pow]

private theorem disc_recip {u v s t : 𝓡} (h : max ‖s‖ ‖t‖ ≤ max ‖u‖ ‖v‖) :
    Disc (fun z => ((u + s * z)^2 + (v + t * z)^2)⁻¹) := by
  refine Disc.inv_of_norm_le (by fun_prop) fun z hz => ?_
  rw [norm_denom, mul_zero, add_zero, mul_zero, add_zero, norm_denom]
  trop

theorem tate_recip {u v s t : 𝓡} (h : max ‖s‖ ‖t‖ < max ‖u‖ ‖v‖) :
    IsTate (fun z => ((u + s * z)^2 + (v + t * z)^2)⁻¹) := by
  have p : 0 < max ‖u‖ ‖v‖ := (by positivity : 0 ≤ max ‖s‖ ‖t‖).trans_lt h
  obtain ⟨a, l, r⟩ := exists_between ((div_lt_one p).mpr h)
  have p' := lt_of_le_of_lt (by positivity) l
  obtain ⟨x, rfl⟩ := NormSurj.exists_eq (K := 𝓡) p'
  have hs : max ‖s / x‖ ‖t / x‖ ≤ max ‖u‖ ‖v‖ := by trop [l, p, p']
  have n := norm_pos_iff.mp p'
  simpa only [← mul_assoc, div_mul_cancel₀ _ n] using disc_recip hs x r

private theorem catan_zero : catan 0 = 0 := intervalIntegral_same ..

private theorem catan_disc : Disc catan := by
  have n : NearlyInternal (fun y : 𝓡 => (1 + y^2)⁻¹) :=
    ((NearlyInternalOn.const _).add (NearlyInternalOn.id.pow 2)).inv fun y _ => by positivity
  have d : Disc (fun z : 𝓡 => (1 + (0 + z * 1)^2)⁻¹) := by
    simpa [add_comm] using disc_recip (u := 0) (v := 1) (s := 1) (t := 0) (by simp)
  unfold catan
  simpa only [mul_one, zero_add] using
    Disc.primitive (t := 0) (d := 1) d ordConnected_univ n (mem_univ 0)
      (fun _ _ => mem_univ _)

private theorem symmetrize {R : 𝓡} (hf : NearlyInternal f) :
    intervalIntegral (-R) R f = intervalIntegral 0 R (fun x => f (-x) + f x) := by
  have n {U} := hf.mono (subset_univ U)
  rw [intervalIntegral_add (hf.after NearlyInternalOn.id.neg) n,
    intervalIntegral_comp_neg n, neg_zero, ← intervalIntegral_symm n,
    intervalIntegral_add_adjacent n n]

/-- Linear combination of Poisson and conjugate kernels. -/
def kernel (v a b u : 𝓡) := (v * a + u * b) / (u^2 + v^2)

private theorem intervalIntegral_kernel (hv : 0 < v) {R : 𝓡} (hr : 0 < R) (a b : 𝓡) :
    intervalIntegral (-R) R (kernel v a b) = (cpi - 2 * catan (v / R)) * a := by
  have ni : NearlyInternal (kernel v a b) := by
    unfold kernel NearlyInternal
    fun_prop (disch := exact fun x _ => (denom hv x).ne')
  have n : NearlyInternal (fun u => 2 * a * catan (v⁻¹ * u)) :=
    (NearlyInternalOn.const _).mul
      (catan_regular.ni.after ((NearlyInternalOn.const _).mul NearlyInternalOn.id))
  rw [symmetrize ni, intervalIntegral_eq_sub_of_deriv ordConnected_univ n _ (mem_univ _) (mem_univ _)]
  · rw [mul_zero, catan_zero]
    have e := catan_add_pos (add_pos (mul_pos (inv_pos.mpr hv) hr) (div_pos hv hr))
    rw [show v⁻¹ * R * (v / R) = 1 by field_simp, sub_self, zero_div, catan_zero] at e
    linear_combination (2 * a) * e
  · intro x _
    refine (((catan_deriv _).comp x ((hasDerivAt_id' x).const_mul v⁻¹)).const_mul _).congr_deriv ?_
    rw [kernel, kernel, neg_sq]
    field_simp
    ring

/-! ### Extrapolation density -/

/-- Width s h, centre d h; integration on [-R,R]. -/
structure Tester where
  s : 𝓡
  d : 𝓡
  pos : 0 < s
  R : 𝓡
  rp : 0 < R
  tiny : max ‖s‖ ‖d‖ < ‖R‖

/-- Even and odd kernel weights on the unit h-disc. -/
structure Weight where
  a : 𝓡 → 𝓡
  b : 𝓡 → 𝓡
  ta : IsTate a
  tb : IsTate b
  bz : b 0 = 0

namespace Tester

variable (t : Tester) (w : Weight)

/-- Kernel at distance u from the centre. -/
def K (u h : 𝓡) := kernel (t.s * h) (w.a h) (w.b h) u

open Quad

/-- Extrapolation of the shifted kernel. Far out, the kernel is Tate and
the density zero. At octave scale a singularity obstructs this argument. -/
def density (u : 𝓡) := origin.apply fun h => t.K w (u - t.d * h) h

variable {h : 𝓡}

theorem vpos (hh : h ∈ Quad.sample) : 0 < t.s * h :=
  mul_pos t.pos (lt_of_lt_of_le (by norm_num) hh.1)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U H : X → 𝓡} {S : Set X}

theorem niK (hu : NearlyInternalOn U S) (hh : NearlyInternalOn H S) (m : MapsTo H S Quad.sample) :
    NearlyInternalOn (fun x => t.K w (U x) (H x)) S := by
  have v := (NearlyInternalOn.const t.s).mul hh
  exact ((v.mul ((Quad.ni_sample w.ta).comp hh m)).add
      (hu.mul ((Quad.ni_sample w.tb).comp hh m))).div
    ((hu.pow 2).add (v.pow 2)) fun _ hx => (denom (t.vpos (m hx)) _).ne'

end

theorem joint {U : Set 𝓡} :
    NearlyInternalOn (fun p => t.K w (p.1 - t.d * p.2) p.2) (U ×ˢ sample) :=
  t.niK w (by fun_prop) NearlyInternalOn.id.snd fun _ hp => hp.2

theorem ni {U : Set 𝓡} : NearlyInternalOn (t.density w) U := origin.ni_apply (t.joint w)

theorem off_tate {u z : 𝓡} (hz : max ‖t.s‖ ‖z‖ < ‖u‖) :
    IsTate (fun h => t.K w (u - z * h) h) := by
  have x := (IsTate.const u).sub ((IsTate.const z).mul IsTate.id)
  simp only [K, kernel, div_eq_mul_inv]
  refine (((IsTate.const _).mul .id).mul w.ta |>.add (x.mul w.tb)).mul ?_
  simpa only [zero_add, neg_mul, ← sub_eq_add_neg] using
    tate_recip (u := u) (v := 0) (s := -z) (t := t.s) (by trop)

theorem off {u : 𝓡} (hu : max ‖t.s‖ ‖t.d‖ < ‖u‖) : t.density w u = 0 := by
  rw [density, apply_origin (t.off_tate w hu)]
  simp [K, kernel, w.bz]

/-! ### Mass

We can drift the centre by d h: moving either far endpoint by
-d h, the edge integral extrapolates to zero.
-/

lemma slice {U} (hh : h ∈ sample) : NearlyInternalOn (fun u => t.K w u h) U :=
  t.niK w .id (.const _) fun _ _ => hh

/-- Extrapolated mass between moving endpoints. -/
def line (l r : 𝓡 → 𝓡) := origin.apply fun h =>
  intervalIntegral (l h) (r h) (fun u => t.K w u h)

lemma adjacent {l r m : 𝓡 → 𝓡} (hl : NearlyInternalOn l sample)
    (hr : NearlyInternalOn r sample) (hm : NearlyInternalOn m sample) :
    t.line w l r + t.line w r m = t.line w l m := by
  have n {a b : 𝓡 → 𝓡} (ha : NearlyInternalOn a sample) (hb : NearlyInternalOn b sample) :
      NearlyInternalOn (fun h => intervalIntegral (a h) (b h) (fun u => t.K w u h)) sample :=
    (t.niK w NearlyInternalOn.id.snd NearlyInternalOn.id.fst (fun _ hp => hp.1)).ci ha hb
  rw [line, line, line, ← origin.add (n hl hr) (n hr hm)]
  exact origin.congr fun _ hh => intervalIntegral_add_adjacent (t.slice w hh) (t.slice w hh)

lemma edge (x) (hx : ‖x‖ = ‖t.R‖) :
    t.line w (fun _ => x) (fun h => -(t.d * h) + x) = 0 := by
  let F y h := -(t.d * h) * t.K w (x + y * -(t.d * h)) h
  have n : NearlyInternalOn (Function.uncurry F) (uIcc 0 1 ×ˢ sample) :=
    NearlyInternalOn.mul
      (by fun_prop) (t.niK w (by fun_prop) NearlyInternalOn.id.snd fun _ hp => hp.2)

  -- Parameterize the edge affinely; at each y the integrand is Tate
  -- in h with a factor of h coming from the edge length.
  trans intervalIntegral 0 1 (fun y => origin.apply (F y))
  · rw [origin.intervalIntegral_swap n]
    refine origin.congr fun h hh => ?_
    rw [intervalIntegral_unit (t.slice w hh), add_sub_cancel_right]
    exact (intervalIntegral_smul (t.niK w (by fun_prop) (.const _) fun _ _ => hh) _).symm
  refine intervalIntegral_eq_zero_of_uIcc fun y hy => ?_
  have ty : IsTate (F y) := by
    rw [uIcc_of_le zero_le_one] at hy
    have u := norm_mono hy.1 hy.2
    simp only [F, mul_neg, ← sub_eq_add_neg, ← mul_assoc]
    exact (((IsTate.const _).mul .id).neg).mul (t.off_tate w (by trop [u, t.tiny, hx]))
  rw [apply_origin ty]
  simp [F]

lemma mass :
    intervalIntegral (-t.R) t.R (t.density w) = cpi * w.a 0 := by
  let l (_ : 𝓡) : 𝓡 := -t.R
  let r (_ : 𝓡) : 𝓡 := t.R
  let l' h := -(t.d * h) + -t.R
  let r' h := -(t.d * h) + t.R
  have n x : NearlyInternalOn (fun h => -(t.d * h) + x) sample := by fun_prop
  -- Interchange, then shift u to centre the kernel at 0.
  trans t.line w l' r'
  · unfold density
    rw [origin.intervalIntegral_swap (F := fun u h => t.K w (u - t.d * h) h) (t.joint w)]
    refine origin.congr fun h hh => ?_
    rw [← intervalIntegral_comp_add_left (c := -(t.d * h)) (t.slice w hh)]
    simp_rw [add_comm (-(t.d * h)), ← sub_eq_add_neg]
  -- Drop the edges; the centred integral is explicit.
  trans t.line w l r
  · rw [← zero_add (t.line ..), ← t.edge w _ (norm_neg t.R), t.adjacent w (.const _) (n _) (n _),
      ← t.adjacent w (.const _) (.const t.R) (n _), t.edge w _ rfl, add_zero]
  refine (origin.congr fun h hh => intervalIntegral_kernel (t.vpos hh) t.rp (w.a h) (w.b h)).trans ?_
  have ang : IsTate (fun h => catan (t.s * h / t.R)) := by
    simp_rw [mul_div_right_comm]
    exact catan_disc _ (by trop [t.tiny])
  rw [apply_origin (((IsTate.const _).sub ((IsTate.const _).mul ang)).mul w.ta),
    mul_zero, zero_div, catan_zero, mul_zero, sub_zero]

/-! ### Moments

Multiplying a density by x gives a new density, with mass zero.
This is simply reduction modulo the denominator: writing
u = x - d h, v = s h, we get

  (u + d h)(v a + u b) = v a' + u b' + (u² + v²) b.

The last term will extrapolate to b(0) = 0.
-/

/-- Update kernel weights for multiplication of a test by x. -/
def step : Weight where
  a h := t.d * h * w.a h - t.s * h * w.b h
  b h := t.d * h * w.b h + t.s * h * w.a h
  ta := .sub (.mul (.mul (.const _) .id) w.ta) (.mul (.mul (.const _) .id) w.tb)
  tb := .add (.mul (.mul (.const _) .id) w.tb) (.mul (.mul (.const _) .id) w.ta)
  bz := by simp

private theorem shiftK (u : 𝓡) (hh : h ∈ Quad.sample) :
    t.K w u h * (u + t.d * h) = t.K (t.step w) u h + w.b h := by
  unfold K kernel
  rw [div_mul_eq_mul_div, div_eq_iff (denom (t.vpos hh) _).ne', add_mul _ (w.b h),
    div_mul_cancel₀ _ (denom (t.vpos hh) _).ne']
  simp only [step]
  ring

theorem shift (x : 𝓡) : x * t.density w x = t.density (t.step w) x := by
  have n y : NearlyInternalOn (fun h => t.K y (x - t.d * h) h) sample :=
    t.niK y (by fun_prop) .id (fun _ hh => hh)
  have e := origin.add (n (t.step w)) (ni_sample w.tb)
  rw [apply_origin w.tb, w.bz, add_zero] at e
  rw [density, density, ← origin.const_mul x (n w), ← e]
  exact origin.congr fun h hh => by rw [← t.shiftK w _ hh, sub_add_cancel, mul_comm]

private theorem ni_poly {n} (hf : PolyFn n f) {U} : NearlyInternalOn f U := by
  obtain ⟨_, rfl⟩ := hf
  fun_prop

theorem poly {n} (hf : PolyFn n f) :
    intervalIntegral (-t.R) t.R (fun x => f x * t.density w x) = f 0 * (cpi * w.a 0) := by
  induction n generalizing w f with
  | zero =>
    rw [hf.eq_zero, intervalIntegral_const_mul (t.ni w), t.mass]
  | succ n ih =>
    obtain ⟨a, g, hg, rfl⟩ := hf.succ
    simp only [smul_eq_mul, add_mul, mul_comm _ (g _), mul_assoc, t.shift,
      mul_zero, zero_add]
    rw [intervalIntegral_add ((ni_poly hg).mul (t.ni _))
      ((NearlyInternalOn.const _).mul (t.ni _)), ih _ hg,
      intervalIntegral_const_mul (t.ni w), t.mass]
    simp [step]

open Topology Filter

private theorem rescale {r : 𝓡} (hr : 0 < ‖r‖) (hf : IsTate (fun z => f (r * z)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ n p, PolyFn n p ∧ f 0 = p 0 ∧ ∀ y, ‖y‖ ≤ ‖r‖ → ‖f y - p y‖ ≤ ε := by
  obtain ⟨n, p, hp, e⟩ := hf ε he
  refine ⟨n + 1, _, ((hp.rescale r⁻¹).mono (by omega)).add
    ((PolyFn.const (f 0 - p 0)).mono (by omega)), by simp, fun y hy => ?_⟩
  rw [← sub_sub]
  apply um_sub
  · simpa only [mul_inv_cancel_left₀ (norm_pos_iff.mp hr)] using e (r⁻¹ * y) (by trop)
  · simpa using e 0 (by simp)

/-- Reproduction formula: uniform approximation by polynomials
on the support disc suffices. -/
theorem reproduces {r : 𝓡} (hr : max ‖t.s‖ ‖t.d‖ ≤ ‖r‖)
    (hf : NearlyInternalOn f (uIcc (-t.R) t.R)) (ha : IsTate (fun z => f (r * z))) :
    intervalIntegral (-t.R) t.R (fun x => f x * t.density w x) = f 0 * (cpi * w.a 0) := by
  obtain ⟨M, hm, b⟩ := (kSet_uIcc (a := -t.R) (b := t.R)).exists_bound (t.ni w)
  let D (ε : ℝ) := ‖t.R - -t.R‖ * (ε * M)
  have lim : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    simpa [D] using ((show Continuous D by unfold D; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto lim ?_))
  filter_upwards [self_mem_nhdsWithin] with ε he
  have pos := (norm_pos_iff.mpr t.pos.ne').trans_le ((le_max_left ..).trans hr)
  obtain ⟨_, p, hp, p0, e⟩ := rescale pos ha he
  rw [p0, ← t.poly w hp, ← intervalIntegral_sub (hf.mul (t.ni _)) ((ni_poly hp).mul (t.ni _))]
  simp_rw [← sub_mul]
  refine norm_intervalIntegral_le ((hf.sub (ni_poly hp)).mul (t.ni _)) fun x hx => ?_
  rcases lt_or_ge ‖r‖ ‖x‖ with h | h
  · rw [t.off w (hr.trans_lt h), mul_zero, norm_zero]
    exact mul_nonneg (le_of_lt he) hm
  rw [norm_mul]
  exact mul_le_mul (e _ h) (b x hx) (norm_nonneg _) (le_of_lt he)

/-- Extrapolate in width under the integral sign. -/
theorem extrapolate {r : 𝓡} (hr : max ‖t.s‖ ‖t.d‖ ≤ ‖r‖)
    (hf : NearlyInternalOn f (uIcc (-t.R) t.R)) (ha : IsTate (fun z => f (r * z))) :
    origin.apply (fun h => intervalIntegral (-t.R) t.R (fun x => f x * t.K w (x - t.d * h) h))
      = f 0 * (cpi * w.a 0) := by
  rw [← t.reproduces w hr hf ha,
    ← origin.intervalIntegral_swap (F := fun x h => f x * t.K w (x - t.d * h) h)
      (hf.liftLeft.mul (t.joint w))]
  exact intervalIntegral_congr fun _ hx => origin.const_mul _ ((t.joint w).holdLeft hx)

end Tester
end PressureFeedback.ShearTransfer.Poisson

end

end OAI.MathematicalPhysics.NavierStokes
