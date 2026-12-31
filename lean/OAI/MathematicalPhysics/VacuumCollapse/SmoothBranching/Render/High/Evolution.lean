module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Corrected energies and patch response

We use formal para generators on the full torus. The perturbative
criterion includes finiteness of ordinary energy prices, so we have
a canonical trajectory primitive simultaneously on the levels of interest.
Using corrected energy, we obtain bounds independent of those prices.
We also prove a comparison principle for energies of transported observables
using **static** corrections; cf. V.D11.

As in V.C2 the high parametrix uses the full para evolution and a
split by sign. In `Page.response` we take as well a post-correction on
the terminal state (elliptic improvement). We have the identity
`L response = id - miss`. The defect will be estimated on weak sequences
using positive damping and the microlocal energy argument.

Contents:

* `Stable` (upgraded prices) from tests; `Stable.movie_compare`
  for weak transport, here quantitative.
* `Efficient.movie`: comparison up to infinitesimals on weak sequences.
* Endpoints. `Active`: operator bounds and efficient evolution,
  implying bounds and identity for `response`/`miss`.
  `Nominal`: unperturbed hypotheses on a page. With `Tested`
  (always holds when unchanged) yields `Active` even at neighboring
  levels.
* `SqNominal.endpoints`: cube estimates if the operator families in
  the construction vary well.
* `Tested.lip`: corresponding Lipschitz bound, for the changes measured
  in operator norms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll RealArith

section

open Micro Set Filter
open scoped Topology FastInstances Micro.FastC

/-- Real quadratic form. -/
def energy (A : Endo) (u : Wave) : ℝ := (pair u (A u)).re

variable {A : Endo} {u : Wave}

lemma energy_add (A B : Endo) (u : Wave) :
    energy (A+B) u = energy A u + energy B u := by
  rw [energy, LinearMap.add_apply, pair_add_right, Complex.add_re]
  rfl

/-- The Sobolev energy observable. -/
abbrev meter (s : ℝ) : Endo := weightOp (vsob (2*s))

variable {s τ M r : ℝ}

lemma pair_meter (s : ℝ) (x y : Wave) :
    pair x (meter s y) = wpair (vsob s) x y := by
  rw [meter, pair_weightOp, two_mul, vsob_add, wpair_eq]

lemma energy_meter (hx : Fits (vsob s) u) :
    energy (meter s) u = wnorm (vsob s) u ^ 2 := by
  rw [energy, pair_meter, hx.energy_eq]

lemma energy_bound (ha : Bd (vsob s) (vsob (-s)) A M)
    (hx : Ball (vsob s) u r) :
    |energy A u| ≤ M * r ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [sq, mul_left_comm]
  exact Ball.pair_le (by simpa only [vsob_neg, inv_inv]) (ha.ap hx)

lemma eb_meter (s : ℝ) (G : Endo) (x : Wave) :
    eb G (meter s) x = 2 * (wpair (vsob s) x (G x)).re := by
  rw [eb, pair_meter, pair_meter, ← conj_wpair, Complex.conj_re, two_mul]

lemma maps_meter : Maps (vsob s) (vsob (-s)) (meter s) := by
  have h := (bd_weightOp (vsob (I := Pol) (n := 4) (2*s)) (vsob (-s))).maps
  rwa [← vsob_add, show -s+2*s=s by ring] at h

variable {G : Endo} {T : Set ℝ} {y : ℝ → Wave} {t : ℝ}

private lemma derivative_time (hT : Convex ℝ T)
    (hd : PathDerivOn T y (fun t => G (y t)))
    (hy : FitsOn T (vsob s) y) (hg : FitsOn T (vsob s) (fun t => G (y t)))
    (h : Maps (vsob s) (vsob (-s)) A) (ht : t ∈ T) :
    HasDerivWithinAt (fun t => energy A (y t)) (eb G A (y t)) T t := by
  have e := hd.pair (w := vsob (-s)) hT (h.path hd hT hg)
    (by simpa only [vsob_neg, inv_inv]) ((MapsOn.const h).ap hg) ht
    (by simpa only [vsob_neg, inv_inv] using hy.fits ht)
    (h.ap (hy.fits ht))
  exact deriv_re e

/-- A regular path of observables with specified derivative. -/
structure Movie (s : ℝ) (T : Set ℝ) (A B : ℝ → Endo) : Prop where
  deriv : EntryDerivOn T A B
  maps : MapsOn T (vsob s) (vsob (-s)) A
  dmaps : MapsOn T (vsob s) (vsob (-s)) B

lemma Movie.derivative {A B : ℝ → Endo} (h : Movie s T A B) (hT : Convex ℝ T)
    (hx : Fits (vsob s) u) (ht : t ∈ T) :
    HasDerivWithinAt (fun t => energy (A t) u) (energy (B t) u) T t := by
  have hc := PathDerivOn.const T u
  have hd := h.deriv.apply hT h.maps h.dmaps hc (.const hx) .zero
  rw [map_zero, add_zero] at hd
  have e := hc.pair (w := vsob (-s)) hT hd .zero (h.dmaps.ap (.const hx)) ht
    (by simpa only [vsob_neg, inv_inv]) ((h.maps.maps ht).ap hx)
  rw [Pi.zero_apply, pair_zero_left, zero_add] at e
  exact deriv_re e

/-! ## Price upgrade -/

private lemma growth {a b K : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, g t ≤ K * f t) :
    f b ≤ Real.exp (K * (b-a)) * f a := by
  let F t := Real.exp (K * (b-t)) * f t
  have hd' (t) (ht : t ∈ Icc a b) : HasDerivWithinAt F
      (Real.exp (K * (b-t)) * (g t - K * f t)) (Icc a b) t := by
    have hi := (hasDerivAt_id' t).hasDerivWithinAt (s := Icc a b)
    apply ((((hi.const_sub b).const_mul K).exp).mul (hd t ht)).congr_deriv
    ring
  have hm : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) _
      (fun t ht => (hd' t (interior_subset ht)).mono interior_subset)
    · intro t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (h t (interior_subset ht)))
    · exact fun t ht => (hd' t ht).continuousWithinAt
  simpa [F] using hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Upper bound for nominal energy rates. -/
def RateBound (s : ℝ) (G : Endo) (M : ℝ) : Prop :=
  ∀ u, Fits (vsob (s+1)) u → ∀ r, Ball (vsob s) u r →
    eb G (meter s) u ≤ M * r ^ 2

lemma RateBound.finitePrice (h : RateBound s G M) : FinitePrice s G := by
  refine ⟨max (M / 2) 0, le_max_right .., fun u hu => ?_⟩
  have e := h _ (hu.fits _) _ (hu.fits (vsob s)).self
  rw [eb_meter, ← (hu.fits _).energy_eq] at e
  exact le_trans (by linarith only [e])
    (mul_le_mul_of_nonneg_right (le_max_left ..) (hu.fits _).energy_nonneg)

def cost (M : ℝ) : ℝ := 2 * Real.exp (2 * (M+1))

lemma cost_pos (M : ℝ) : 0 < cost M := by unfold cost; positivity

variable {G₀ : Endo} {a b : ℝ}

private lemma energy_range (hτ : τ ≤ 1/2) (hC : Bd (vsob s) (vsob (-s)) A τ)
    (hx : Fits (vsob s) u) :
    energy (meter s + A) u ∈ Icc ((1/2) * wnorm (vsob s) u ^ 2)
      (2 * wnorm (vsob s) u ^ 2) := by
  have h := abs_le.mp ((energy_bound hC hx.self).trans
    (mul_le_mul_of_nonneg_right hτ (sq_nonneg _)))
  rw [energy_add, energy_meter hx]
  constructor <;> linarith only [h.1, h.2, sq_nonneg (wnorm (vsob s) u)]

private lemma upgrade (hc : Corrects s τ G₀ G (meter s))
    (hm : RateBound s G₀ M) (hM : 0 ≤ M) (hτ : τ ≤ 1/2)
    (hg : Maps (vsob (s+1)) (vsob s) G)
    (hab : a ≤ b) (hl : b-a ≤ 1)
    (hd : PathDerivOn (Icc a b) y (fun t => G (y t)))
    (hy : FitsOn (Icc a b) (vsob (s+1)) y)
    (hx : Ball (vsob s) (y a) r) :
    Ball (vsob s) (y b) (cost M * r) := by
  obtain ⟨C, hC, h⟩ := hc
  have hy' : FitsOn (Icc a b) (vsob s) y :=
    hy.wmono (vsob_mono (le_add_of_nonneg_right zero_le_one))
  have hF (t) (ht : t ∈ Icc a b) :=
    derivative_time (convex_Icc ..) hd hy' ((MapsOn.const hg).ap hy)
      (maps_meter.add hC.maps) ht
  let K := 2 * (M+1)
  have hK : 0 ≤ K := by unfold K; positivity
  have hb (t) (ht : t ∈ Icc a b) :
      eb G (meter s + C) (y t) ≤ K * energy (meter s + C) (y t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (energy_range hτ hC (hy'.fits ht)).1 hK)
    have hu := (hy'.fits ht).self
    have e := (le_abs_self _).trans ((h _ (hy.fits ht) _ hu).trans
      (mul_le_mul_of_nonneg_right (show τ ≤ 1 by linarith only [hτ]) (sq_nonneg _)))
    unfold K
    linarith only [e, hm _ (hy.fits ht) _ hu]
  have hyb := hy'.fits (right_mem_Icc.mpr hab)
  suffices e : (1/2) * wnorm (vsob s) (y b) ^ 2 ≤ (1/2) * (cost M * r)^2 from
    hyb.self.mono ((sq_le_sq₀ (wnorm_nonneg ..) (mul_nonneg (cost_pos M).le hx.nonneg)).mp
      ((mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 1/2)).mp e))
  refine (energy_range hτ hC hyb).1.trans ((growth hab hF hb).trans ?_)
  rw [show (1/2) * (cost M * r)^2 = Real.exp K ^ 2 * (2 * r^2) by
    unfold cost K; ring]
  have h0 := (energy_range hτ hC hx.fits).2.trans (show _ ≤ 2 * r^2 from
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wnorm_nonneg ..) hx.wnorm_le _) (by norm_num))
  refine mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le |>.trans ?_
  rw [sq (Real.exp K), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hl hK).trans (by linarith only [hK]))) (by positivity)

private abbrev span := Icc (0:ℝ) 1

private lemma drop {l s : ℝ} (h : l < s) :
    CompactWt (vsob (I := Pol) (n := 4) s) (vsob l) :=
  compactWt_vsob h

/-- Crude well-posedness for a constant generator. -/
def Crude (s : ℝ) (G : Endo) : Prop :=
  ∃ C, DiagCriterion (Icc 0 1) (vsob s) (vsob (s-1)) (vsob (s-1-1)) (fun _ => G) C

/-- Crude existence plus the improved cost at level `s`. -/
structure Stable (s : ℝ) (G : Endo) (M : ℝ) : Prop where
  above : Crude (s+1) G
  crude : Crude s G
  below : Crude (s-1) G
  wp : WP (fixedQ (vsob s)) 0 1 (instant fun _ => G) M

lemma Crude.of_finitePrice
    (h : FinitePrice s G) (h' : FinitePrice (s-1) G)
    (hi : Maps (vsob s) (vsob (s-1)) G)
    (lo : Maps (vsob (s-1)) (vsob (s-1-1)) G) :
    Crude s G := by
  obtain ⟨C, hC, he⟩ := h
  obtain ⟨K, _, hk⟩ := h'
  exact ⟨C, drop (sub_lt_self _ one_pos), .const hi, .const lo, .const _, hC,
    fun _ _ => he, K, fun _ _ => hk⟩

lemma Corrects.stable (hc : Corrects s τ G₀ G (meter s))
    (hm : RateBound s G₀ M) (hM : 0 ≤ M) (hτ : τ ≤ 1/2)
    (hu : Crude (s+1) G) (h : Crude s G) (hl : Crude (s-1) G) :
    Stable s G (cost M) := by
  refine ⟨hu, h, hl, ?_⟩
  obtain ⟨_, high⟩ := hu
  obtain ⟨_, hd⟩ := h
  obtain ⟨_, low⟩ := hl
  have hg := high.high.maps (left_mem_Icc.mpr zero_le_one)
  rw [add_sub_cancel_right] at hg
  refine (low.wpOn.upgrade_fin hd.compact hd.high hd.cont (cost_pos M).le ?_).wp
    zero_le_one (Subset.refl _)
  intro a b hab hs x hx r hr
  let y : ℝ → Wave := fun t => galFlow (fun _ => G) t a x
  have hh := (high.restrict hs).galFlow_sol hab (hx.fits _)
  have d := drop (by linarith : s-1 < s+1)
  rw [(low.wpOn.wp hab hs).flow_eq (y := y) ⟨d.maps.wpg_mem hh.mem, hh.init, hh.deriv⟩]
  refine upgrade hc hm hM hτ hg hab ?_ ?_ (wpg_fitsOn hh.mem) ?_
  · linarith only [(hs (left_mem_Icc.mpr hab)).1, (hs (right_mem_Icc.mpr hab)).2]
  · have e := hh.deriv
    rw [add_zero] at e
    exact e
  · rwa [show y a = x from hh.init]

/-- Apply the tests to three adjacent levels. -/
lemma Tests.stable {k : ℕ} (h : Tests k s τ G₀ G)
    (hg : ∀ i : ℤ, |i| ≤ 4 → Maps (vsob (s+i+1)) (vsob (s+i)) G)
    (hτ : τ ≤ 1/2)
    (i : ℤ) (hi : |i| ≤ 1)
    (hm : RateBound (s+i) G₀ M) (hM : 0 ≤ M) :
    Stable (s+i) G (cost M) := by
  have sub (j : ℤ) : s + j - 1 = s + ((j-1:ℤ):ℝ) := by push_cast; ring
  have hc (j : ℤ) (hj : |j| ≤ 2) : Crude (s+j) G := by
    apply Crude.of_finitePrice (h.price j (by omega))
    · rw [sub]
      exact h.price (j-1) (by rw [abs_le] at hj ⊢; omega)
    · have a := hg (j-1) (by rw [abs_le] at hj ⊢; omega)
      rwa [← sub, sub_add_cancel] at a
    · have a := hg (j-1-1) (by rw [abs_le] at hj ⊢; omega)
      rwa [← sub, sub_add_cancel, ← sub] at a
  apply (h.basic i hi).stable hm hM hτ _ (hc i (by omega))
  · rw [sub]
    exact hc (i-1) (by rw [abs_le] at hi ⊢; omega)
  · rw [show s+(i:ℝ)+1 = s+((i+1:ℤ):ℝ) by push_cast; ring]
    exact hc (i+1) (by rw [abs_le] at hi ⊢; omega)

/-! ## Autonomous endpoints -/

abbrev evolve (G : Endo) (t : ℝ) : Endo := galFlow (fun _ => G) t 0
abbrev accumulate (G : Endo) (t : ℝ) : Endo := galInt (fun _ => G) t 0

private abbrev path (G : Endo) (u : Wave) := fun t => evolve G t u
private abbrev prefixPath (G : Endo) (u : Wave) := fun t => accumulate G t u
private abbrev Sol (s : ℝ) (G : Endo) :=
  TrajSol (fixedQ (vsob s)) 0 1 (instant fun _ => G)
private abbrev APath (s : ℝ) :=
  PathBall span (fixedQ (vsob s : Wt (Λ 4 × Pol)))

private lemma Crude.sol (h : Crude s G) (hx : Fits (vsob s) u) :
    Sol s G u 0 (path G u) :=
  h.choose_spec.galFlow_sol zero_le_one hx

private lemma Stable.path_sol (h : Stable s G M) (hx : Fits (vsob s) u) :
    Sol s G u 0 (path G u) :=
  h.crude.sol hx

private lemma Stable.prefix_sol (h : Stable s G M) (hx : Fits (vsob s) u) :
    Sol s G 0 (fun _ => u) (prefixPath G u) :=
  h.crude.choose_spec.galInt_sol zero_le_one hx

private lemma Stable.cost (h : Stable s G M) (hx : Ball (vsob s) u r) :
    APath s (path G u) (M*r) :=
  h.wp.bound_zero (h.path_sol hx.fits) hx

private lemma Stable.source_cost (h : Stable s G M)
    {f} (hy : Sol s G 0 f y) (hf : APath s f r) :
    APath s y (M*r) := by
  have e := h.wp.bound hy Ball.zero hf
  rwa [zero_add, sub_zero, one_mul] at e

private lemma Stable.prefix_cost (h : Stable s G M) (hx : Ball (vsob s) u r) :
    APath s (prefixPath G u) (M*r) :=
  h.source_cost (h.prefix_sol hx.fits) ⟨hx.nonneg, continuousOn_const, fun _ _ => hx⟩

lemma Stable.evolve_bd (h : Stable s G M) (ht : t ∈ Icc 0 1) :
    Bd (vsob s) (vsob s) (evolve G t) M :=
  ⟨h.wp.nonneg, fun hx => (h.cost hx).bound t ht⟩

lemma Stable.accumulate_bd (h : Stable s G M) (ht : t ∈ Icc 0 1) :
    Bd (vsob s) (vsob s) (accumulate G t) M :=
  ⟨h.wp.nonneg, fun hx => (h.prefix_cost hx).bound t ht⟩

lemma Stable.identity (h : Stable s G M) (hx : Fits (vsob s) u) :
    G (accumulate G 1 u) = evolve G 1 u - u :=
  h.crude.choose_spec.apply_galInt (h.below.choose_spec.wp zero_le_one) hx

/-! ## Comparison principle

Nominal energy depends on two times. We may differentiate in the first
time (observer time). For fixed observer time we can make a static correction,
and differentiate that corrected energy in the second time (solution time).
Assume first and second derivatives would cancel up to small error, when
tested with any close pair of observer times near the solution time.

Apply scalar mean value to energy interpolated between the static corrections
at each end of a short time interval.
-/

section Compare

variable {F f g h : ℝ → ℝ → ℝ} {η ε : ℝ}

private lemma mvt {w v : ℝ → ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt w (v x) (Icc a b) x) :
    ∃ x ∈ Icc a b, v x * (b-a) = w b - w a := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope w v hab
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
  exact ⟨x, Ioo_subset_Icc_self hx, (eq_div_iff (sub_pos.mpr hab).ne').mp e⟩

private lemma compare_step (hab : a < b)
    (hd : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      HasDerivWithinAt (F s) (g s t) (Icc a b) t)
    (hn : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
      HasDerivWithinAt (f · t) (h s t) (Icc a b) s)
    (herr : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |F s t - f s t| ≤ η)
    (hr : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, ∀ t ∈ Icc a b, g s t + h u t ≤ ε) :
    F b b - F a a ≤ ε * (b-a) + 2 * η := by
  have la := left_mem_Icc.mpr hab.le
  have rb := right_mem_Icc.mpr hab.le
  have der : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun t => (b-t) * F a t + (t-a) * F b t)
      (F b t - F a t + (b-t) * g a t + (t-a) * g b t) (Icc a b) t := by
    intro t ht
    have hi := (hasDerivAt_id' t).hasDerivWithinAt (s := Icc a b)
    apply (((hi.const_sub b).mul (hd a la t ht)).add
      ((hi.sub_const a).mul (hd b rb t ht))).congr_deriv
    ring
  obtain ⟨t, ht, e⟩ := mvt hab der
  rw [sub_self, zero_mul, zero_add, sub_self, zero_mul, add_zero,
    ← mul_sub, mul_comm (b-a)] at e
  rw [← mul_right_cancel₀ (sub_pos.mpr hab).ne' e]
  obtain ⟨u, hu, ew⟩ := mvt hab (hn t ht)
  have l := mul_le_mul_of_nonneg_left (hr a la u hu t ht) (sub_nonneg.mpr ht.2)
  have r := mul_le_mul_of_nonneg_left (hr b rb u hu t ht) (sub_nonneg.mpr ht.1)
  linarith only [l, r, ew, (abs_le.mp (herr a la t ht)).1, (abs_le.mp (herr b rb t ht)).2]

private lemma compare {n : ℕ} (hp : 0 < n)
    (hd : ∀ s ∈ span, ∀ t ∈ span, HasDerivWithinAt (F s) (g s t) span t)
    (hn : ∀ t ∈ span, ∀ s ∈ span, HasDerivWithinAt (f · t) (h s t) span s)
    (herr : ∀ s ∈ span, ∀ t ∈ span, |F s t - f s t| ≤ η)
    (hr : ∀ s ∈ span, ∀ u ∈ span, ∀ t ∈ span,
      |s-t| ≤ 1/(n:ℝ) → |u-t| ≤ 1/(n:ℝ) → g s t + h u t ≤ ε) :
    f 1 1 - f 0 0 ≤ ε + 2 * (n+1) * η := by
  let k (i : ℕ) := (i:ℝ) / n
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  have step (i : ℕ) (hi : i < n) :
      F (k (i+1)) (k (i+1)) - F (k i) (k i) ≤ ε * (1/(n:ℝ)) + 2 * η := by
    have e : k (i+1) - k i = 1/(n:ℝ) := by
      unfold k; push_cast; ring
    have sub : Icc (k i) (k (i+1)) ⊆ span :=
      Icc_subset_Icc (by unfold k; positivity)
        ((div_le_one hp').mpr (by exact_mod_cast hi))
    have ab : k i < k (i+1) := sub_pos.mp (by rw [e]; positivity)
    have close : ∀ s ∈ Icc (k i) (k (i+1)), ∀ t ∈ Icc (k i) (k (i+1)),
        |s-t| ≤ 1/(n:ℝ) := by
      intro s hs t ht
      rw [abs_le]
      constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2, e]
    rw [← e]
    exact compare_step ab
      (fun _ hs _ ht => (hd _ (sub hs) _ (sub ht)).mono sub)
      (fun _ ht _ hs => (hn _ (sub ht) _ (sub hs)).mono sub)
      (fun _ hs _ ht => herr _ (sub hs) _ (sub ht))
      (fun _ hs _ hu _ ht => hr _ (sub hs) _ (sub hu) _ (sub ht)
        (close _ hs _ ht) (close _ hu _ ht))
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi => step i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub (fun i => F (k i) (k i)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, show k n = 1 from div_self hp'.ne', show k 0 = 0 by simp [k],
    mul_add, mul_left_comm _ ε, one_div, mul_inv_cancel₀ hp'.ne', mul_one] at h
  have h0 : 0 ∈ span := left_mem_Icc.mpr zero_le_one
  have h1 : 1 ∈ span := right_mem_Icc.mpr zero_le_one
  linarith only [h, (abs_le.mp (herr _ h1 _ h1)).1, (abs_le.mp (herr _ h0 _ h0)).2]

end Compare

variable {ε : ℝ}

private lemma movie_compare {A B : ℝ → Endo}
    (hm : Movie s span A B)
    (hc : ∀ i ∈ span, Corrects s τ G₀ G (A i))
    (hd : PathDerivOn span y (fun t => G (y t)))
    (hy : FitsOn span (vsob (s+1)) y) (hg : Maps (vsob (s+1)) (vsob s) G)
    (hb : ∀ t ∈ span, Ball (vsob s) (y t) r)
    {n : ℕ} (hp : 0 < n)
    (hw : ∀ i ∈ span, ∀ j ∈ span, ∀ t ∈ span,
      |i-t| ≤ 1/(n:ℝ) → |j-t| ≤ 1/(n:ℝ) →
      eb G₀ (A i) (y t) + energy (B j) (y t) ≤ ε) :
    energy (A 1) (y 1) - energy (A 0) (y 0) ≤
      (ε + τ * r ^ 2) + 2 * (n+1) * (τ * r ^ 2) := by
  unfold Corrects at hc
  choose! C hmC he using hc
  refine compare (F := fun i t => energy (A i + C i) (y t))
    (g := fun i t => eb G (A i + C i) (y t))
    (f := fun i t => energy (A i) (y t))
    (h := fun i t => energy (B i) (y t)) hp ?_ ?_ ?_ ?_
  · intro i hi _ ht
    exact derivative_time (convex_Icc ..) hd (hy.wmono (vsob_mono (by linarith)))
      ((MapsOn.const hg).ap hy) ((hm.maps.maps hi).add (hmC i hi).maps) ht
  · intro t ht i hi
    exact hm.derivative (convex_Icc ..) (hb t ht).fits hi
  · intro i hi t ht
    rw [energy_add, add_sub_cancel_left]
    exact energy_bound (hmC i hi) (hb t ht)
  · intro i hi j hj t ht ti tj
    have u := he i hi _ (hy.fits ht) _ (hb t ht)
    linarith only [hw i hi j hj t ht ti tj, (abs_le.mp u).2]

/-- Compare energy along an evolution to energy on the initial data,
using closeness of corrected brackets and the nominal transport equation.
The latter should hold up to error even when the two observable times
don't quite match (an arbitrarily small mesh may be used, but it should be
large compared with the correction size). -/
lemma Stable.movie_compare (h : Stable s G M)
    {A B : ℝ → Endo}
    (hm : Movie s (Icc 0 1) A B)
    (hc : ∀ i ∈ Icc 0 1, Corrects s τ G₀ G (A i))
    (hu : Fits (vsob (s+1)) u)
    (hx : Ball (vsob s) u r)
    {n : ℕ} (hp : 0 < n)
    (hw : ∀ i ∈ Icc 0 1, ∀ j ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      |i-t| ≤ 1/(n:ℝ) → |j-t| ≤ 1/(n:ℝ) →
      eb G₀ (A i) (evolve G t u) + energy (B j) (evolve G t u) ≤ ε) :
    energy (A 1) (evolve G 1 u) - energy (A 0) u ≤
      (ε + τ * (M*r) ^ 2) + 2 * (n+1) * (τ * (M*r) ^ 2) := by
  have hg := h.above.choose_spec.high.maps (left_mem_Icc.mpr zero_le_one)
  rw [add_sub_cancel_right] at hg
  have hs := h.above.sol hu
  have hd := hs.deriv
  rw [add_zero] at hd
  have e := High.movie_compare hm hc hd (wpg_fitsOn hs.mem) hg
    (fun t ht => (h.cost hx).bound t ht) hp hw
  rwa [hs.init] at e

end

section

open Ultra Micro Set Filter
open scoped Topology FastInstances Micro.FastC

/-! ## The weak high-frequency energy argument -/

/-- Comparison up to infinitesimal additive error. -/
def Within (x y : Hy ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Ev (x ≤ y + ε)

namespace Within

variable {x y z w : Hy ℝ}

lemma of_le (h : Ev (x ≤ y)) : Within x y :=
  fun _ he => h.mono (fun h => h.trans (le_add_of_nonneg_right he.le))

lemma trans (h : Within x y) (h' : Within y z) : Within x z := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with _ a b
  linarith only [a, b]

lemma add (h : Within x y) (h' : Within z w) : Within (x+z) (y+w) := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with _ a b
  linarith only [a, b]

lemma cong (h : Within x y) (hx : Ev (z = x)) (hy : Ev (w = y)) :
    Within z w :=
  (of_le (hx.mono le_of_eq)).trans (h.trans (of_le (hy.mono ge_of_eq)))

lemma of_small (h : max 0 (x-y) ≺ 1) : Within x y := by
  intro ε he
  filter_upwards [h.lt_mul he] with _ h
  rw [abs_one, mul_one] at h
  exact sub_le_iff_le_add'.mp ((le_max_right ..).trans (((abs_lt.mp h).2).le))

lemma zero (h : x ≺ 1) : Within x 0 := by
  intro ε he
  filter_upwards [h.lt_mul he] with _ h
  exact (le_abs_self _).trans (by simpa using h.le)
lemma add_tiny (h : Within x y) (hz : z ≺ 1) : Within (x+z) y := by
  simpa only [add_zero] using h.add (zero hz)

lemma of_square (h : Within (x^2) (y^2)) (hy : Ev (0 ≤ y)) : Within x y := by
  intro ε he
  filter_upwards [h _ (sq_pos_of_pos he),hy] with _ h hy
  apply le_of_sq_le_sq _ (add_nonneg hy he.le)
  rw [add_sq]
  exact h.trans (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)

end Within

/-- Stability at standard cost. -/
def Efficient (s : ℝ) (G : Hy Endo) : Prop :=
  ∃ M : ℝ, Ev (Stable s G M)

abbrev BOp (s t : ℝ) (G : Hy Endo) :=
  OBd Budget.base (vsob s) (vsob t) G 1

variable {s : ℝ} {G : Hy Endo} {u : Hy Wave} {t : Hy ℝ}

lemma BOp.apply {R} [GRel R Budget.base] {t : ℝ} {r : Hy ℝ}
    (h : BOp s t G) (hx : RBall R (vsob s) u r) : RBall R (vsob t) (G u) r := by
  simpa only [one_mul] using h.ap_right hx

lemma BOp.weak [QuantTestAPI] {t : ℝ} (h : BOp s t G)
    (hl : BOp (s-1) (t-1) G) (hx : WeakSeq Budget.base s u) :
    WeakSeq Budget.base t (G u) :=
  QuantTestAPI.weakSeq_of_lower (h.apply hx.bound) (hl.apply (hx.tiny (by linarith)))

namespace Efficient

lemma evolve_bound (h : Efficient s G) (ht : Ev (t ∈ Icc 0 1)) :
    BOp s s (evolve G t) := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, filter_all _ => (¡h).evolve_bd ¡ht, Budget.base.of_bound (.const _)⟩

lemma accumulate_bound (h : Efficient s G) (ht : Ev (t ∈ Icc 0 1)) :
    BOp s s (accumulate G t) := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, filter_all _ => (¡h).accumulate_bd ¡ht, Budget.base.of_bound (.const _)⟩

lemma wp (h : Efficient s G) : UWP Budget.base (fixedQ (vsob s)) 0 1 (instant fun _ => G) := by
  obtain ⟨M,h⟩ := h
  exact ⟨M, Budget.base.of_bound (.const _), h.mono Stable.wp⟩

private lemma close {x : Hy ℝ} {n : Hy ℕ}
    (hn : Near atTop n) (h : Ev (|x| ≤ 1/(n:ℝ))) :
    x ≺ 1 := by
  refine little_one_iff.mp (fun ε he => ?_)
  filter_upwards [h, (hn.map tendsto_one_div_atTop_nhds_zero_nat).ev
    (ge_mem_nhds he)] with _ h' ht
  simpa only [abs_one, mul_one] using h'.trans ht

private lemma tendsto_energy {ι : Type} {l : Filter ι} {f : ι → Wave} {x : Wave} {A : Endo}
    (h : WTendsto (vsob s) f l x) (hx : Fits (vsob s) x) (ha : Maps (vsob s) (vsob (-s)) A) :
    Tendsto (fun i => energy A (f i)) l (𝓝 (energy A x)) := by
  have t := h.map ha
  obtain ⟨_,hb⟩ := t.bound (ha.ap hx)
  have p := WTendsto.pair_weak (g := f) (x := x) (by simpa [vsob_neg])
    (by simpa [vsob_neg]) t.tendsto hb
  exact (Complex.continuous_re.tendsto _).comp p

/-- Weak energy transport. It suffices to check the infinitesimal nominal
error on regular tests. First assume input has spare regularity, keeping
the trajectory in-domain; then pass by finite projections. -/
lemma movie [QuantTestAPI] (h : Efficient s G) (hl : Efficient (s-1) G)
    {A B : ℝ → Endo} {G₀ : Hy Endo} {τ : Hy ℝ}
    (hm : Movie s (Icc 0 1) A B)
    (hc : Ev (∀ i ∈ Icc 0 1, Corrects s τ G₀ G (A i))) (hτ : τ ≺ 1)
    (hw : ∀ i j : Hy ℝ, Ev (i ∈ Icc 0 1) → Ev (j ∈ Icc 0 1) → i-j ≺ 1 →
      ∀ x : Hy Wave, Ev (Fits (vsob (s+1)) x) → WeakSeq Budget.base s x →
      Within (eb G₀ (A i) x + energy (B j) x) 0)
    (hx : WeakSeq Budget.base s u) :
    Within (energy (A 1) (evolve G 1 u)) (energy (A 0) u) := by
  intro ε he
  suffices aux : ∀ v : Hy Wave, WeakSeq Budget.base s v → Ev (Fits (vsob (s+1)) v) →
      Ev (energy (A 1) (evolve G 1 v) ≤ energy (A 0) v + ε) by
    have b : Ev (∀ K : Finset (Λ 4 × Pol),
        energy (A 1) (evolve G 1 (projOp K u)) ≤ energy (A 0) (projOp K u) + ε) :=
      ev_forall.mpr fun K => aux _
        ⟨hx.bound.map (.of_forall fun _ h => Ball.proj h _),
         fun hr => (hx.tiny hr).map (.of_forall fun _ h => Ball.proj h _)⟩
        (.of_forall ((FinSupp.proj_finset ..).fits _))
    filter_upwards [b,hx.bound.fits,
      (h.evolve_bound (.of_forall (right_mem_Icc.mpr zero_le_one))).maps] with _ b hx hg
    refine le_of_tendsto_of_tendsto' (tendsto_energy (hx.tendsto_proj.map hg) (hg.ap hx) ?_)
      ((tendsto_energy hx.tendsto_proj hx ?_).add_const _) b
    · exact hm.maps.maps (right_mem_Icc.mpr zero_le_one)
    · exact hm.maps.maps (left_mem_Icc.mpr zero_le_one)
  intro u hx hu
  obtain ⟨M,hM⟩ := h
  let P : Hy (ℕ → Prop) := fun n =>
    ∀ i ∈ span, ∀ j ∈ span, ∀ t ∈ span,
      |i-t| ≤ 1/(n:ℝ) → |j-t| ≤ 1/(n:ℝ) →
      eb G₀ (A i) (evolve G t u) + energy (B j) (evolve G t u) ≤ ε/2
  have get (n : Hy ℕ) (hn : Near atTop n) : Ev (P n) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      ev_forall.mpr fun j => ev_imp.mpr fun hj =>
      ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_imp.mpr fun h1 => ev_imp.mpr fun h2 => ?_
    have hij := (close hn h1).sub (close hn h2)
    simp only [sub_sub_sub_cancel_right] at hij
    have hwk := (evolve_bound ⟨M,hM⟩ ht).weak (hl.evolve_bound ht) hx
    have hf : Ev (Fits (vsob (s+1)) (evolve G t u)) :=
      filter_all _ => (wpg_fitsOn ((¡hM).above.sol ¡hu).mem).fits ¡ht
    simpa only [zero_add] using hw i j hi hj hij _ hf hwk _ (half_pos he)
  obtain ⟨S,hS,hS'⟩ := exists_set_of_near P get
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and (show ∀ᶠ n in atTop, n ∈ S from hS)).exists
  obtain ⟨r,-,hr⟩ := (wg_evValid _).bound_one.mp hx.bound
  have hb : τ * (M*r)^2 + 2*((n:ℝ)+1) * (τ * (M*r)^2) ≺ 1 := by
    refine Bound.trans_strict (Bound.add ?_ (Bound.const_mul _ ?_)) hτ <;>
      simpa only [mul_one] using (Bound.refl τ).mul (Bound.const ((M*r)^2))
  filter_upwards [hM, hc, hu, hr, hS', hb.lt_mul (half_pos he)] with _ hM hc hu hr hS' hb
  rw [abs_one, mul_one] at hb
  have a := hM.movie_compare hm hc hu hr hn (hS' _ hn')
  linarith only [a,(abs_lt.mp hb).2]

end Efficient

namespace BOp

variable {a b c d : ℝ} {F : Hy Endo}

lemma down (h : BOp a b G)
    (h₁ : a ≤ c := by rarith) (h₂ : d ≤ b := by rarith) : BOp c d G := by
  obtain ⟨C,h,m⟩ := h
  exact ⟨C, h.mono fun hb => Bd.wmono hb (vsob_mono h₁) (vsob_mono h₂), m⟩

lemma chain (h : BOp b c G) (f : BOp a b F) : BOp a c (G ∘ₗ F) := by
  simpa only [one_mul] using h.comp f

lemma scale (z : ℂ) (h : BOp a b G) : BOp a b (z • G) := by
  simpa only [one_mul] using h.smul (a := z) (Budget.base.of_bound (.const _))

lemma id : BOp a a LinearMap.id :=
  ⟨1, .of_forall Bd.id, Budget.base.of_bound (.const _)⟩

end BOp

/-! ## Response and defect

For each sign separately we use variation of constants, plus a post-correction
after the evolution over the whole time.
-/

open Chart

namespace Page

variable (P : Page) (c : Config) (Δ : Change) (e : Bool)

def pre : Endo :=
  (Complex.I * c.time e) • (P.core c Δ ∘ₗ accumulate (P.gen c Δ e) 1) +
  (P.Wcore c ∘ₗ evolve (P.gen c Δ e) 1)

def leftOver : Endo :=
  LinearMap.id - P.L c Δ ∘ₗ P.Wop c

def endTerm : Endo :=
  P.leftOver c Δ ∘ₗ evolve (P.gen c Δ e) 1 ∘ₗ P.signOp c e

def uncut : Endo :=
  P.pre c Δ true ∘ₗ P.signOp c true + P.pre c Δ false ∘ₗ P.signOp c false

/-- Complex response summed over both signs. We will take the real part. -/
def response : Endo := cutOp (η c.w) ∘ₗ P.uncut c Δ

def miss : Endo := P.endTerm c Δ true + P.endTerm c Δ false

private lemma identity_step (u : Wave)
    (h : P.gen c Δ e (accumulate (P.gen c Δ e) 1 u) = evolve (P.gen c Δ e) 1 u - u) :
    P.L c Δ (cutOp (η c.w) (P.pre c Δ e u)) =
      u - P.leftOver c Δ (evolve (P.gen c Δ e) 1 u) := by
  let y := accumulate (P.gen c Δ e) 1 u
  let x := evolve (P.gen c Δ e) 1 u
  have j : (Complex.I * c.time e) • P.L c Δ (P.Vop c Δ y) = u - x := by
    rw [← neg_sub, ← h]
    change _ = -P.gen c Δ e y
    rw [gen, LinearMap.smul_apply, neg_mul, neg_smul, neg_neg]
    rfl
  simp only [pre, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
    map_smul]
  change (Complex.I * c.time e) • P.L c Δ (P.Vop c Δ y) + P.L c Δ (P.Wop c x) =
    u - (x - P.L c Δ (P.Wop c x))
  rw [j, sub_sub_eq_add_sub, sub_add_eq_add_sub]
end Page

/-- Bounds for patch operators and their evolution at one level. -/
structure Active (s : ℝ) (P : Hy Page) (c : Config) (Δ : Hy Change) : Prop where
  para : BOp (s+2) s (P.L c Δ)
  v : BOp s (s+1) (P.core c Δ)
  w : BOp s (s+2) (P.Wcore c)
  sign (e) : BOp s s (P.signOp c e)
  crop (s : ℝ) : BOp s s (cutOp (η c.w))
  ok (e) : Efficient s (P.gen c Δ e)

variable {P : Hy Page} {c : Config} {Δ : Hy Change}

namespace Active

private lemma mem_end : Ev ((1 : ℝ) ∈ span) :=
  .of_forall (right_mem_Icc.mpr zero_le_one)

variable (h : Active s P c Δ)
include h

lemma leftOver : BOp s s (P.leftOver c Δ) :=
  BOp.id.sub (h.para.chain ((h.crop _).chain h.w))

lemma miss : BOp s s (P.miss c Δ) :=
  have g (e) : BOp s s (P.endTerm c Δ e) :=
    h.leftOver.chain (((h.ok e).evolve_bound mem_end).chain (h.sign e))
  (g true).add (g false)
lemma uncut : BOp s (s+1) (P.uncut c Δ) :=
  have g (e) : BOp s (s+1) (P.pre c Δ e) :=
    ((h.v.chain ((h.ok e).accumulate_bound mem_end)).scale _).add
      ((h.w.chain ((h.ok e).evolve_bound mem_end)).down)
  ((g true).chain (h.sign true)).add ((g false).chain (h.sign false))

lemma response : BOp s (s+1) (P.response c Δ) := (h.crop _).chain h.uncut

lemma identity (hx : Ev (Fits (vsob s) u)) :
    Ev (P.L c Δ (P.response c Δ u) = u - P.miss c Δ u) := by
  have g (e) : Ev (P.L c Δ (cutOp (η c.w) (P.pre c Δ e (P.signOp c e u))) =
      P.signOp c e u - P.endTerm c Δ e u) := by
    obtain ⟨M,hM⟩ := h.ok e
    filter_upwards [hM,(h.sign e).maps,hx] with _ hM hg hx
    exact P.identity_step _ _ _ _ (hM.identity (hg.ap hx))
  filter_upwards [g true,g false] with _ g h
  simp only [Page.response, Page.uncut, Page.miss, LinearMap.add_apply, LinearMap.comp_apply,
    map_add]
  rw [g, h, sub_add_sub_comm, ← LinearMap.add_apply, P.add_signOp, LinearMap.id_apply]

end Active

lemma BOp.of_ord {a b m : ℝ} (h : OrdOp Budget.base m G)
    (hab : b+m ≤ a := by rarith) : BOp a b G :=
  (show BOp (b+m) b G from by
    obtain ⟨C,h,b⟩ := h b
    exact ⟨C,b,h⟩).down hab

private lemma ev_offset {n : ℤ} {P : Hy (ℤ → Prop)}
    (h : ∀ j, |j| ≤ n → Ev (P j)) :
    Ev (∀ j, |j| ≤ n → P j) :=
  (eventually_all_finite (I := {j | |j| ≤ n})
    (by simp_rw [abs_le]; exact finite_Icc ..)).mpr h

/-- All-level bounds for nominal operators plus energy rate control. -/
structure Nominal (P : Hy Page) (c : Config) : Prop where
  para : OrdOp Budget.base 2 ((P.diff c).op c.para)
  v : OrdOp Budget.base (-1) (requant (P.v c))
  w : OrdOp Budget.base (-2) (P.Wcore c)
  sign (e) : OrdOp Budget.base 0 (P.signOp c e)
  crop : OrdOp Budget.base 0 (cutOp (η c.w))
  rate (s : ℝ) (e) : ∃ M : ℝ, 0 ≤ M ∧ Ev (RateBound s (P.gen c 0 e) M)

/-- The criterion with infinitesimal threshold. -/
def Tested (P : Hy Page) (c : Config) (k : ℕ) (s : ℝ) (Δ : Hy Change) : Prop :=
  ∃ τ : Hy ℝ, τ ≺ 1 ∧ Ev (0 < τ) ∧ Ev (Check P c k s τ Δ)

variable {k : ℕ}

lemma Nominal.tested (h : Nominal P c) : Tested P c k s 0 := by
  obtain ⟨τ,hτ,hp⟩ := Budget.base.exists_eps
  have b : Ev (∀ e, ∀ j : ℤ, |j| ≤ 4 → FinitePrice (s+j) (P.gen c 0 e)) := by
    refine eventually_all.mpr fun e => ev_offset fun j _ => ?_
    obtain ⟨M,_,hM⟩ := h.rate (s+j) e
    exact hM.mono RateBound.finitePrice
  exact ⟨τ, Budget.strict_base.mp hτ, hp, filter_all _ => Check.zero (¡hp).le ¡b⟩

namespace Tested

variable (h : Tested P c k s Δ) (hn : Nominal P c)
include h

lemma first (j : ℤ) (hj : |j| ≤ 6) :
    RBd Budget.base.Little (vsob (s+j+2)) (vsob (s+j)) Δ.1 1 := by
  obtain ⟨τ,hτ,-,hp⟩ := h
  exact ⟨τ, hp.mono (fun h => h.small.first j hj), Budget.little_base.mpr hτ.little⟩

lemma second (j : ℤ) (hj : |j| ≤ 6) :
    RBd Budget.base.Little (vsob (s+j)) (vsob (s+j+1)) Δ.2 1 := by
  obtain ⟨τ,hτ,-,hp⟩ := h
  exact ⟨τ, hp.mono (fun h => h.small.second j hj), Budget.little_base.mpr hτ.little⟩

include hn

lemma para (j : ℤ) (hj : |j| ≤ 6) : BOp (s+j+2) (s+j) (P.L c Δ) :=
  (BOp.of_ord hn.para).add (h.first j hj).bound

lemma v (j : ℤ) (hj : |j| ≤ 6) : BOp (s+j) (s+j+1) (P.core c Δ) :=
  (BOp.of_ord hn.v).add (h.second j hj).bound

private lemma gen (j : ℤ) (hj : |j| ≤ 4) (e) :
    BOp (s+j+1) (s+j) (P.gen c Δ e) := by
  have b := h.v hn (j+1) (by rw [abs_le] at hj ⊢; omega)
  rw [Int.cast_add, Int.cast_one, ← add_assoc] at b
  exact ((h.para hn j (by omega)).chain ((BOp.of_ord hn.crop).chain b)).scale _

lemma active_offset (i : ℤ) (hi : |i| ≤ 1) : Active (s+i) P c Δ := by
  refine ⟨h.para hn _ (by omega), h.v hn _ (by omega), .of_ord hn.w,
    fun e => .of_ord (hn.sign e), fun _ => .of_ord hn.crop, fun e => ?_⟩
  have g : Ev (∀ j : ℤ, |j| ≤ 4 → Maps (vsob (s+j+1)) (vsob (s+j)) (P.gen c Δ e)) :=
    ev_offset fun j hj => (h.gen hn j hj e).maps
  obtain ⟨M, hm, hM⟩ := hn.rate (s+i) e
  obtain ⟨τ,hτ,-,hp⟩ := h
  refine ⟨cost M, ?_⟩
  filter_upwards [g,hM,hp,hτ.lt_mul (show (0 : ℝ) < 1/2 by norm_num)] with _ g hM hp ht
  rw [abs_one, mul_one] at ht
  exact (hp.tests e).stable g (abs_lt.mp ht).2.le i hi hM hm

lemma active : Active s P c Δ := by simpa using h.active_offset hn 0 (by decide)

lemma above : Active (s+1) P c Δ := by simpa using h.active_offset hn 1 (by decide)

lemma below : Active (s-1) P c Δ := by
  simpa [sub_eq_add_neg] using h.active_offset hn (-1) (by decide)

end Tested

lemma Nominal.active (h : Nominal P c) : Active s P c 0 :=
  (h.tested (k := 0)).active h

end

open Ultra Micro
open scoped FastInstances Micro.FastC

/-! ## Cubes of responders

Differences of the evolution lose one level per dimension. We'll only
use dimensions 0 and 1 for corrected changes. For nominal operators
we can go up as many levels as needed.
-/

abbrev SqBox := Ultra.Box

structure SqOp (q : Hy SqBox) (s t : ℝ) (G : Hy (Cu Endo)) : Prop where
  dim : Budget.base.PowClosed q.dim
  bound : G ≲g[(opGauge (vsob s) (vsob t)).box q] 1

namespace SqOp

variable {q : Hy SqBox} {a b c : ℝ} {G F : Hy (Cu Endo)}

lemma const (hd : Budget.base.PowClosed q.dim)
    {G : Hy Endo} (h : BOp a b G) : SqOp q a b G :=
  ⟨hd, h.const_box (opGauge_evValid _ _) q⟩

lemma add (h : SqOp q a b G) (f : SqOp q a b F) : SqOp q a b (G+F) :=
  ⟨h.dim, ((opGauge_evValid _ _).box q).add h.bound f.bound⟩

lemma sub (h : SqOp q a b G) (f : SqOp q a b F) : SqOp q a b (G-F) :=
  ⟨h.dim, ((opGauge_evValid _ _).box q).sub h.bound f.bound⟩

lemma comp (h : SqOp q b c G) (f : SqOp q a b F) : SqOp q a c (G ∘ₗ F) := by
  refine ⟨h.dim, ?_⟩
  simpa only [one_mul] using EvValid.box_bilinear
    (R := Budget.base.Bound) (L := fun x y : Endo => x ∘ₗ y) (d := 1)
    (opGauge_evValid ..) (opGauge_evValid ..)
    (opGauge_evValid (vsob a) (vsob c)) h.dim
    (.of_forall ⟨fun _ _ _ => LinearMap.add_comp .., fun _ _ _ => LinearMap.comp_add ..⟩)
    (.of_ball (.of_forall ⟨zero_le_one, fun _ _ hx => by
      rw [one_mul]
      exact ⟨Bd.nonneg hx, fun _ _ hy => Bd.comp hx hy⟩⟩)) h.bound f.bound

lemma down {d} (h : SqOp q a b G)
    (h₁ : a ≤ c := by rarith) (h₂ : d ≤ b := by rarith) : SqOp q c d G :=
  ((const h.dim (BOp.id.down (a := b) le_rfl h₂)).comp h).comp
    (const h.dim (BOp.id.down h₁ le_rfl))

lemma scale (z : ℂ) (h : SqOp q a b G) : SqOp q a b (z • G) :=
  (const h.dim (BOp.id.scale z)).comp h

lemma apply {x : Hy (Cu Wave)} {r : Hy ℝ}
    (h : SqOp q a b G) (hx : x ≲g[(wg (vsob a)).box q] r) :
    G x ≲g[(wg (vsob b)).box q] r := by
  simpa only [one_mul] using EvValid.box_bilinear
    (R := Budget.base.Bound) (L := fun (G : Endo) x => G x) (d := 1)
    (opGauge_evValid ..) (wg_evValid ..) (wg_evValid (vsob b)) h.dim
    (.of_forall ⟨fun _ _ _ => rfl, fun _ _ _ => map_add ..⟩)
    (.of_ball (.of_forall ⟨zero_le_one, fun _ _ hx => by
      rw [one_mul]
      exact ⟨Bd.nonneg hx, fun _ _ hy => Bd.ap hx hy⟩⟩)) h.bound hx

lemma flows {d : ℕ} {s : ℝ} (hd : Ev (q.dim ≤ d))
    (h : ∀ i : ℕ, i ≤ d → SqOp q (s+i+1) (s+i) G)
    (he : ∀ v : Hy (Finset ℕ), Ev (v ⊆ q.axes) →
      ∀ i : ℕ, i ≤ d → Efficient (s+i) (vertex v G)) :
    SqOp q (s+d) s (evolve G 1) ∧ SqOp q (s+d) s (accumulate G 1) := by
  let w (v : Finset ℕ) : Wt (Λ 4 × Pol) := vsob (s + ((d - v.card : ℕ):ℝ))
  have w0 : w ∅ = vsob (s+d) := by simp [w]
  have hw (v : Hy (Finset ℕ)) (_ : Ev (v ⊆ q.axes)) : Ev (w v ≤ w ∅) := by
    refine .of_forall ?_
    rw [w0]
    exact vsob_mono (by gcongr; exact Nat.sub_le ..)
  have hg (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ q.axes)) :
      Ev (∃ lo ll C, DiagCriterion (Set.Icc 0 1) (w ∅) lo ll (fun _ => vertex v G) C) := by
    obtain ⟨_,h⟩ := he v hv d le_rfl
    rw [w0]
    exact h.mono fun h => ⟨_,_,h.crude⟩
  have card (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ q.axes)) : Ev (v.card ≤ d) :=
    filter_all _ => (Finset.card_le_card ¡hv).trans ¡hd
  have deg (v : Hy (Finset ℕ)) : ∃ i : ℕ, i ≤ d ∧ Ev (d - v.card = i) := by
    obtain ⟨i,e⟩ := std_zero_iff.mp ((Ultra.Std.const d).of_le
      (.of_forall (Nat.sub_le d v.card)))
    exact ⟨i, ev_const.mp (e.mono (fun e => e ▸ Nat.sub_le ..)), e⟩
  have hp (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ q.axes)) :
      UWP Budget.base (fixedQ (w v)) 0 1 (instant fun _ => vertex v G) := by
    obtain ⟨i,hi,e⟩ := deg v
    obtain ⟨C,hC,h⟩ := (he v hv i hi).wp
    refine ⟨C,hC,?_⟩
    filter_upwards [e,h] with _ e h
    unfold w; rwa [e]
  have hG (v t : Hy (Finset ℕ)) (hv : Ev (v ⊆ q.axes)) (ht : Ev (t ⊂ v)) :
      OBd Budget.base (w t) (w v) (cdif (v \ t) (cshift t G)) (q.step (v \ t)) := by
    obtain ⟨i,hi,e⟩ := deg v
    have h' := ((h i hi).bound.box_shift (opGauge_evValid ..)
      (filter_all _ => (¡ht).1.trans ¡hv)).cdif (opGauge_evValid ..)
      (s := v \ t) (hv.mono (fun hv => Finset.sdiff_subset.trans hv))
    simp only [one_mul] at h'
    obtain ⟨C,h,hC⟩ := h'
    refine ⟨C, ?_, hC⟩
    filter_upwards [e,h,card v hv,ht] with _ e h l ht
    unfold w
    rw [e]
    refine Bd.wmono h (vsob_mono ?_) le_rfl
    rw [add_assoc]
    refine add_le_add_right ?_ _
    have := Finset.card_lt_card ht
    exact_mod_cast (show i + 1 ≤ d - t.card by omega)
  have lift {F : Hy (Cu Endo)} (h : ∀ v : Hy (Finset ℕ), Ev (v ⊆ q.axes) → Ev (v.card ≤ d) →
      OBd Budget.base (w ∅) (w v) (cdif v F) (q.step v)) :
      SqOp q (s+d) s F := by
    have hq : Budget.base.PowClosed q.dim := .of_le (.const d) hd
    refine ⟨hq, (opGauge_evValid ..).box_of_cdif hq (fun v hv => ?_)⟩
    simp only [one_mul]
    rw [← w0]
    exact (h v hv (card _ hv)).map (.of_forall fun _ h => Bd.wmono h le_rfl
      (vsob_mono (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have hl : (1 : ℝ) - 0 ≲[Budget.base] 1 := Budget.base.of_bound (.const _)
  exact ⟨lift (galFlow_cdif w hl hw hg hp hG), lift (galInt_cdif w hl hw hg hp hG)⟩

end SqOp

structure SqNominal (q : Hy SqBox) (P : Hy (Cu Page)) (c : Config) : Prop where
  para (s : ℝ) : SqOp q (s+2) s ((P.diff c).op c.para)
  v (s : ℝ) : SqOp q s (s+1) (requant (P.v c))
  w (s : ℝ) : SqOp q s (s+2) (P.Wcore c)
  sign (s : ℝ) (e) : SqOp q s s (P.signOp c e)

structure SqChange (q : Hy SqBox) (s : ℝ) (d : ℕ) (Δ : Hy (Cu Change)) : Prop where
  first (i : ℕ) (hi : i ≤ d + 1) : SqOp q (s+i+2) (s+i) Δ.1
  second (i : ℕ) (hi : i ≤ d + 1) : SqOp q (s+i) (s+i+1) Δ.2

variable {q : Hy SqBox} {s : ℝ} {d : ℕ}

lemma SqChange.zero (hd : Ev (q.dim ≤ d)) : SqChange q s d 0 :=
  have hq : Budget.base.PowClosed q.dim := .of_le (.const d) hd
  ⟨fun _ _ => .const hq RBd.zero, fun _ _ => .const hq RBd.zero⟩

variable {P : Hy (Cu Page)} {Δ : Hy (Cu Change)} {c : Config}

/-- If the nominal choices vary well and the change varies well at
appropriate levels, and the evolution is controlled at vertices, the
endpoints vary well, with loss. -/
lemma SqNominal.endpoints (h : SqNominal q P c)
    (hd : Ev (q.dim ≤ d))
    (hb : SqChange q s d Δ)
    (ha : ∀ v : Hy (Finset ℕ), Ev (v ⊆ q.axes) →
      ∀ i : ℕ, i ≤ d → Active (s+i) (vertex v P) c (vertex v Δ)) :
    SqOp q (s+d) (s+1) (P.response c Δ) ∧ SqOp q (s+d) s (P.miss c Δ) := by
  have hq := (h.para 0).dim
  have crop (r) := SqOp.const hq ((ha ∅ (.of_forall (by simp)) d le_rfl).crop r)
  have L (i : ℕ) (hi : i ≤ d+1) : SqOp q (s+i+2) (s+i) (P.L c Δ) :=
    (h.para _).add (hb.first i hi)
  have v (i : ℕ) (hi : i ≤ d+1) : SqOp q (s+i) (s+i+1) (P.core c Δ) :=
    (h.v _).add (hb.second i hi)
  have G (e) (i : ℕ) (hi : i ≤ d) : SqOp q (s+i+1) (s+i) (P.gen c Δ e) := by
    have m := v (i+1) (by omega)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_assoc (s+_) 1 1, one_add_one_eq_two] at m
    exact ((L i (by omega)).comp ((crop _).comp m)).scale _
  have flow (e) := SqOp.flows hd (G e) (fun _ hv _ hi => (ha _ hv _ hi).ok e)
  have l := L 0 (by omega)
  have v := v 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at l v
  have z (e) : SqOp q (s+d) (s+1) (P.pre c Δ e) :=
    ((v.comp (flow e).2).scale _).add (((h.w s).comp (flow e).1).down)
  have t : SqOp q s s (P.leftOver c Δ) :=
    (SqOp.const hq BOp.id).sub (l.comp ((crop _).comp (h.w _)))
  have m (e) := t.comp ((flow e).1.comp (h.sign _ e))
  exact ⟨(crop _).comp (((z true).comp (h.sign _ _)).add ((z false).comp (h.sign _ _))),
    (m true).add (m false)⟩

/-! ## Difference bounds via edges -/

abbrev Step := Set.Ioc (0:ℝ) 1

/-- An edge length long enough to test Lipschitz control at `r`. -/
def Long (r : Hy ℝ) (l : Hy Step) : Prop :=
  r ≲ l.val ∨ 1 ≲ l.val

def edge (l : Step) : SqBox :=
  (Ultra.Box.unit ∅).extend 0 l l.2.1 l.2.2

lemma dim_edge (l : Step) : (edge l).dim = 1 := by
  rw [edge, Ultra.Box.dim_extend]
  · rfl
  · exact Finset.notMem_empty _

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)} {x y : Hy E} {r : Hy ℝ}

lemma long_test (hp : EvValid p) (h : ∀ l : Hy Step, Long r l → x ≲g[p] l.val) :
    x ≲g[p] r := by
  let : Nonempty Step := ⟨⟨1,one_pos,le_rfl⟩⟩
  obtain ⟨C,hC,hpos,h⟩ := hp.uniform (R := Budget.base.Bound)
    (fun l : Step => |r| ≤ l ∨ (1:ℝ) ≤ l) (fun _ => x) (fun l => l)
    (fun l hl => h l ((ev_or.mp hl).imp
      (fun h => .of_abs_le (Ev.mono h (fun h => h.trans (le_abs_self _))))
      (fun h => .of_le (.of_forall zero_le_one) h)))
  refine ⟨C * |r|, ?_, by simpa using hC.mul (Budget.base.of_bound (Bound.refl r).abs)⟩
  filter_upwards [hp,hpos,h] with _ hp hc h
  refine hp.closed fun t ht => ?_
  have e := (lt_div_iff₀' hc).mpr ht
  let l : Step := ⟨_, lt_min ((abs_nonneg _).trans_lt e) one_pos, min_le_right ..⟩
  have hn : |r| ≤ l.val ∨ 1 ≤ l.val :=
    (min_choice ..).imp (fun k => e.le.trans k.ge) (fun k => k.ge)
  have b := h l hn
  rw [abs_of_pos l.2.1] at b
  exact hp.mono b ((le_div_iff₀' hc).mp (min_le_left ..))

variable {l : Hy Step}

def flipCube {α : Type*} (x y : α) [CIdx] : α :=
  if 0 ∈ bits then x else y

lemma flip_box_iff (hp : EvValid p) :
    (flipCube x y ≲g[p.box (edge l)] 1) ↔
    (y ≲g[p] 1) ∧ (x - y ≲g[p] l.val) := by
  change (cjoin 0 y x ≲g[p.box (edge l)] 1) ↔ _
  unfold edge
  rw [hp.box_cjoin_iff, hp.box_empty, hp.box_empty]
  · simp only [vertex_const, one_mul]
  · exact .of_forall rfl
  · exact .of_forall rfl
  · exact .of_forall (Finset.notMem_empty _)

lemma Long.diff (h : Long r l) (hp : EvValid p)
    (hx : x ≲g[p] 1) (hy : y ≲g[p] 1)
    (hd : x - y ≲g[p] r) :
    x - y ≲g[p] l.val :=
  h.elim hd.trans_base (hp.sub hx hy).trans_base

lemma Long.flip (h : Long r l) (hp : EvValid p)
    (hx : x ≲g[p] 1) (hy : y ≲g[p] 1)
    (hd : x - y ≲g[p] r) :
    flipCube x y ≲g[p.box (edge l)] 1 :=
  (flip_box_iff hp).mpr ⟨hy, h.diff hp hx hy hd⟩

end

/-!
We compare two packs on an edge. To use the vertex hypotheses
we may need to transfer them across eventual equality.
-/

variable {P P' : Hy Page} {Δ Δ' : Hy Change}

lemma Efficient.congr {G G' : Hy Endo} (h : Efficient s G) (he : Ev (G = G')) :
    Efficient s G' :=
  h.imp fun m h => filter_all _ => (congrArg (fun g => Stable s g m) ¡he).mp ¡h

lemma Active.congr (h : Active s P c Δ) (he : Ev (P=P' ∧ Δ=Δ')) :
    Active s P' c Δ' :=
  ⟨h.para.congr (he.mono fun e => congr(($(e.1)).L c $(e.2))),
   h.v.congr (he.mono fun e => congr(($(e.1)).core c $(e.2))),
   h.w.congr (he.mono fun e => congr(($(e.1)).Wcore c)),
   fun a => (h.sign a).congr (he.mono fun e => congr(($(e.1)).signOp c a)),
   h.crop, fun a => (h.ok a).congr (he.mono fun e => congr(($(e.1)).gen c $(e.2) a))⟩

lemma Active.flip (h : Active s P c Δ) (h' : Active s P' c Δ') (v : Hy (Finset ℕ)) :
    Active s (vertex v (flipCube P P')) c (vertex v (flipCube Δ Δ')) := by
  change Active s (if 0 ∈ v then P else P') c (if 0 ∈ v then Δ else Δ')
  by_cases hv : Ev (0 ∈ v)
  · exact h.congr (hv.mono fun hv => by simp [hv])
  · exact h'.congr ((ev_not.mpr hv).mono fun hv => by simp [hv])

variable {r : Hy ℝ} {k : ℕ} {l : Hy Step}

private lemma dim_step (l : Hy Step) : Budget.base.PowClosed (edge l).dim :=
  .of_le (.const 1) (.of_forall (dim_edge _).le)

lemma Tested.flip (h : Tested P c k s Δ) (h' : Tested P' c k s Δ')
    (hd : Ev (Small s r (Δ - Δ'))) (hl : Long r l) :
    SqChange (edge l) s 1 (flipCube Δ Δ') := by
  constructor
  · intro i hi
    have li : |(i:ℤ)| ≤ 6 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    rw [← Int.cast_natCast (R := ℝ) i]
    refine ⟨dim_step _, (hl.flip (opGauge_evValid ..)
      (h.first _ li).bound (h'.first _ li).bound (.of_ball (hd.mono fun hd => hd.first _ li))).congr
      (.of_forall ?_)⟩
    intro
    funext v
    exact (apply_ite Prod.fst _ _ _).symm
  · intro i hi
    have li : |(i:ℤ)| ≤ 6 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
    rw [← Int.cast_natCast (R := ℝ) i]
    refine ⟨dim_step _, (hl.flip (opGauge_evValid ..)
      (h.second _ li).bound (h'.second _ li).bound (.of_ball (hd.mono fun hd => hd.second _ li))).congr
      (.of_forall ?_)⟩
    intro
    funext v
    exact (apply_ite Prod.snd _ _ _).symm
/-- Stability to differences at the cost of one input level. -/
lemma Tested.lip (h : Tested P c k s Δ) (h' : Tested P' c k s Δ')
    (hn : Nominal P c) (hn' : Nominal P' c)
    (hd : Ev (Small s r (Δ - Δ')))
    (hs : ∀ l : Hy Step, Long r l → SqNominal (edge l) (flipCube P P') c) :
    OBd Budget.base (vsob (s+1)) (vsob (s+1)) (P.response c Δ - P'.response c Δ') r ∧
    OBd Budget.base (vsob (s+1)) (vsob s) (P.miss c Δ - P'.miss c Δ') r := by
  have half (l : Hy Step) (hl : Long r l) := (hs l hl).endpoints
    (.of_forall (dim_edge _).le) (h.flip h' hd hl)
    (fun v _ i hi => by
      interval_cases i
      · simpa using (h.active hn).flip (h'.active hn') v
      · simpa using (h.above hn).flip (h'.above hn') v)
  push_cast at half
  constructor
  · refine long_test (opGauge_evValid ..) fun l hl =>
      ((flip_box_iff (opGauge_evValid ..)).mp
        ((half l hl).1.bound.congr (.of_forall ?_))).2
    intro; funext v; unfold flipCube; split <;> rfl
  · refine long_test (opGauge_evValid ..) fun l hl =>
      ((flip_box_iff (opGauge_evValid ..)).mp
        ((half l hl).2.bound.congr (.of_forall ?_))).2
    intro; funext v; unfold flipCube; split <;> rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
