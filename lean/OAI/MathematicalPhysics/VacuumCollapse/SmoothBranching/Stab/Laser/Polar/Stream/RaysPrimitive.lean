module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial primitives

On a bounded parameter/radius window (each spoke an interval closed
at zero), we need primitives of a smooth-log-polynomial profile and of
the profile divided by radius. This is on positive radius; polynomiality
lets us continue down to zero with the prescribed anchor (constant term
in the face polynomial is zero). We preserve the jet budget and the
retardedness property spoke-by-spoke. [V] K7.

The construction reduces to smooth coefficients times log-monomials.
It uses the averaging integral on smooth functions, integration by
parts, and division of smooth differences by the chord formula. Anchor
uniqueness is just interpolation at logarithmically spaced samples
approaching zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Stream

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Set Filter Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

variable {U X E F G : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {β : Budget}

def Tame (β : Budget) (s : Hy (Set X)) (f : Hy (X → E)) :=
  ∀ x : Hy X, Ev (x ∈ s) → TameAt β f x

theorem tame_pair {x : Hy X} {u : Hy U} (hx : ‖x‖ ≲[β] 1) (hu : ‖u‖ ≲[β] 1) :
    TameAt β (fun p => p) (x, u) :=
  by
    have h : TameAt β (fun _ : ℝ => (x, u)) 0 :=
      (JAt.const hx).prodMk (.const hu)
    exact .id h.val

namespace Tame

variable {s : Hy (Set X)} {f g : Hy (X → E)}

theorem smooth (h : Tame β s f) : Ev (∀ x ∈ s, ContDiffAt ℝ ∞ f x) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).sm

theorem add (h : Tame β s f) (k : Tame β s g) :
    Tame β s (fun x => f x + g x) :=
  fun x hx => (h x hx).add (k x hx)

theorem sub (h : Tame β s f) (k : Tame β s g) :
    Tame β s (fun x => f x - g x) :=
  fun x hx => (h x hx).sub (k x hx)

theorem neg (h : Tame β s f) : Tame β s (fun x => -f x) :=
  fun x hx => (h x hx).neg

theorem const (c : E) : Tame β s (fun _ => c) :=
  fun _ _ => .const (.const _)

theorem bilinear {g : Hy (X → F)} (B : E →L[ℝ] F →L[ℝ] G)
    (h : Tame β s f) (k : Tame β s g) :
    Tame β s (fun x => B (f x) (g x)) := fun x hx => by
  simpa only [mul_one] using (h x hx).bilinear B (k x hx)

theorem smul {a : Hy (X → ℝ)} (h : Tame β s a) (k : Tame β s f) :
    Tame β s (fun x => a x • f x) :=
  h.bilinear (.lsmul ℝ ℝ) k

end Tame

/-- Star along the radius with room to the right. No transverse openness needed. -/
structure Star {A : Type} (s : Set (A × ℝ)) : Prop where
  nonneg {u r} : (u, r) ∈ s → 0 ≤ r
  down {u r t} : (u, r) ∈ s → 0 ≤ t → t ≤ r → (u, t) ∈ s
  right {u r} : (u, r) ∈ s → ∀ᶠ t in 𝓝 r, 0 ≤ t → (u, t) ∈ s

theorem Star.base {A : Type} {s : Set (A × ℝ)} (w : Star s)
    {u : A} {r} (h : (u, r) ∈ s) : (u, 0) ∈ s :=
  w.down h le_rfl (w.nonneg h)

/-- A bounded family of such windows. -/
structure Window (U : Type) [NormedAddCommGroup U] where
  s : Hy (Set (U × ℝ))
  star : Ev (Star s)
  bounded {β : Budget} (x : Hy (U × ℝ)) : Ev (x ∈ s) → ‖x‖ ≲[β] 1

variable {w : Window U}

namespace Window

theorem tame_id (w : Window U) : Tame β w.s (fun x => x) :=
  fun x hx => .id (w.bounded x hx)

theorem tame_radius (w : Window U) : Tame β w.s (fun x => x.2) :=
  fun x hx => (w.tame_id x hx).snd

end Window

def Same (w : Window U) (f g : Hy (U × ℝ → E)) : Prop :=
  Ev (∀ x ∈ w.s, 0 < x.2 → f x = g x)

def PolyLog (β : Budget) (w : Window U) (f : Hy (U × ℝ → E)) : Prop :=
  ∃ F : Hy ((U × ℝ) × ℝ → E), LogChart β w.s F ∧
    Same w f (fun x => F (x, Real.log x.2))

variable {f g : Hy (U × ℝ → E)}

namespace PolyLog

theorem congr (hf : PolyLog β w f) (h : Same w f g) : PolyLog β w g := by
  obtain ⟨F, hF, he⟩ := hf
  refine ⟨F, hF, ?_⟩
  filter_upwards [h, he] with i h he x hx hr using (h x hx hr).symm.trans (he x hx hr)

theorem add (hf : PolyLog β w f) (hg : PolyLog β w g) :
    PolyLog β w (fun x => f x + g x) := by
  obtain ⟨F, hF, ef⟩ := hf
  obtain ⟨G, hG, eg⟩ := hg
  refine ⟨fun p => F p + G p, .real ?_ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hF.poly
    obtain ⟨m, hm⟩ := hG.poly
    refine ⟨max n m, ?_⟩
    filter_upwards [hn, hm] with i h k x hx
    exact ((h x hx).mono (le_max_left ..)).add ((k x hx).mono (le_max_right ..))
  · exact fun b h x hx t ht => (hF.tame b h x hx t ht).add (hG.tame b h x hx t ht)
  · filter_upwards [ef, eg] with i h k x hx hr
    rw [h x hx hr, k x hx hr]

theorem term (n : ℕ) (h : Tame β w.s f) :
    PolyLog β w (fun x => Real.log x.2 ^ n • f x) := by
  refine ⟨fun p => p.2 ^ n • f p.1, .real ?_ ?_, .of_forall (fun _ _ _ => rfl)⟩
  · exact ⟨n, .of_forall fun x _ => .monomial le_rfl (f x)⟩
  · intro b hb x hx t ht
    have hi := tame_pair (w.bounded x hx) ht
    simpa only [one_pow, mul_one] using (hi.snd.pow n).smul
      (hi.fst.comp_left ((h x hx).mono_budget hb))

theorem of_tame (h : Tame β w.s f) : PolyLog β w f := by
  simpa only [pow_zero, one_smul] using term 0 h

theorem induct {P : Hy (U × ℝ → E) → Prop} (h : PolyLog β w f)
    (add : ∀ g g' : Hy (U × ℝ → E), P g → P g' → P (fun x => g x + g' x))
    (congr : ∀ g g', Same w g g' → P g → P g')
    (term : ∀ n : ℕ, ∀ g : Hy (U × ℝ → E), Tame β w.s g →
      P (fun x => Real.log x.2 ^ n • g x)) : P f := by
  obtain ⟨F, hF, ef⟩ := h
  obtain ⟨n, hn⟩ := hF.poly
  let c : Hy (ℕ → U × ℝ → E) :=
    fun j x => P1.coef n (fun t => F (x, t)) j
  have hc (j : ℕ) : Tame β w.s (c j) := by
    intro x hx
    refine JAt.sum (f := fun i x => P1.cw n i j • F (x, i)) (fun i _ => ?_)
    have h := ((w.tame_id x hx).prodMk (.const (.const ‖(i : ℝ)‖))).comp_left
      (hF.tame β le_rfl x hx i (.const _))
    simpa only [mul_one] using (JAt.const (.const ‖P1.cw n i j‖)).smul h
  have hp (k : ℕ) : P (fun x => ∑ j ∈ Finset.range k, Real.log x.2 ^ j • c j x) := by
    induction k with
    | zero =>
      simpa using term 0 _ (.const 0)
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact add _ _ ih (term _ _ (hc k))
  refine congr _ _ ?_ (hp (n + 1))
  filter_upwards [hn, ef] with i h e x hx hr
  rw [e x hx hr]
  exact ((h x hx).eq_series _).symm

theorem bilinear_tame {a : Hy (U × ℝ → F)} (B : F →L[ℝ] E →L[ℝ] G)
    (h : PolyLog β w f) (ha : Tame β w.s a) :
    PolyLog β w (fun x => B (a x) (f x)) := by
  refine h.induct (P := fun g => PolyLog β w (fun x => B (a x) (g x))) ?_ ?_ ?_
  · intro g g' hg hg'
    simp only [map_add]
    exact hg.add hg'
  · intro g g' e hg
    refine hg.congr ?_
    filter_upwards [e] with i h x hx hr using congrArg _ (h x hx hr)
  · intro n g hg
    simp only [map_smul]
    exact .term n (ha.bilinear B hg)

theorem smul_tame {a : Hy (U × ℝ → ℝ)} (h : PolyLog β w f) (ha : Tame β w.s a) :
    PolyLog β w (fun x => a x • f x) :=
  h.bilinear_tame (.lsmul ℝ ℝ) ha

theorem scale (h : PolyLog β w f) (c : ℝ) : PolyLog β w (fun x => c • f x) :=
  h.smul_tame (.const c)

theorem neg (h : PolyLog β w f) : PolyLog β w (fun x => -f x) := by
  simpa only [neg_one_smul] using h.scale (-1)

theorem sub (hf : PolyLog β w f) (hg : PolyLog β w g) :
    PolyLog β w (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

private theorem log_limit (n : ℕ) : Tendsto (fun r => r * Real.log r ^ n) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine (isLittleO_abs_log_rpow_rpow_nhdsGT_zero n
    (neg_lt_zero.mpr zero_lt_one)).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul, Function.comp_apply,
    abs_mul, abs_of_pos hr, abs_pow]
  exact mul_comm ..

private def Small (w : Window U) (f : Hy (U × ℝ → E)) :=
  Ev (∀ u, (u, 0) ∈ w.s → Tendsto (fun r => r • f (u, r)) (𝓝[>] 0) (𝓝 0))

theorem limit (h : PolyLog β w f) :
    Ev (∀ u, (u, 0) ∈ w.s → Tendsto (fun r => r • f (u, r)) (𝓝[>] 0) (𝓝 0)) := by
  refine h.induct (P := Small w) ?_ ?_ ?_
  · intro g g' hg hg'
    filter_upwards [hg, hg'] with i a b u hu
    simp only [smul_add]
    simpa only [add_zero] using (a u hu).add (b u hu)
  · intro g g' he hg
    filter_upwards [w.star, he, hg] with i w e a u hu
    refine (a u hu).congr' ?_
    filter_upwards [self_mem_nhdsWithin, (w.right hu).filter_mono nhdsWithin_le_nhds]
      with r (hr : 0 < r) h
    rw [e _ (h hr.le) hr]
  · intro n g hg
    filter_upwards [hg.smooth] with i hg u hu
    have ht : Tendsto (fun r => g (u, r)) (𝓝[>] 0) (𝓝 (g (u, 0))) :=
      (hg _ hu).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_id'.mpr nhdsWithin_le_nhds))
    simpa only [smul_smul, zero_smul] using (log_limit n).smul ht

end PolyLog

/-! ## Smooth integration along the radius -/

open MeasureTheory

theorem bounded_compact {s : Set X} (h : IsCompact s) {x : Hy X} (hx : Ev (x ∈ s)) :
    ‖x‖ ≲[β] 1 := by
  have h' : TameAt β (fun x => x) x := .of_compact h (fun _ _ => contDiffAt_id) hx
  exact h'.val

private def averageRad (f : U × ℝ → E) (x : U × ℝ) : E :=
  ∫ t in Icc (0 : ℝ) 1, f (x.1, x.2 * t)

private theorem Tame.average (h : Tame β w.s f) : Tame β w.s (averageRad f) := by
  intro x hx
  let g : Hy (U × ℝ → ℝ → E) := fun x t => f (x.1, x.2 * t)
  have hj (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
      TameAt β (Function.uncurry g) (x, t) := by
    have hi := tame_pair (w.bounded (β := β) x hx) (bounded_compact isCompact_Icc ht)
    have hp := hi.fst.snd.mul hi.snd
    simp only [mul_one] at hp
    refine (hi.fst.fst.prodMk hp).comp_left (h _ ?_)
    filter_upwards [w.star, hx, ht] with i w hx ht
    have hr := w.nonneg hx
    exact w.down hx (mul_nonneg hr ht.1) (mul_le_of_le_one_right hr ht.2)
  constructor
  · exact (AllJetAt.setIntegral_compact (K := Icc (0 : ℝ) 1)
      (.of_forall (by intro; exact isCompact_Icc))
      (μ := volume) (fun t ht => (hj t ht).jet)).mono (.const _)
  · have he : Ev (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry g) (x, t)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (hj t ht).sm
    exact fun _ => he.mono fun he => contDiffAt_setIntegral_compact (f := g)
      isCompact_Icc he (by simp)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private theorem average_eq (f : U × ℝ → E) (u : U) (r : ℝ) :
    r • averageRad f (u, r) = ∫ t in (0 : ℝ)..r, f (u, t) := by
  rw [averageRad, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => f (u, t)) r

variable {s : Set (U × ℝ)}

private theorem radial_cont {f : U × ℝ → E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x)
    {u : U} {r : ℝ} (h : (u, r) ∈ s) :
    ContinuousAt (fun t => f (u, t)) r :=
  (hf _ h).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

private theorem radial_integrable (w : Star s) {f : U × ℝ → E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x)
    {u : U} {r : ℝ} (h : (u, r) ∈ s) :
    IntervalIntegrable (fun t => f (u, t)) volume 0 r :=
  ContinuousOn.intervalIntegrable_of_Icc (w.nonneg h) (fun _ ht =>
    (radial_cont hf (w.down h ht.1 ht.2)).continuousWithinAt)

section

variable [CompleteSpace E]

private theorem average_deriv (w : Star s) {f : U × ℝ → E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x)
    {u : U} {r : ℝ} (h : (u, r) ∈ s) (hr : 0 < r) :
    HasDerivAt (fun t => t • averageRad f (u, t)) (f (u, r)) r := by
  simp only [average_eq]
  refine intervalIntegral.integral_hasDerivAt_right (radial_integrable w hf h)
    ?_ (radial_cont hf h)
  have hmem : ∀ᶠ t in 𝓝 r, (u, t) ∈ s := by
    filter_upwards [w.right h, eventually_gt_nhds hr] with t ht h using ht h.le
  obtain ⟨s, hs, hs', hr⟩ := mem_nhds_iff.mp hmem
  exact ContinuousAt.stronglyMeasurableAtFilter hs' (fun _ hx => radial_cont hf (hs hx)) _ hr

/-- Smooth difference quotient, extending across the vertex. -/
theorem Tame.split (hf : Tame β w.s f) :
    ∃ g : Hy (U × ℝ → E), Tame β w.s g ∧
      Ev (∀ x ∈ w.s, f x - f (x.1, 0) = x.2 • g x) := by
  let v : Hy (U × ℝ → E) := fun x => fderiv ℝ f x (0, 1)
  have hv : Tame β w.s v := by
    intro x hx
    simpa only [mul_one] using
      (hf x hx).fderiv.clm_apply (JAt.const (.const ‖((0, 1) : U × ℝ)‖))
  refine ⟨_, hv.average, ?_⟩
  filter_upwards [w.star, hf.smooth, hv.smooth] with i w h h' ⟨u, r⟩ hx
  rw [average_eq]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (u, t))
    ?_ (radial_integrable w h' hx)).symm
  rw [uIcc_of_le (w.nonneg hx)]
  intro t ht
  exact ((h _ (w.down hx ht.1 ht.2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

/-! ## Regular primitive -/

namespace PolyLog

private def RegularPrimitive (β : Budget) (w : Window U) (f : Hy (U × ℝ → E)) :=
  ∃ q : Hy (U × ℝ → E), PolyLog β w q ∧
    Ev (∀ u r, (u, r) ∈ w.s → 0 < r →
      HasDerivAt (fun t => t • q (u, t)) (f (u, r)) r)

private theorem regular_term (n : ℕ) (h : Tame β w.s f) :
    RegularPrimitive β w (fun x => Real.log x.2 ^ n • f x) := by
  induction n generalizing f with
  | zero =>
    refine ⟨_, of_tame h.average, ?_⟩
    simp only [pow_zero, one_smul]
    filter_upwards [w.star, h.smooth] with i w h u r hx hr using average_deriv w h hx hr
  | succ n ih =>
    obtain ⟨q, hq, dq⟩ := ih ((Tame.const ((n + 1 : ℕ) : ℝ)).smul h.average)
    refine ⟨_, (term (n + 1) h.average).sub hq, ?_⟩
    filter_upwards [w.star, h.smooth, dq] with i w h dq u r hx hr
    have d := ((Real.hasDerivAt_log hr.ne').fun_pow (n + 1)).fun_smul
      (average_deriv w h hx hr)
    have ds := d.fun_sub (dq u r hx hr)
    simp only [Nat.add_sub_cancel, smul_smul] at ds
    rw [mul_assoc _ r⁻¹ r, inv_mul_cancel₀ hr.ne', mul_one, mul_comm _ (Real.log r ^ n),
      add_sub_cancel_right] at ds
    simp only [smul_sub, smul_smul]
    simpa only [mul_comm _ (Real.log _ ^ (n + 1))] using ds

theorem regular (h : PolyLog β w f) :
    ∃ q : Hy (U × ℝ → E), PolyLog β w q ∧
      Ev (∀ u r, (u, r) ∈ w.s → 0 < r →
        HasDerivAt (fun t => t • q (u, t)) (f (u, r)) r) := by
  refine h.induct (P := RegularPrimitive β w) ?_ ?_ (fun n _ => regular_term n)
  · rintro f g ⟨p, hp, dp⟩ ⟨q, hq, dq⟩
    refine ⟨_, hp.add hq, ?_⟩
    filter_upwards [dp, dq] with i h k u r hx hr
    simpa only [smul_add] using (h _ _ hx hr).fun_add (k _ _ hx hr)
  · rintro f g e ⟨p, hp, dp⟩
    refine ⟨_, hp, ?_⟩
    filter_upwards [e, dp] with i e h u r hx hr
    rw [← e _ hx hr]
    exact h _ _ hx hr

end PolyLog
end

/-! ## Anchor uniqueness -/

namespace PolyLog

/-- Radial singularity at the vertex with zero finite part. -/
def Anchor (b : ℝ → E) :=
  ∃ (n : ℕ) (p : ℝ → E), P1 n p ∧ p 0 = 0 ∧
    Tendsto (fun t => b t - p (Real.log t)) (𝓝[>] 0) (𝓝 0)

theorem Anchor.add {a b : ℝ → E} (ha : Anchor a) (hb : Anchor b) :
    Anchor (fun t => a t + b t) := by
  obtain ⟨n, p, hp, h0, ht⟩ := ha
  obtain ⟨m, q, hq, k0, kt⟩ := hb
  refine ⟨_, _, (hp.mono (le_max_left n m)).add (hq.mono (le_max_right ..)), ?_, ?_⟩
  · rw [h0, k0, add_zero]
  · simpa only [add_zero, sub_add_sub_comm] using ht.add kt

/-- Sample at positive multiples of a parameter tending to minus infinity,
to recover the value at zero. -/
private theorem poly_at_zero {n : ℕ} {p : ℝ → E}
    (hp : P1 n p) (ht : Tendsto p atBot (𝓝 0)) : p 0 = 0 := by
  let g (i : ℕ) (t : ℝ) := P1.pw n i (-1) • p (t * (i + 1 : ℝ))
  have hi (t : ℝ) : p 0 = ∑ i ∈ Finset.range (n + 1), g i t := by
    have ha : P1 1 (fun r => t * (r + 1)) :=
      (P1.id.add (P1.const 1)).const_smul t
    simpa only [Nat.mul_one, neg_add_cancel, mul_zero] using (hp.comp ha).interp (-1)
  have hg (i : ℕ) : Tendsto (g i) atBot (𝓝 0) := by
    simpa only [smul_zero, Function.comp_apply, id_eq, g] using (ht.comp
      (tendsto_id.atBot_mul_const (show 0 < (i : ℝ) + 1 by positivity))).const_smul
      (P1.pw n i (-1))
  have h := tendsto_finsetSum (Finset.range (n + 1)) (fun i _ => hg i)
  simp only [Finset.sum_const_zero, ← hi] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem Anchor.eq_zero {a : ℝ → E} {v : E} (ha : Anchor a)
    (he : ∀ᶠ r in 𝓝[>] 0, a r = v) : v = 0 := by
  obtain ⟨n, p, hp, h0, ht⟩ := ha
  have h' : Tendsto (fun r => v - p (Real.log r)) (𝓝[>] 0) (𝓝 0) :=
    ht.congr' (he.mono fun _ h => congrArg (· - _) h)
  have ht := h'.comp Real.tendsto_exp_atBot_nhdsGT
  simp only [Function.comp_def, Real.log_exp] at ht
  simpa only [h0, sub_zero] using poly_at_zero ((P1.const v).sub hp) ht

variable [CompleteSpace E]

theorem Anchor.flat {a : ℝ → E} {r : ℝ} (ha : Anchor a) (hr : 0 < r)
    (h : ∀ t ∈ Ioc 0 r, HasDerivAt a 0 t) : a r = 0 := by
  refine ha.eq_zero ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with t ht
  have hd (y) (hy : y ∈ uIcc t r) : HasDerivAt a 0 y := by
    rw [uIcc_of_le ht.2] at hy
    exact h y ⟨ht.1.trans_le hy.1, hy.2⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0)
    hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

/-! ## Singular primitive -/

private def SingularPrimitive (β : Budget) (w : Window U) (f : Hy (U × ℝ → E)) :=
  ∃ b : Hy (U × ℝ → E), PolyLog β w b ∧
    Ev (∀ u r, (u, r) ∈ w.s → 0 < r →
      HasDerivAt (fun t => b (u, t)) (r⁻¹ • f (u, r)) r ∧ Anchor (fun t => b (u, t)))

omit [CompleteSpace E] in
private theorem resol_deriv (n : ℕ) (v : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => Real.log t ^ (n + 1) • (((n + 1 : ℕ) : ℝ)⁻¹ • v))
      (r⁻¹ • (Real.log r ^ n • v)) r := by
  have h := ((Real.hasDerivAt_log hr.ne').fun_pow (n + 1)).smul_const
    (((n + 1 : ℕ) : ℝ)⁻¹ • v)
  rw [smul_smul]
  rw [Nat.add_sub_cancel, smul_smul, mul_assoc _ _ r⁻¹, mul_comm _ (Real.log r ^ n * r⁻¹),
    mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, mul_comm _ r⁻¹] at h
  exact h

private theorem singular_term (n : ℕ) (h : Tame β w.s f) :
    SingularPrimitive β w (fun x => Real.log x.2 ^ n • f x) := by
  obtain ⟨g, hg, e⟩ := h.split
  obtain ⟨q, hq, dq⟩ := (term n hg).regular
  have hf : Tame β w.s (fun x => f (x.1, 0)) :=
    fun x hx => ((w.tame_id x hx).fst.prodMk .zero).comp_left (h _ (by
      filter_upwards [w.star, hx] with i w hx using w.base hx))
  refine ⟨_, (term (n + 1) ((Tame.const (((n + 1 : ℕ) : ℝ)⁻¹)).smul hf)).add
    (hq.smul_tame w.tame_radius), ?_⟩
  filter_upwards [w.star, e, dq, hq.limit] with i w e dq lim u r hx hr
  constructor
  · have d := (resol_deriv n (f (u, 0)) hr).fun_add (dq u r hx hr)
    have he : f (u, r) = f (u, 0) + r • g (u, r) := (sub_eq_iff_eq_add'.mp (e _ hx))
    rw [he, smul_add, smul_add, smul_comm _ r, inv_smul_smul₀ hr.ne']
    exact d
  · refine ⟨n + 1, _, P1.monomial le_rfl (((n + 1 : ℕ) : ℝ)⁻¹ • f (u, 0)), ?_, ?_⟩
    · rw [zero_pow (Nat.succ_ne_zero _), zero_smul]
    · simpa only [add_sub_cancel_left] using lim _ (w.base hx)

private theorem singular_aux (h : PolyLog β w f) : SingularPrimitive β w f := by
  refine h.induct (P := SingularPrimitive β w) ?_ ?_ (fun n _ => singular_term n)
  · rintro f g ⟨p, hp, dp⟩ ⟨q, hq, dq⟩
    refine ⟨_, hp.add hq, ?_⟩
    filter_upwards [dp, dq] with i hp hq u r hx hr
    obtain ⟨d, a⟩ := hp _ _ hx hr
    obtain ⟨d', a'⟩ := hq _ _ hx hr
    rw [smul_add]
    exact ⟨d.fun_add d', a.add a'⟩
  · rintro f g e ⟨p, hp, dp⟩
    refine ⟨_, hp, ?_⟩
    filter_upwards [e, dp] with i e h u r hx hr
    rw [← e _ hx hr]
    exact h _ _ hx hr

/-! ## Canonical choices

The previous existence proofs need choice at several levels. We
want an ordinary operator. Normalize by the anchor. In fact the
value at any endpoint is now fixed by the forcing up to that
endpoint only.
-/

def Reads (a F : ℝ → E) (r : ℝ) :=
  Anchor a ∧ ∀ t ∈ Ioc 0 r, HasDerivAt a (F t) t

def finitePart (F : ℝ → E) (r : ℝ) : E :=
  Classical.epsilon (fun a => Reads a F r) r

omit [CompleteSpace E] in
theorem Anchor.neg {a : ℝ → E} (ha : Anchor a) : Anchor (fun r => -a r) := by
  obtain ⟨n, p, hp, h0, ht⟩ := ha
  refine ⟨n, _, hp.neg, by simp [h0], ?_⟩
  simpa only [neg_zero, ← neg_sub'] using ht.neg

theorem finitePart_eq {a F : ℝ → E} {r : ℝ} (hr : 0 < r) (h : Reads a F r) :
    finitePart F r = a r := by
  let b := Classical.epsilon (fun a => Reads a F r)
  have hb : Reads b F r := Classical.epsilon_spec (show ∃ a, Reads a F r from ⟨_, h⟩)
  rw [← sub_eq_zero, sub_eq_add_neg]
  apply (hb.1.add h.1.neg).flat hr
  intro t ht
  simpa using (hb.2 t ht).fun_add (h.2 t ht).neg

theorem Reads.zero {a F : ℝ → E} {r : ℝ} (h : Reads a F r)
    (hr : 0 < r) (hf : ∀ t ∈ Ioc 0 r, F t = 0) : a r = 0 :=
  h.1.flat hr (fun t ht => hf t ht ▸ h.2 t ht)

def potential (F : U × ℝ → E) (x : U × ℝ) : E :=
  finitePart (fun t => F (x.1, t)) x.2

def Correct (s : Set (U × ℝ)) (F b : U × ℝ → E) :=
  ∀ u r, (u, r) ∈ s → 0 < r →
    HasDerivAt (fun t => b (u, t)) (F (u, r)) r ∧
    ((∀ t ∈ Ioc 0 r, F (u, t) = 0) → b (u, r) = 0)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem unique {a F : U × ℝ → E} (hs : Star s)
    (h : ∀ u r, (u, r) ∈ s → 0 < r →
      HasDerivAt (fun t => a (u, t)) (F (u, r)) r ∧ Anchor (fun t => a (u, t))) :
    (∀ x ∈ s, 0 < x.2 → a x = potential F x) ∧
    Correct s F (potential F) := by
  have hr {u r} (hx : (u, r) ∈ s) (hr : 0 < r) :
      Reads (fun t => a (u, t)) (fun t => F (u, t)) r :=
    ⟨(h u r hx hr).2, fun t ht => (h u t (hs.down hx ht.1.le ht.2) ht.1).1⟩
  have he {u r} (hx : (u, r) ∈ s) (hp : 0 < r) :
      potential F (u, r) = a (u, r) :=
    finitePart_eq hp (hr hx hp)
  refine ⟨fun x hx hp => (he hx hp).symm, ?_⟩
  intro u r hx hp
  constructor
  · refine (h u r hx hp).1.congr_of_eventuallyEq ?_
    filter_upwards [hs.right hx, eventually_gt_nhds hp] with t ht hpos using
      he (ht hpos.le) hpos
  · rw [he hx hp]
    exact (hr hx hp).zero hp

theorem potential_regular (h : PolyLog β w f) :
    PolyLog β w (fun x => x.2⁻¹ • potential f x) ∧
    Ev (Correct w.s f (potential f)) := by
  obtain ⟨q, hq, dq⟩ := h.regular
  have g : Ev ((∀ x ∈ w.s, 0 < x.2 → x.2 • q x = potential f x) ∧
      Correct w.s f (potential f)) := by
    filter_upwards [w.star, dq, hq.limit] with i hw dq lim
    apply unique (a := fun x => x.2 • q x) hw
    intro u r hx hp
    exact ⟨dq u r hx hp, 0, _, P1.zero, rfl, by simpa only [sub_zero] using lim u (hw.base hx)⟩
  refine ⟨hq.congr ?_, g.mono fun h => h.2⟩
  filter_upwards [g] with i h x hx hp
  rw [← h.1 x hx hp, inv_smul_smul₀ hp.ne']

def singularPart (f : U × ℝ → E) := potential fun x => x.2⁻¹ • f x

theorem singular (h : PolyLog β w f) :
    PolyLog β w (singularPart f) ∧
      Ev (∀ u r, (u, r) ∈ w.s → 0 < r →
        HasDerivAt (fun t => singularPart f (u, t)) (r⁻¹ • f (u, r)) r ∧
        ((∀ t ∈ Ioc 0 r, f (u, t) = 0) → singularPart f (u, r) = 0)) := by
  obtain ⟨b, hb, db⟩ := h.singular_aux
  constructor
  · refine hb.congr ?_
    filter_upwards [w.star, db] with i hw db using
      (unique (F := fun x => x.2⁻¹ • f x) hw db).1
  · filter_upwards [w.star, db] with i hw db u r hx hp
    obtain ⟨d, e⟩ := (unique (F := fun x => x.2⁻¹ • f x) hw db).2 u r hx hp
    exact ⟨d, fun hf => e (fun t ht => by simp [hf t ht])⟩

end PolyLog

/-! ## Changes of radial windows -/

/-- Reparametrise and shift a log variable by a smooth function. -/
theorem chart_pull {s : Hy (Set X)} {t : Hy (Set U)} {g : Hy (U × ℝ → E)}
    (hg : LogChart β t g) (h : Tame β s (fun x => x))
    {k : Hy (X → U)} {shift : Hy (X → ℝ)}
    (hk : Tame β s k) (hs : Tame β s shift) (ht : Ev (MapsTo k s t)) :
    LogChart β s (fun p => g (k p.1, p.2 + shift p.1)) := by
  obtain ⟨n, hn⟩ := hg.poly
  refine .real ⟨n, ?_⟩ ?_
  · filter_upwards [hn, ht] with i hn ht x hx
    simpa only [Nat.mul_one] using
      (hn _ (ht hx)).comp (P1.id.add (.const (shift x)))
  · intro γ hγ x hx r hr
    have hi := tame_pair ((h x hx).mono_budget hγ).val hr
    have hj := hi.snd.add (hi.fst.comp_left ((hs x hx).mono_budget hγ))
    exact ((hi.fst.comp_left ((hk x hx).mono_budget hγ)).prodMk hj).comp_left
      (hg.tame γ hγ (k x) (by filter_upwards [hx, ht] with i hx ht using ht hx) _ hj.val)

theorem chart_pull_base {s : Hy (Set X)} {t : Hy (Set U)} {g : Hy (U × ℝ → E)}
    (hg : LogChart β t g) (h : Tame β s (fun x => x))
    {k : Hy (X → U)} (hk : Tame β s k) (ht : Ev (MapsTo k s t)) :
    LogChart β s (fun p => g (k p.1, p.2)) := by
  simpa only [add_zero] using chart_pull hg h hk (.const 0) ht

private theorem chart_cutoff {s t : Set X} {g : Hy (X × ℝ → E)}
    (hg : LogChart β s g) (h : Tame β s (fun x => x))
    {k : X → ℝ} (hk : Tame β s k) (he : ∀ x ∈ t, x ∉ s → ∀ᶠ y in 𝓝 x, k y = 0) :
    LogChart β t (fun p => k p.1 • g p) := by
  obtain ⟨n, hn⟩ := hg.poly
  refine .real ⟨n, ?_⟩ ?_
  · filter_upwards [hn] with i hn x hx
    by_cases hs : x ∈ s
    · exact (hn _ hs).const_smul (k x)
    · simp only [(he _ hx hs).self_of_nhds, zero_smul]
      exact .zero
  · intro γ hγ x hx r hr
    by_cases hs : Ev (x ∈ s)
    · have hi := tame_pair ((h x hs).mono_budget hγ).val hr
      have hj := hi.fst.comp_left ((hk x hs).mono_budget hγ)
      simpa only [mul_one] using hj.smul (hg.tame γ hγ x hs r hr)
    · refine JAt.zero.congr ?_
      filter_upwards [hx, ev_not.mpr hs] with i hx hs
      filter_upwards [continuous_fst.continuousAt.eventually (he _ hx hs)] with p hp
      rw [hp, zero_smul]

theorem Tame.compact {s t : Set X} {h : X → E} (hc : IsCompact t) (hs : s ⊆ t)
    (hh : ∀ x ∈ t, ContDiffAt ℝ ∞ h x) : Tame β s h :=
  fun _ hx => .of_compact hc hh (hx.mono fun hx => hs hx)

namespace RingBox

def ring (d a b : ℝ) : Set (V 4) := {z | |z 0| ≤ d ∧ a ≤ rz z ∧ rz z ≤ b}

theorem rz_ct : Continuous rz := continuous_rad.comp continuous_sp

theorem rz_cd {z : V 4} (hz : 0 < rz z) : ContDiffAt ℝ ∞ rz z :=
  (contDiffAt_rad (rad_pos_iff.mp hz)).comp _ contDiff_sp.contDiffAt

theorem rz_sh (t : ℝ) (z : V 4) : rz (sh t z) = |t| * rz z := by
  rw [sh, rz, sp_tx, rad_smul]
  rfl

theorem compact (d a b : ℝ) : IsCompact (ring d a b) := by
  refine (isCompact_closedBall (0 : V 4) (max d b)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (continuous_apply _).abs continuous_const).inter
      ((isClosed_le continuous_const rz_ct).inter (isClosed_le rz_ct continuous_const))
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp z, norm_tx, Real.norm_eq_abs]
    exact max_le_max hz.1 ((norm_le_rad _).trans hz.2.2)

end RingBox

/-! ## The far primitive (inverted radial variable)

A `Far` datum with the 1/r weight. Use a singular primitive in
`p = r⁻¹`, angular and time variables as parameters. Cut off back over
the full slab; the cutoff is one for r>1, so we get the radial derivative
identity there.
-/

namespace FarEnd
open SmoothBranching.Extensions

open RingBox

def domain (d : ℝ) : Set (V 4 × ℝ) :=
  {x | slab d x.1 ∧ rz x.1 = 1 ∧ x.2 ∈ Ico 0 2}

variable {d p : ℝ} {z u : V 4}

theorem small : domain d ⊆ ring d 1 1 ×ˢ Icc 0 2 :=
  fun x h => ⟨⟨(show |x.1 0| < d from h.1).le, h.2.1.ge, h.2.1.le⟩,
    h.2.2.1, h.2.2.2.le⟩

def win (d : ℝ) : Window (V 4) where
  s := domain d
  star := .of_forall {
    nonneg h := h.2.2.1
    down h h₁ h₂ := ⟨h.1, h.2.1, h₁, h₂.trans_lt h.2.2.2⟩
    right h := (eventually_lt_nhds h.2.2.2).mono fun _ ht h0 =>
      ⟨h.1, h.2.1, h0, ht⟩
  }
  bounded _ hx := bounded_compact ((compact d 1 1).prod isCompact_Icc)
    (hx.mono fun hx => small hx)

def pt (q : V 4 × ℝ) := sh q.2⁻¹ q.1
def unit (z : V 4) := tx (z 0) (dir (sp z))
def coords (z : V 4) := (unit z, (rz z)⁻¹)

theorem unit_sh (hp : 0 < p) (z : V 4) : unit (sh p z) = unit z := by
  rw [unit, sh, tx_zero, sp_tx, dir_smul hp]
  rfl

theorem unit_cd (hz : 0 < rz z) : ContDiffAt ℝ ∞ unit z :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.tx ((contDiffAt_dir (rad_pos_iff.mp hz)).comp _
    contDiff_sp.contDiffAt)

theorem right_inv (z : V 4) : pt (coords z) = z := by
  simp only [pt, coords, inv_inv, sh, unit, tx_zero, sp_tx, rz, rad_smul_dir, tx_sp]

theorem rz_unit (hz : 0 < rz z) : rz (unit z) = 1 := by
  rw [unit, rz, sp_tx, rad_dir (rad_pos_iff.mp hz)]

theorem coords_mem (h : slab d z) (hz : 0 < rz z) (hlt : (rz z)⁻¹ < 2) :
    coords z ∈ domain d :=
  ⟨by simpa only [coords, slab, unit, tx_zero] using h,
    rz_unit hz, (inv_pos.mpr hz).le, hlt⟩

def source (f : V 4 → ℝ) (q : V 4 × ℝ) := -(q.2⁻¹ * f (pt q))

theorem kap_eq (hu : rz u = 1) (hp : 0 < p) :
    kap 1 (pt (u, p)) = p⁻¹ * √(1 + p ^ 2) := by
  rw [pt, kap, rz_sh, hu, abs_of_pos (inv_pos.mpr hp),
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_one, mul_pow,
    Real.sq_sqrt (by positivity)]
  rw [one_pow, mul_add, mul_one, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]

theorem source_poly {f : Hy (V 4 → ℝ)} (hf : Far β d (fun z => kap 1 z * f z)) :
    PolyLog β (win d) (source f) := by
  have hswap : MapsTo Prod.swap (domain d) (farDom d) := by
    rintro ⟨u, p⟩ ⟨hu, he, h0, hp⟩
    refine ⟨h0, ?_, hu⟩
    change ann p u
    rw [ann, he]
    exact ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hp⟩
  have ht : Tame β (win d).s Prod.swap :=
    fun x hx => ((win d).tame_radius x hx).prodMk ((win d).tame_id x hx).fst
  have hq : PolyLog β (win d) (fun x => kap 1 (pt x) * f (pt x)) := by
    obtain ⟨F, hF, e⟩ := hf
    refine ⟨_, chart_pull_base hF (win d).tame_id ht (.of_forall fun hx => hswap hx), ?_⟩
    filter_upwards [e] with i h x hx hr using h x.2 x.1 (hswap hx) hr
  have h : Tame β (win d).s (fun x => (√(1 + x.2 ^ 2))⁻¹) :=
    .compact ((compact d 1 1).prod isCompact_Icc) small (fun _ _ =>
      ((contDiffAt_const.add (contDiffAt_snd.pow _)).sqrt (by positivity)).inv (by positivity))
  refine (hq.smul_tame h).neg.congr ?_
  apply Ev.of_forall
  rintro i ⟨u, p⟩ hx hp
  dsimp only
  rw [smul_eq_mul, kap_eq hx.2.1 hp, mul_comm p⁻¹, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
  rfl

def ratio (x : ℝ × V 4) : V 4 × ℝ := (unit x.2, x.1 * (rz x.2)⁻¹)

def cut (x : ℝ × V 4) :=
  if 0 < rz x.2 then Real.smoothTransition (3 - 2 * (ratio x).2) else 0

def spread (b : V 4 × ℝ → ℝ) (z : V 4) : ℝ :=
  cut (1, z) * b (coords z)

def region (d : ℝ) := {x ∈ farDom d | x.1 < 2 * rz x.2}

variable {x : ℝ × V 4}

theorem cut_eq (hx : 0 < rz x.2) :
    cut x = Real.smoothTransition (3 - 2 * (ratio x).2) :=
  ite_eq_left hx

theorem cut_one (hz : 1 ≤ rz z) : cut (1, z) = 1 := by
  rw [cut_eq (zero_lt_one.trans_le hz)]
  apply Real.smoothTransition.one_of_one_le
  change 1 ≤ 3 - 2 * (1 * (rz z)⁻¹)
  rw [one_mul]
  linarith only [inv_le_one_of_one_le₀ hz]

theorem cut_support (hx : cut x ≠ 0) :
    0 < rz x.2 ∧ 2 * x.1 < 3 * rz x.2 := by
  by_cases h : 0 < rz x.2
  · refine ⟨h, lt_of_not_ge fun hge => hx ?_⟩
    rw [cut_eq h]
    apply Real.smoothTransition.zero_of_nonpos
    rw [ratio, sub_nonpos]
    change 3 ≤ 2 * (x.1 * _)
    rwa [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h]
  · exact (hx (ite_eq_right h)).elim

theorem cut_zero (hx : x ∈ farDom d) (h : x ∉ region d) :
    ∀ᶠ y in 𝓝 x, cut y = 0 := by
  have hle : 2 * rz x.2 ≤ x.1 := le_of_not_gt fun he => h ⟨hx, he⟩
  have hlt : 3 * rz x.2 < 2 * x.1 := by
    rcases lt_max_iff.mp hx.2.1.1 with he|he <;> linarith only [he, hle]
  have he : ∀ᶠ y in 𝓝 x, 3 * rz y.2 < 2 * y.1 :=
    (continuousAt_const.mul (rz_ct.comp continuous_snd).continuousAt).eventually_lt
      (continuousAt_const.mul continuousAt_fst) hlt
  exact he.mono fun y hy => not_ne_iff.mp fun hn => hy.not_ge (cut_support hn).2.le

theorem rz_pos (hx : x ∈ region d) : 0 < rz x.2 := by
  linarith only [hx.1.1, hx.2]

theorem ratio_maps : MapsTo ratio (region d) (domain d) := by
  intro x hx
  have hr := rz_pos hx
  refine ⟨?_, rz_unit hr, mul_nonneg hx.1.1 (inv_pos.mpr hr).le,
    (show x.1 * _ < _ by rw [← div_eq_mul_inv]; exact (div_lt_iff₀ hr).mpr hx.2)⟩
  simpa only [ratio, slab, unit, tx_zero] using hx.1.2.2

theorem region_small : region d ⊆ Icc 0 2 ×ˢ ring d (1 / 4) 2 := by
  intro x hx
  obtain ⟨⟨hp, ⟨ha, hb⟩, hs⟩, he⟩ := hx
  obtain ⟨hr, hp'⟩ := max_lt_iff.mp hb
  refine ⟨⟨hp, hp'.le⟩, (show |x.2 0| < d from hs).le, ?_, hr.le⟩
  rcases lt_max_iff.mp ha with h|h <;> linarith only [he, h]

theorem region_tame {f : ℝ × V 4 → E} (hf : ∀ x : ℝ × V 4,
    0 < rz x.2 → ContDiffAt ℝ ∞ f x) : Tame β (region d) f :=
  .compact (isCompact_Icc.prod (compact ..)) region_small (fun x hx =>
    hf x (lt_of_lt_of_le (by norm_num) hx.2.2.1))

theorem ratio_cd (h : 0 < rz x.2) : ContDiffAt ℝ ∞ ratio x :=
  ((unit_cd h).comp _ contDiffAt_snd).prodMk
    (contDiffAt_fst.mul (((rz_cd h).comp _ contDiffAt_snd).inv h.ne'))

theorem cut_cd (h : 0 < rz x.2) : ContDiffAt ℝ ∞ cut x :=
  (Real.smoothTransition.contDiff.comp_contDiffAt _
    (contDiffAt_const.sub (contDiffAt_const.mul (ratio_cd h).snd))).congr_of_eventuallyEq <|
      ((rz_ct.comp continuous_snd).continuousAt.eventually (eventually_gt_nhds h)).mono
        fun _ h => cut_eq h

theorem coords_sh (hp : 0 < p) (z : V 4) : coords (sh p⁻¹ z) = ratio (p, z) := by
  rw [coords, unit_sh (inv_pos.mpr hp), rz_sh, abs_of_pos (inv_pos.mpr hp), mul_inv, inv_inv]
  rfl

theorem cut_sh (hp : 0 < p) (z : V 4) : cut (1, sh p⁻¹ z) = cut (p, z) := by
  have hp' := inv_pos.mpr hp
  simp only [cut, ratio, rz_sh, abs_of_pos hp', mul_inv, inv_inv, one_mul,
    mul_pos_iff_of_pos_left hp']

theorem far {b : Hy (V 4 × ℝ → ℝ)} (hb : PolyLog β (win d) b) :
    Far β d (spread b) := by
  obtain ⟨B, hB, e⟩ := hb
  have hi : Tame β (region d) (fun x => x) := region_tame fun _ _ => contDiffAt_id
  have hs : Tame β (region d) (fun x => -Real.log (rz x.2)) :=
    region_tame fun _ h => (((rz_cd h).comp _ contDiffAt_snd).log h.ne').neg
  refine ⟨_, chart_cutoff
    (chart_pull hB hi (region_tame fun _ => ratio_cd) hs (.of_forall fun hx => ratio_maps hx))
    hi (region_tame fun _ => cut_cd) (fun _ => cut_zero), ?_⟩
  filter_upwards [e] with i h p z hx hp
  rw [spread, cut_sh hp, coords_sh hp, smul_eq_mul]
  by_cases hr : (p, z) ∈ region d
  · have hz := inv_pos.mpr (rz_pos hr)
    rw [h _ (ratio_maps hr) (mul_pos hp hz)]
    simp only [ratio, Real.log_mul hp.ne' hz.ne', Real.log_inv]
  · rw [(cut_zero hx hr).self_of_nhds, zero_mul, zero_mul]

theorem coords_good (hd : slab d z) (hz : 1 < rz z) : coords z ∈ domain d :=
  coords_mem hd (zero_lt_one.trans hz) ((inv_le_one_of_one_le₀ hz.le).trans_lt (by norm_num))

theorem coords_cd (hz : 0 < rz z) : ContDiffAt ℝ ∞ coords z :=
  (unit_cd hz).prodMk ((rz_cd hz).inv hz.ne')

theorem smooth {b : Hy (V 4 × ℝ → ℝ)} (hb : PolyLog β (win d) b) :
    Ev (∀ z, slab d z → 1 < rz z → ContDiffAt ℝ ∞ (spread b) z) := by
  obtain ⟨B, hB, e⟩ := hb
  filter_upwards [hB.smooth, e] with i hB e z hd hz
  have hr := zero_lt_one.trans hz
  refine ((hB _ (coords_good hd hz) _).comp z ((coords_cd hr).prodMk
    ((coords_cd hr).snd.log (inv_pos.mpr hr).ne'))).congr_of_eventuallyEq ?_
  have h : ∀ᶠ y in 𝓝 z, slab d y :=
    (continuous_apply _).abs.continuousAt.eventually (eventually_lt_nhds hd)
  filter_upwards [h, rz_ct.continuousAt.eventually (eventually_gt_nhds hz)] with y h hy
  rw [spread, cut_one hy.le, one_mul]
  exact e _ (coords_good h hy) (inv_pos.mpr (zero_lt_one.trans hy))

theorem radial {b : V 4 × ℝ → ℝ} {f : V 4 → ℝ}
    (hb : DifferentiableAt ℝ (spread b) z) (hz : 1 < rz z)
    (h : HasDerivAt (fun t => b (unit z, t))
      (((rz z)⁻¹)⁻¹ • source f (coords z)) (rz z)⁻¹) :
    fderiv ℝ (spread b) z (tx 0 (dir (sp z))) = f z := by
  have hr := zero_lt_one.trans hz
  have hu := rz_unit hr
  have he : z = sh (rz z) (unit z) := by
    simpa only [pt, coords, inv_inv] using (right_inv z).symm
  have dp : HasDerivAt (fun t => sh t (unit z)) (tx 0 (dir (sp z))) (rz z) := by
    simpa only [sh, one_smul, unit, tx_zero, sp_tx] using
      (hasDerivAt_const _ (z 0)).tx ((hasDerivAt_id' (rz z)).smul_const (dir (sp z)))
  have de := hb.hasFDerivAt.comp_hasDerivAt_of_eq _ dp he
  have d := h.comp _ (hasDerivAt_inv hr.ne')
  rw [smul_eq_mul, source, right_inv] at d
  simp only [coords, inv_inv] at d
  rw [mul_neg (rz z), neg_mul_neg, ← mul_assoc, ← sq, mul_comm _ (f z), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one] at d
  have he' : unit (unit z) = unit z := by
    rw [unit, dir_eq hu, tx_sp]
  refine de.unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds hz] with t ht
  have ht' := zero_lt_one.trans ht
  have hrz : rz (sh t (unit z)) = t := by rw [rz_sh, abs_of_pos ht', hu, mul_one]
  simp only [Function.comp_apply, spread, cut_one (ht.le.trans hrz.ge), one_mul, coords,
    unit_sh ht', he', hrz]

def potential (f : V 4 → ℝ) := spread (PolyLog.singularPart (source f))

theorem primitive {f : Hy (V 4 → ℝ)}
    (hf : Far β d (fun z => kap 1 z * f z)) :
    let g : Hy (V 4 → ℝ) := potential f
    Far β d g ∧ Ev (∀ z, slab d z →
      (1 < rz z → fderiv ℝ g z (tx 0 (dir (sp z))) = f z) ∧
      ((∀ x, f (tx (z 0) x) = 0) → g z = 0)) := by
  obtain ⟨hb, db⟩ := (source_poly hf).singular
  refine ⟨far hb, ?_⟩
  unfold potential
  filter_upwards [smooth hb, db] with i hb db z hz
  constructor
  · intro hr
    exact radial ((hb _ hz hr).differentiableAt (by simp)) hr
      (db _ _ (coords_good hz hr) (inv_pos.mpr (zero_lt_one.trans hr))).1
  · intro hf
    by_cases hc : cut (1, z) = 0
    · rw [spread, hc, zero_mul]
    obtain ⟨hr, h⟩ := cut_support hc
    change 2 * 1 < 3 * rz z at h
    change 0 < rz z at hr
    have hlt : (rz z)⁻¹ < 2 := by rw [← one_div, div_lt_iff₀ hr]; linarith only [h]
    have he : PolyLog.singularPart (source f) (coords z) = 0 := by
      refine (db _ _ (coords_mem hz hr hlt) (inv_pos.mpr hr)).2 ?_
      intro t _
      simp only [source, pt, sh, unit, tx_zero, hf, mul_zero, neg_zero]
    rw [spread, he, mul_zero]

end FarEnd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Stream
