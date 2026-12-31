module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SweepStage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Oscillatory waves in a box

An amplitude estimate convenient for integration by parts: allow the
amplitude and all its derivatives to grow inversely like the size of the
oscillation (the latter can be tiny, due to complex phase). This lets
us incorporate e.g. a cutoff that only varies sharply in a fringe where
the oscillation is tiny.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open scoped Topology Stabilization.Fixed ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

local notation "P4" => V 4

@[expose] public section
def tone (r : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * z / r)

lemma tone_pos (r : ℝ) (z : ℂ) : 0 < ‖tone r z‖ :=
  norm_pos_iff.mpr (Complex.exp_ne_zero _)

lemma tone_size (r : ℝ) (z : ℂ) :
    ‖tone r z‖ = Real.exp (-(z.im / r)) := by
  simp [tone, Complex.norm_exp, neg_div]

lemma tone_hasFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) {φ : X → ℂ} {x : X} (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt (fun y => tone r (φ y))
      (tone r (φ x) • ((Complex.I / r) • fderiv ℝ φ x)) x := by
  have e (z : ℂ) : Complex.I * z / r = Complex.I / r * z := by ring
  simp only [tone, e]
  exact (h.hasFDerivAt.const_mul _).cexp

variable [Zoom]

section
variable [Early] {z : Hy ℂ}

lemma exp_tiny {x : Hy ℝ} (hx : T ≲ x) (hp : Ev (0 < x)) :
    Real.exp (-x) ≺[poly] 1 := by
  refine Fixed.all_powers.mpr fun n => .of_le (.of_forall (Real.exp_pos _).le) ?_
  simpa only [Real.rpow_natCast] using (exp_tail hx hp n).mono le_of_lt

lemma tone_small (hp : Ev (0 ≤ z.im)) : ‖tone r z‖ ≲[subp] 1 :=
  .of_le (.of_forall (norm_nonneg _)) (filter_all _i => by
    rw [tone_size, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (¡hp) (¡r_pos).le)

lemma tone_tiny (hp : Ev (0 ≤ z.im)) (hz : r ≺[subp] z.im) :
    ‖tone r z‖ ≺[poly] 1 := by
  simp only [tone_size]
  apply exp_tiny <;> ugrow [T_tick, r_pos, hp, hz]

lemma tone_jet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : Hy X} {φ : Hy (X → ℂ)} (h : AllJetAt subp 1 φ x) (k : ℕ) :
    JetAt subp k (‖tone r (φ x)‖ * r⁻¹ ^ k) (fun y => tone r (φ y)) x := by
  have hd : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y) := by
    filter_upwards [(h 1).cd] with i hi
    filter_upwards [hi.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  induction k with
  | zero =>
    refine .of_order_zero ?_ (by simp only [pow_zero, mul_one]; exact .refl _)
    filter_upwards [(h 0).cd] with i hi
    rw [Nat.cast_zero] at hi
    exact ((contDiffAt_const.mul hi).div_const _).cexp
  | succ k ih =>
    have hh : ‖Complex.I / r‖ ≲[subp] r⁻¹ := by
      simp only [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_div]
      ugrow []
    have h' := (AllJetAt.const (x := x) hh).bilinear (.lsmul ℝ ℂ) h.fderiv
    have hj := ih.bilinear (.lsmul ℝ ℂ) (h' k) (.const _)
    refine JetAt.of_hasFDerivAt (hj.mono (by simp only [pow_succ]; ugrow [])) ?_
      (filter_all _i => (¡hd).mono fun _ => tone_hasFDerivAt r)
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [r_pos, r_lt] with i p q
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ((one_le_inv₀ p).mpr q.le))

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

def wave (r : ℝ) (φ : P4 → ℂ) (A : P4 → E) (x : P4) : E :=
  tone r (φ x) • A x

structure Pulsed (P : Hy ℝ) (U : Hy (Set P4)) (φ : Hy (P4 → ℂ))
    (M : Hy ℝ) (A : Hy (P4 → E)) : Prop where
  box : Boxed P U
  over : Ev (Over U A)
  slow {x : Hy P4} : Ev (x ∈ U) → AllJetAt subp 1 φ x
  nonstat {x : Hy P4} : Ev (x ∈ U) → 1 ≲[subp] ‖fderiv ℝ φ x‖
  amp {x : Hy P4} : Ev (x ∈ U) → AllJetAt subp (M / ‖tone r (φ x)‖) A x

namespace Pulsed

variable {P : Hy ℝ} {U : Hy (Set P4)} {φ : Hy (P4 → ℂ)} {M : Hy ℝ} {A : Hy (P4 → E)}

lemma span (h : Pulsed P U φ M A) : Ev (Over U (wave r φ A)) :=
  filter_all _i => (¡h.over).push _ fun _ => smul_zero _

variable [Early]

lemma jet (h : Pulsed P U φ M A) (x : Hy P4) (n : ℕ) :
    JetAt subp n (M * r⁻¹ ^ n) (wave r φ A) x := by
  by_cases hx : Ev (x ∈ U)
  · refine ((tone_jet (h.slow hx) n).bilinear (.lsmul ℝ ℂ) (h.amp hx n) (.const _)).mono ?_
    ugrow []
  · have e := ev_not.mpr hx
    exact JetAt.zero.congr (filter_all _i => (¡h.span) _ (¡e))

lemma cd (h : Pulsed P U φ M A) :
    Ev (Differentiable ℝ (wave r φ A)) :=
  ev_forall.mpr fun x => (h.jet x 1).cd.mono fun hi => hi.differentiableAt (by simp)

lemma cycle (h : Pulsed P U φ M A) :
    Cycle poly M P (Ground.curry (wrap P (wave r φ A))) := by
  refine h.box.cycle h.span subp_poly fun z n =>
    ((h.jet z n).mono_budget subp_poly).mono ?_
  simp only [inv_pow]
  ugrow [Fixed.pow n]

lemma bound (h : Pulsed P U φ M A) (x : Hy P4) :
    ‖wrap P (wave r φ A) x‖ ≲[subp] M :=
  (h.box.jet h.span le_rfl (x := x) fun _ => h.jet _ 0).val.trans (by simp; exact .refl _)

end Pulsed

end

/-!
## Helpers for using pulse estimates
-/

public section

variable [Zoom] {φ : Hy (P4 → ℂ)} {x y : Hy P4}

lemma nonstat_segment
    (h : ∀ ⦃z : Hy P4⦄, Ev (z ∈ segment ℝ x y) → AllJetAt subp 1 φ z)
    (hn : 1 ≲[subp] ‖fderiv ℝ φ y‖) (hd : dist x y ≺[subp] 1) :
    1 ≲[subp] ‖fderiv ℝ φ x‖ := by
  have he := segment_lipschitz (fun _ hz => (h hz).fderiv 1)
  have hc : Ev (‖fderiv ℝ φ y‖ ≤ ‖fderiv ℝ φ x‖ + ‖fderiv ℝ φ x - fderiv ℝ φ y‖) :=
    .of_forall (by
      intro i
      simpa using norm_sub_le (fderiv ℝ φ x) (fderiv ℝ φ x - fderiv ℝ φ y))
  simp only [dist_eq_norm] at hd
  ugrow [hd, he, hn, hc, show Ev (0 ≤ ‖fderiv ℝ φ y‖) from .of_forall (norm_nonneg _)]

variable [Early] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy (P4 → E)} {z : Hy ℂ} {M : Hy ℝ}

lemma amp_slow (hp : Ev (0 ≤ z.im)) (ha : AllJetAt subp M A x) :
    AllJetAt subp (M / ‖tone r z‖) A x :=
  ha.mono (by ugrow [tone_small hp, show Ev (0 < ‖tone r z‖) from .of_forall (tone_pos ..)])

lemma amp_fast (hp : Ev (0 ≤ z.im)) (hb : r ≺[subp] z.im)
    (ha : AllJetAt poly M A x) :
    AllJetAt subp (M / ‖tone r z‖) A x := by
  intro n
  have hm : Ev (0 < ‖tone r z‖) := .of_forall (tone_pos ..)
  refine ⟨(ha n).cd, ?_⟩
  ugrow [(ha n).bound, tone_tiny hp hb, hm, subp_poly]

variable [NormedSpace ℂ E]

lemma tone_poly (h : AllJetAt subp 1 φ x) :
    AllJetAt poly ‖tone r (φ x)‖ (fun y => tone r (φ y)) x := by
  intro n
  refine ((tone_jet h n).mono_budget subp_poly).mono ?_
  simp only [inv_pow]
  ugrow [Fixed.pow n]

lemma wave_poly (h : AllJetAt subp 1 φ x) (ha : AllJetAt poly M A x) :
    AllJetAt poly (‖tone r (φ x)‖ * M) (wave r φ A) x :=
  (tone_poly h).bilinear (.lsmul ℝ ℂ) ha

lemma wave_tiny (h : AllJetAt subp 1 φ x) (ha : AllJetAt poly 1 A x)
    (hp : Ev (0 ≤ (φ x).im)) (hb : r ≺[subp] (φ x).im) :
    Beam.NullJet (wave r φ A) x :=
  .of_poly (wave_poly h ha) (by simpa only [mul_one] using tone_tiny hp hb)

end

/-!
## A flux identity for nonstationary waves

Such a wave can be written as the divergence of waves plus other waves;
all gain in amplitude by the wavelength. The decomposition is compatible
with periodization.
-/

namespace Pulsed
open SmoothBranching.Extensions

def dirC (φ : P4 → ℂ) (i : Fin 4) (x : P4) : ℂ :=
  Complex.I * pd i φ x

def power (φ : P4 → ℂ) (x : P4) : ℝ :=
  ∑ i, (dirC φ i x * conj (dirC φ i x)).re

def velocity (φ : P4 → ℂ) (i : Fin 4) (x : P4) : ℂ :=
  (power φ x)⁻¹ • conj (dirC φ i x)

lemma power_eq (φ : P4 → ℂ) (x : P4) :
    power φ x = ∑ i, ‖pd i φ x‖ ^ 2 := by
  simp only [power, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    dirC, norm_mul, Complex.norm_I, one_mul]

lemma power_lower (φ : P4 → ℂ) (x : P4) :
    ‖fderiv ℝ φ x‖ ^ 2 ≤ 4 * power φ x := by
  rw [power_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_sum_pd φ x) _).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
    (fun i => ‖pd i φ x‖)

lemma pair (φ : P4 → ℂ) (x : P4) (h : power φ x ≠ 0) :
    ∑ i, dirC φ i x * velocity φ i x = 1 := by
  have : ∑ i, dirC φ i x * conj (dirC φ i x) = power φ x := by
    simp only [power, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_sum]
  simp only [velocity, mul_smul_comm, ← Finset.smul_sum, this]
  rw [Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (by exact_mod_cast h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

lemma diff {x : P4} {r : ℝ} {φ : P4 → ℂ} {B : P4 → E}
    (hr : r ≠ 0) (hφ : DifferentiableAt ℝ φ x) (hB : DifferentiableAt ℝ B x)
    (i : Fin 4) :
    r • (pd i (wave r φ B) x - wave r φ (pd i B) x) =
      tone r (φ x) • (dirC φ i x • B x) := by
  have hd := tone_hasFDerivAt r hφ
  have e : pd i (wave r φ B) x =
      pd i (fun y => tone r (φ y)) x • B x + wave r φ (pd i B) x :=
    pd_bilinear (.lsmul ℝ ℂ) hd.differentiableAt hB
  rw [e, add_sub_cancel_right, hd.pd, smul_apply, smul_apply,
    ← smul_assoc, smul_smul _ (dirC _ _ _)]
  congr 1
  change r • (tone r (φ x) * (Complex.I / r * pd i φ x)) =
    tone r (φ x) * (Complex.I * pd i φ x)
  rw [Complex.real_smul]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

omit [NormedSpace ℝ E] in
def flux (φ : P4 → ℂ) (A : P4 → E) (i : Fin 4) (x : P4) : E :=
  velocity φ i x • A x

lemma split {r : ℝ} {U : Set P4} {φ : P4 → ℂ} {A : P4 → E}
    (hr : r ≠ 0) (hp : ∀ x ∈ U, DifferentiableAt ℝ φ x ∧ power φ x ≠ 0)
    (hd : ∀ i, Differentiable ℝ (flux φ A i))
    (ha : Over U (wave r φ A))
    (hf : ∀ i, Over U (wave r φ (flux φ A i)))
    (hg : ∀ i, Over U (wave r φ (pd i (flux φ A i)))) :
    wave r φ A = r • ∑ i, (pd i (wave r φ (flux φ A i)) - wave r φ (pd i (flux φ A i))) := by
  funext x
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply]
  by_cases hx : x ∈ U
  · simp only [Finset.smul_sum, diff hr (hp x hx).1 (hd _ x)]
    simp only [flux, smul_smul (dirC _ _ _) _ _, ← Finset.smul_sum,
      ← Finset.sum_smul, pair _ _ (hp x hx).2, one_smul]
    rfl
  · simp only [(ha _ hx).eq_of_nhds, ((hf _).pd _ _ hx).eq_of_nhds, (hg _ _ hx).eq_of_nhds]
    simp

variable [Zoom] {P : Hy ℝ} {U : Hy (Set P4)} {φ : Hy (P4 → ℂ)}
    {M : Hy ℝ} {A : Hy (P4 → E)} {x : Hy P4}

section
omit [NormedSpace ℂ E]

lemma amp_differentiable (h : Pulsed P U φ M A) :
    Ev (Differentiable ℝ A) := by
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Ev (x ∈ U)
  · exact (h.amp hx 1).cd.mono fun hi => hi.differentiableAt (by simp)
  · filter_upwards [ev_not.mpr hx, h.over] with _ hx ho
    exact differentiableAt_const _ |>.congr_of_eventuallyEq (ho _ hx)

lemma power_large (h : Pulsed P U φ M A) (hx : Ev (x ∈ U)) :
    1 ≲[subp] power φ x := by
  have e : Ev (0 ≤ ‖fderiv ℝ φ x‖ ^ 2 ∧ ‖fderiv ℝ φ x‖ ^ 2 ≤ 4 * power φ x) :=
    .of_forall ⟨sq_nonneg _, power_lower ..⟩
  ugrow [h.nonstat hx, e]

lemma velocity_jet (h : Pulsed P U φ M A) (hx : Ev (x ∈ U)) (i : Fin 4) :
    AllJetAt subp 1 (velocity φ i) x := by
  have hd (i : Fin 4) : AllJetAt subp 1 (dirC φ i) x :=
    (h.slow hx).pd i |>.map (ContinuousLinearMap.mul ℝ ℂ Complex.I)
  have hc (i : Fin 4) : AllJetAt subp 1 (fun y => conj (dirC φ i y)) x :=
    (hd i).map Complex.conjCLE.toContinuousLinearMap
  have hp : AllJetAt subp 1 (power φ) x :=
    .sum fun i _ => (((hd i).mul (hc i)).map Complex.reCLM).mono (by ugrow [])
  have hi : AllJetAt subp 1 (fun y => (power φ y)⁻¹) x := fun n => by
    simpa only [inv_one] using (hp n).inv_real (h.power_large hx)
      (by ugrow [h.power_large hx]) (.const _)
  exact (hi.smul (hc i)).mono (by ugrow [])

lemma partial_amp (h : Pulsed P U φ M A) (i : Fin 4) :
    Pulsed P U φ M (pd i A) :=
  { h with
    over := filter_all _i => (¡h.over).pd _
    amp := fun hx => (h.amp hx).pd i }

end

lemma flux_amp (h : Pulsed P U φ M A) (i : Fin 4) :
    Pulsed P U φ M (flux φ A i) :=
  { h with
    over := filter_all _i => (¡h.over).push _ (fun _ => smul_zero _)
    amp := fun hx =>
      ((h.velocity_jet hx i).bilinear (.lsmul ℝ ℂ) (h.amp hx)).mono (by ugrow []) }

/-- Write as a sum of derivatives and errors; flux and error amplitudes
obey the same estimates. -/
theorem step [Early] (h : Pulsed P U φ M A) :
    ∃ B : Hy (Fin 4 → P4 → E), (∀ i : Fin 4, Pulsed P U φ M (B i)) ∧
      Ev (wrap P (wave r φ A) =
        r • ∑ i, (pd i (wrap P (wave r φ (B i))) - wrap P (wave r φ (pd i (B i))))) := by
  refine ⟨flux φ A, h.flux_amp, ?_⟩
  have hp : Ev (∀ z ∈ U, DifferentiableAt ℝ φ z ∧ power φ z ≠ 0) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => .and ?_ ?_
    · exact (h.slow hz 1).cd.mono fun hi => hi.differentiableAt (by simp)
    · ugrow [h.power_large hz]
  have hd : Ev (∀ i, Differentiable ℝ (flux φ A i)) :=
    eventually_all.mpr fun i => (h.flux_amp i).amp_differentiable
  have hf : Ev (∀ i, Over U (wave r φ (flux φ A i))) :=
    eventually_all.mpr fun i => (h.flux_amp i).span
  have hg : Ev (∀ i, Over U (wave r φ (pd i (flux φ A i)))) :=
    eventually_all.mpr fun i => ((h.flux_amp i).partial_amp i).span
  have hcd : Ev (∀ i, Differentiable ℝ (wave r φ (flux φ A i))) :=
    eventually_all.mpr fun i => (h.flux_amp i).cd
  filter_upwards [r_pos, hp, hd, h.span, hf, hg, hcd, h.box.can]
    with i hr hp hd ha hf hg hcd can
  have ho (j : Fin 4) (_ : j ∈ Finset.univ) := ((hf j).pd j).sub (hg j)
  rw [split hr.ne' hp hd ha hf hg, can.smul (Over.sum ho), can.sum ho]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [can.sub ((hf j).pd j) (hg j), can.pd (hf j) (hcd j)]

end Pulsed

/-!
## Weak smallness of nonstationary waves

Once periodized, a pulsed wave with polynomial amplitude is weakly tiny.
We iterate the flux decomposition, using that derivatives can fall on the
test.
-/

open MeasureTheory

variable [Zoom] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Pulsed

variable [NormedSpace ℂ E] [Early]
    {P : Hy ℝ} {U : Hy (Set P4)} {φ : Hy (P4 → ℂ)} {M : Hy ℝ} {A : Hy (P4 → E)}

lemma weak {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Hy ℝ} {l : Hy (Ground (E →L[ℝ] F))}
    (h : Pulsed P U φ M A) (hl : Cycle subp L P l) (n : ℕ) :
    ‖∫ x in brick 0 P, l.uncurry x (wrap P (wave r φ A) x)‖ ≲[subp] r ^ n * M * L := by
  induction n generalizing A l with
  | zero =>
    -- Absolute values (volume is slow)
    apply Budget.Bound.norm_setIntegral (.of_forall (brick_zero_compact P).measure_lt_top)
    intro x _
    simp only [pow_zero, measureReal_def, brick_volume, ENNReal.toReal_ofReal']
    have hp : Ev (|max P 0| ≤ |P|) := .of_forall
      ((abs_of_nonneg (le_max_right P 0)).le.trans (max_le (le_abs_self _) (abs_nonneg _)))
    have hb : ‖l.uncurry x (wrap P (wave r φ A) x)‖ ≲[subp] L * M :=
      (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall ((l.uncurry x).le_opNorm _))).trans
        ((hl.bound x).mul (h.bound x))
    ugrow [hp, hb, h.box.size]
  | succ n ih =>
    obtain ⟨B, hB, e⟩ := h.step
    -- Left: the integral is r times the sum of integrals of these four terms.
    let f : Hy (Fin 4 → P4 → F) := fun i x => l.uncurry x
      (pd i (wrap P (wave r φ (B i))) x - wrap P (wave r φ (pd i (B i))) x)
    -- Right: cost bound per term via the induction hypothesis
    let cost : Hy (Fin 4 → ℝ) := fun i =>
      ‖∫ x in brick 0 P, pd i l.uncurry x (wrap P (wave r φ (B i)) x)‖ +
      ‖∫ x in brick 0 P, l.uncurry x (wrap P (wave r φ (pd i (B i))) x)‖
    have ci (i : Fin 4) : cost i ≲[subp] r ^ n * M * L := by
      have a := ih (hB i) (hl.pd i)
      simp only [Ground.uncurry_curry] at a
      exact a.add (ih ((hB i).partial_amp i) hl)
    have c : ∑ i, cost i ≲[subp] r ^ n * M * L := by
      simp only [Fin.sum_univ_four]
      exact (((ci _).add (ci _)).add (ci _)).add (ci _)
    -- Integration by parts puts each term into the right form
    have one : Ev (∀ i, IntegrableOn (f i) (brick 0 P) ∧
        ‖∫ x in brick 0 P, f i x‖ ≤ cost i) := eventually_all.mpr fun i => by
      have v := (hB i).cycle
      have w := ((hB i).partial_amp i).cycle
      filter_upwards [hl.time, hl.space, hl.contDiff 1, v.time, v.space,
        v.contDiff 1, (v.pd i).contDiff 0, w.contDiff 0]
        with j lt ls lc vt vs vc dc wc
      have ibp := brick_ibp lt ls lc vt vs vc (.id ..) i
      simp only [Ground.uncurry_curry, ContinuousLinearMap.id_apply] at dc wc ibp
      simp only [f, map_sub]
      have hd := (lc.continuous.clm_apply dc.continuous).continuousOn.integrableOn_compact
        (μ := volume) (brick_zero_compact P)
      have hw := (lc.continuous.clm_apply wc.continuous).continuousOn.integrableOn_compact
        (μ := volume) (brick_zero_compact P)
      refine ⟨hd.sub hw, ?_⟩
      rw [integral_sub hd hw, ibp]
      exact (norm_sub_le ..).trans_eq (by rw [norm_neg])
    simp only [pow_succ', mul_assoc] at c ⊢
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      ((Budget.Bound.refl r).mul c)
    filter_upwards [one, e, r_pos] with j h e hr
    simp only [e, Pi.smul_apply, Finset.sum_apply, map_smul, map_sum]
    change ‖∫ x in brick 0 P, r • ∑ i, f i x‖ ≤ _
    rw [integral_smul, integral_finsetSum _ (fun i _ => (h i).1), norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
      (Finset.sum_le_sum fun i _ => (h i).2)) hr.le

lemma tiny_of_gains {x L : Hy ℝ} (hm : M ≲[poly] 1) (hl : L ≲[poly] 1)
    (h : ∀ n : ℕ, x ≲[subp] r ^ n * M * L) : x ≺[poly] 1 := by
  have hp : Ev (1 ≤ 1 + |M * L| ∧ |M * L| ≤ 1 + |M * L|) :=
    .of_forall ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left one_pos.le⟩
  have : x / (1 + |M * L|) ≺[poly] 1 :=
    Fixed.all_powers.mpr fun n => by ugrow [h n, hp]
  ugrow [this, hm, hl, hp]

public theorem faint (h : Pulsed P U φ M A) (hm : M ≲[poly] 1) :
    Faint P (Ground.curry (wrap P (wave r φ A))) where
  fast := h.cycle.mono hm
  test {l} hl := by
    obtain ⟨L, c, g⟩ := hl
    have e := tiny_of_gains hm c (h.weak g)
    simp only [Real.norm_eq_abs] at e
    simp only [Ground.uncurry_curry]
    ugrow [e]

public theorem integral_tiny (h : Pulsed P U φ M A) (hm : M ≲[poly] 1) :
    ‖∫ x in brick 0 P, wrap P (wave r φ A) x‖ ≺[poly] 1 := by
  apply tiny_of_gains hm (.refl 1)
  intro n
  have hl : Cycle subp 1 P (fun _ _ => ContinuousLinearMap.id ℝ E) :=
    .const (by ugrow [])
  exact h.weak hl n

end Pulsed

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep
