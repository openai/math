module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook.Symbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Correcting voices

For a faded voice, take each hard coefficient and integrate over a
short segment in direction of the spatial velocity. Differentiation
along that velocity cancels the coefficient modulo the (silent) average.
The weights on the coefficients taper at small velocity; so no silence
assumption is needed there.

This produces a correction symbol small enough in value and frequency
derivative. Its spatial derivative can cost slightly more than order.
The bracket still works via the improved pair estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction Ultra.Grow

open Micro Ultra MeasureTheory Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

variable {X E : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Ramp integral -/

def ramp (g : V 4 → X) (w : PS 4) : X :=
  ∫ t in Set.Icc (0:ℝ) 1, (1 - t) • g (w.1 + t • w.2)

def mean (g : V 4 → X) (w : PS 4) : X :=
  ∫ t in Set.Icc (0:ℝ) 1, g (w.1 + t • w.2)

lemma ramp_deriv [CompleteSpace X] {g : V 4 → X}
    (hg : ContDiff ℝ 1 g) (w : PS 4) (hr : DifferentiableAt ℝ (ramp g) w) :
    fderiv ℝ (ramp g) w (w.2, 0) = -g w.1 + mean g w := by
  let v (s : ℝ) := g (w.1 + s • w.2)
  have hv : ContDiff ℝ 1 v := hg.comp (by fun_prop)
  have hd := hasDerivAt_setIntegral_compact (x:=0)
    (K:=Set.Icc (0:ℝ) 1) (μ:=volume)
    (f:=fun r t => (1-t) • v (r+t)) isCompact_Icc
    (fun _ _ => ((contDiff_const.sub contDiff_snd).smul
      (hv.comp (contDiff_fst.add contDiff_snd))).contDiffAt)
  have id (t : ℝ) :
      deriv (fun r => (1-t) • v (r+t)) 0 = (1-t) • deriv v t := by
    change deriv ((1-t) • fun r => v (r+t)) 0 = _
    rw [deriv_const_smul_field, deriv_comp_add_const, zero_add]
  simp only [id] at hd
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (fun t _ => (hasDerivAt_id' t).const_sub _)
      (fun _ _ => (hv.differentiable one_ne_zero _).hasDerivAt)
      intervalIntegrable_const ((hv.continuous_deriv le_rfl).intervalIntegrable ..)] at hd
  let path (r : ℝ) : PS 4 := w + r • (w.2, (0 : V 4))
  have hp : HasDerivAt path (w.2, 0) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const
      (w.2, (0 : V 4))).const_add w)
  have hp0 : path 0 = w := by simp [path]
  refine (hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm).unique ?_
  simpa [v, path, Function.comp_def, ramp, mean, add_smul, add_assoc,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc, integral_neg] using hd

section
variable {b : Budget}

lemma compact_jet {x : Hy E} {A : Hy ℝ} {f : Hy (E → ℝ → X)}
    (hc : ∀ k : ℕ, Ev (∀ t ∈ Set.Icc (0:ℝ) 1,
      ContDiffAt ℝ k (fun p : E × ℝ => f p.1 p.2) (x,t)))
    (hj : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0:ℝ) 1) → AllJetAt b A (fun y => f y t) x) :
    AllJetAt b A (fun y => ∫ t in Set.Icc (0:ℝ) 1, f y t) x := by
  intro k
  obtain ⟨c, hb, -, hd⟩ := jetAt_uniform b (· ∈ Set.Icc (0:ℝ) 1)
    (fun _ => k) (fun _ => A) (fun t y => f y t) (fun _ => x) (fun t ht => hj t ht k)
  refine .of_bound (B:=c * |A|) (by ugrow [hb]) ?_
  filter_upwards [hc k, hd] with _ hc hd
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc hc (by simp), jnorm_le_iff.mpr fun j h => ?_⟩
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun t ht => (hc t ht).of_le (by exact_mod_cast h))]
  exact (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun t ht => jnorm_le_iff.mp (hd t ht).2 _ h)).trans (by simp)

lemma jet_scale {x : Hy E} {A c : Hy ℝ} {f : Hy (E → X)}
    (h : AllJetAt b 1 f x) (hc : c ≲[b] A) :
    AllJetAt b A (fun y => c • f y) x := by
  simpa only [mul_one] using! h.const_smul hc

lemma cd_jet {g : Hy (E → X)} (hg : ∀ x : Hy E, AllJetAt b 1 g x) (k : ℕ) :
    Ev (ContDiff ℝ k g) :=
  (ev_forall.mpr (fun x => (hg x k).cd)).mono contDiff_iff_contDiffAt.mpr

lemma ramp_jet {g : Hy (V 4 → X)} (hg : ∀ y : Hy (V 4), AllJetAt b 1 g y)
    (w : Hy (PS 4)) : AllJetAt b 1 (ramp g) w := by
  refine compact_jet (fun k => (cd_jet hg k).mono fun h _ _ => ?_) fun t ht => ?_
  · fun_prop
  have hid : AllJetAt b 1 (fun z => -w + z) w :=
    AllJetAt.comp_add_left (f:=fun z => z) _ (.id (by simp only [neg_add_cancel, norm_zero]; ugrow []))
  have hb : t ≲[b] 1 := .of_le (ht.mono fun h => h.1) (ht.mono fun h => h.2)
  refine jet_scale (AllJetAt.comp_centered (f:=fun z : PS 4 => z.1 + t • z.2) (hg _) ?_) (by ugrow [hb])
  refine (hid.fst.add (jet_scale hid.snd hb)).congr (.of_forall (.of_forall ?_))
  intro
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, smul_add, smul_neg]
  abel

lemma shrink {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Hy (E → X)} {x : Hy E} {g : Hy (X → Y)} {A B : Hy ℝ}
    (hf : AllJetAt b A f x) (ha : A ≲[b] 1) (hg : AllJetAt b B g (f x)) :
    AllJetAt b (B * A) (fun y => g (f y) - g (f x)) x := by
  intro k
  have h := AllJetAt.bilinear (.compL ℝ E X Y)
    ((hf.mono ha).comp_left hg.fderiv) hf.fderiv
  refine (JetAt.of_hasFDerivAt (h k) ?_ ?_).of_le (.of_forall (Nat.le_succ k))
  · simp only [sub_self, norm_zero]; ugrow []
  · filter_upwards [(hf 1).cd, (hg 1).cd] with _ hf hg
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually
      (hg.eventually (by simp))] with y h k
    exact (((k.differentiableAt (by simp)).hasFDerivAt.comp _
      (h.differentiableAt (by simp)).hasFDerivAt).sub_const _)

end

/-! ## Straight-segment silence -/

variable [Tone] [Freq]

local notation "N" => Freq.N

def R : Hy ℝ := N ^ (1 + γ)
def d : Hy ℝ := N ^ (-1 + γ)
def chord : Hy ℝ := d * R

/-- Normalized input. -/
def bits (S : Score X) : Hy (V 4 → X) :=
  fun x => S.input (R⁻¹ • x)

structure Soft (S : Score X) : Prop where
  periodic : Ev (TPer S.input)
  jet (x : Hy (V 4)) : AllJetAt subpow 1 (bits S) x
  silent (y u : Hy (V 4)) : ‖u‖ ≐ₛ 1 → ‖mean S.input (y, d • u)‖ ≺ₛ 1
  velocity : Normal 0 S.e

attribute [local price_def] chord d R ρ δ Active

omit [Freq] in
lemma glimits : 0 < γ ∧ γ ≤ 1 / 10000 := by
  constructor
  · exact γpos
  · unfold γ
    linarith [Tone.le]

omit [Tone] in
lemma big : 1 ≺ₛ N ∧ Ev (0 < N) := ⟨Freq.huge.one_strict, Freq.huge.pos⟩

lemma dsmall : d ≺ₛ 1 := by aprice [big, glimits]
lemma dmargin : d * chord ≺ₛ 1 := by aprice [big, glimits]
lemma margin : chord ≺ₛ N := by aprice [big, glimits]
lemma clarge : 1 ≲ₛ chord := by aprice [big, glimits]
lemma cprice : chord ≲ₛ R := by aprice [big, glimits]

lemma Active.time {z : Hy (PS 4)} (hz : Active z) :
    R * brk z.2 ^ (-δ) ≲ₛ 1 := by
  aprice [glimits, big, hz]

lemma Active.stride {z : Hy (PS 4)} (hz : Active z) :
    chord * brk z.2 ^ (ρ-1) ≲ₛ 1 := by
  aprice [glimits, big, hz.beyond, brk_ev z.2]

lemma Normal.small_zoom {e : Hy (PS 4 → E)} (h : Normal 0 e)
    (z : Hy (PS 4)) :
    AllJetAt subpow (brk z.2 ^ (ρ-1)) (fun u => e (symZoom ρ δ z u) - e z) 0 := by
  let f : Hy (PS 4 → PS 4) := fun u =>
    (brk z.2 ^ (-δ) • u.1, brk z.2 ^ (ρ-1) • u.2)
  have hid : AllJetAt subpow 1 (fun u : PS 4 => u) 0 :=
    .id (by simp only [norm_zero]; ugrow [])
  have hr : -δ ≤ ρ-1 := by unfold δ ρ; linarith [glimits.2]
  have hf : AllJetAt subpow (brk z.2 ^ (ρ-1)) f 0 :=
    (jet_scale hid.fst (brk_pow_mono _ hr)).prodMk (jet_scale hid.snd .rfl)
  have ha : brk z.2 ^ (ρ-1) ≲ₛ 1 := by
    simpa only [Real.rpow_zero] using!
      (brk_pow_mono (b:=subpow) z.2 (sub_nonpos.mpr zone.le))
  have hf0 : Ev (f 0 = 0) := .of_forall (by simp [f])
  have := shrink hf ha ((h.allJet z).congr_point (hf0.mono Eq.symm))
  simp only [Real.rpow_zero, one_mul] at this
  refine this.congr (hf0.mono fun h0 => .of_forall fun u => ?_)
  rw [h0, symZoom_zero]
  unfold symZoom zoom
  simp only [f, smul_smul, ← Real.rpow_add (brk_pos _), neg_zero, zero_add,
    add_sub_cancel]

def phasePt (S : Score X) : Hy (PS 4 → PS 4) :=
  fun z => (R • z.1, chord • S.e z)

def kernel (S : Score X) : Hy (PS 4 → X) :=
  fun z => ramp (bits S) (phasePt S z)

def average (S : Score X) : Hy (PS 4 → X) :=
  fun z => mean S.input (z.1, d • S.e z)

lemma rnz : Ev (R ≠ 0) := (Freq.huge.rpow_pos _).mono ne_of_gt

omit [NormedSpace ℝ X] in
lemma unscale (S : Score X) [UIdx] (h : R ≠ 0) (z : PS 4) (t : ℝ) :
    bits S ((phasePt S z).1 + t • (phasePt S z).2) =
      S.input (z.1 + t • d • S.e z) := by
  simp only [bits, phasePt, chord, smul_add, inv_smul_smul₀ h]
  rw [mul_comm d, mul_smul, smul_comm t R, inv_smul_smul₀ h]

variable {S : Score X} {z : Hy (PS 4)}

namespace Soft

lemma per (h : Soft S) :
    Ev (∀ ξ, TPer (fun y => kernel S (y, ξ))) := by
  filter_upwards [h.periodic, h.velocity.per, rnz] with _ hp hv hr ξ y k
  have he : S.e (y + grid k, ξ) = S.e (y, ξ) := hv ξ y k
  unfold kernel ramp
  simp only [unscale _ hr, he]
  congr 1
  funext t
  rw [add_right_comm, hp]

lemma value (h : Soft S) (z : Hy (PS 4)) : ‖kernel S z‖ ≲ₛ 1 :=
  (ramp_jet h.jet _).val

lemma zoom (h : Soft S) (hz : Active z) :
    AllJetAt subpow 1 (fun u => kernel S (symZoom ρ δ z u)) 0 := by
  refine AllJetAt.comp_centered (f:=fun u => phasePt S (symZoom ρ δ z u)) (ramp_jet h.jet _) ?_
  have hi : AllJetAt subpow 1 (fun u : PS 4 => u) 0 :=
    .id (by simp only [norm_zero]; ugrow [])
  have hv := ((h.velocity.small_zoom z).const_smul (.refl chord)).mono hz.stride
  refine ((jet_scale hi.fst hz.time).prodMk hv).congr (.of_forall (.of_forall ?_))
  intro
  rw [symZoom_zero]
  simp [phasePt, symZoom, Micro.zoom, mul_smul, smul_add, smul_sub]

lemma avg (_ : Soft S) (z : Hy (PS 4)) : ‖average S z‖ ≲ₛ 1 := by
  refine Budget.Bound.norm_setIntegral (.of_forall isCompact_Icc.measure_lt_top) fun _ _ => ?_
  simpa using! S.level _

lemma vel (h : Soft S) (z : Hy (PS 4)) : ‖S.e z‖ ≲ₛ 1 := by
  simpa only [Real.rpow_zero] using! h.velocity.val z

/-! ## Directional differentiation -/

def Jacobian (S : Score X) : Hy (PS 4 → PS 4 →L[ℝ] X) :=
  fun z => fderiv ℝ (ramp (bits S)) (phasePt S z)

lemma jac (h : Soft S) (z : Hy (PS 4)) : ‖Jacobian S z‖ ≲ₛ 1 :=
  (ramp_jet h.jet _).fderiv.val

lemma rampDiff (h : Soft S) :
    Ev (Differentiable ℝ (ramp (bits S))) :=
  (cd_jet (ramp_jet h.jet) 1).mono fun hc => hc.differentiable (by simp)

lemma der (h : Soft S) (z : Hy (PS 4)) :
    Ev (DifferentiableAt ℝ (kernel S) z ∧
      ∀ u, fderiv ℝ (kernel S) z u =
        Jacobian S z (R • u.1, chord • fderiv ℝ S.e z u)) := by
  filter_upwards [h.rampDiff, h.velocity.sized.diff] with _ hr hv
  have hd := (hr (phasePt S z)).hasFDerivAt.comp _
    ((hasFDerivAt_fst.const_smul R).prodMk ((hv z).hasFDerivAt.const_smul chord))
  exact ⟨hd.differentiableAt, fun u => DFunLike.congr_fun hd.fderiv u⟩

lemma xCost (h : Soft S) i (z : Hy (PS 4)) :
    ‖px i (kernel S) z‖ ≲ₛ R := by
  have hv : ‖px i S.e z‖ ≲ₛ 1 := by
    simpa only [Real.rpow_zero] using! (h.velocity.px i).val z
  have he : Ev (px i (kernel S) z =
      Jacobian S z (R • Pi.single i 1, chord • px i S.e z)) :=
    (h.der z).mono fun p => p.2 _
  vgrow [he, h.jac z, hv, cprice]

lemma freqCost (h : Soft S) i (z : Hy (PS 4)) :
    ‖pξ i (kernel S) z‖ ≲ₛ chord * brk z.2 ^ (0-1:ℝ) := by
  have he : Ev (pξ i (kernel S) z =
      Jacobian S z (R • (0:V 4), chord • pξ i S.e z)) :=
    (h.der z).mono fun p => p.2 _
  simp only [smul_zero] at he
  vgrow [he, h.jac z, (h.velocity.pξ i).val z]

end Soft

variable {m : ℝ}

def drift (S : Score X) (a : Hy (PS 4 → E)) : Hy (PS 4 → E) :=
  fun z => fderiv ℝ a z (S.e z, 0)

omit [Tone] [NormedSpace ℝ X] in
lemma drift_eq (S : Score X) (a : Hy (PS 4 → E)) :
    Ev (drift S a = fun z => ∑ i, S.e z i • px i a z) :=
  .of_forall (funext fun z => by simp [drift, fderiv_phase])

omit [Tone] [NormedSpace ℝ E] in
lemma tiny_sum_bd {ι : Type} {t : Finset ι} {v : Hy (ι → E)} {A : Hy ℝ}
    (h : ∀ i, ‖v i‖ ≲ₛ A) : ‖∑ i ∈ t, v i‖ ≲ₛ A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    vgrow [h i, ih]

lemma Normal.drift_bd (h : Soft S)
    {a : Hy (PS 4 → E)} (ha : Normal m a) (z : Hy (PS 4)) :
    ‖drift S a z‖ ≲ₛ brk z.2 ^ m := by
  simp only [drift, fderiv_phase, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  refine tiny_sum_bd fun i => ?_
  have hv : ‖S.e z i‖ ≲ₛ 1 :=
    (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))) (h.vel z))
  vgrow [hv, (ha.px i).val z]

namespace Soft

lemma ramp_flow [CompleteSpace X] (h : Soft S) (z : Hy (PS 4)) :
    Ev (Jacobian S z (chord • S.e z, 0) = - S.input z.1 + average S z) := by
  have hc := cd_jet h.jet 1
  simp only [Nat.cast_one] at hc
  filter_upwards [hc, h.rampDiff, rnz] with _ hc hr hn
  refine (ramp_deriv hc _ (hr (phasePt S z))).trans ?_
  unfold mean
  simp only [unscale _ hn]
  simp only [bits, phasePt, inv_smul_smul₀ hn]
  rfl

lemma drift_kernel [CompleteSpace X] (h : Soft S) (z : Hy (PS 4)) :
    ‖d • drift S (kernel S) z - (- S.input z.1 + average S z)‖ ≺ₛ 1 := by
  have he : Ev (d • drift S (kernel S) z - (- S.input z.1 + average S z) =
      Jacobian S z (0, (d*chord) • drift S S.e z)) := by
    filter_upwards [h.der z, h.ramp_flow z] with _ hd hf
    unfold drift
    rw [hd.2, ← hf, ← map_smul, ← map_sub]
    simp [chord, mul_smul]
  have hv : ‖drift S S.e z‖ ≲ₛ 1 := by
    simpa only [Real.rpow_zero] using! h.velocity.drift_bd h z
  vgrow [he, hv, h.jac z, dmargin]

end Soft

lemma Burst.of_active {a : Hy (PS 4 → E)}
    (per : Ev (∀ ξ, TPer (fun x => a (x, ξ))))
    (on : ∀ z : Hy (PS 4), Active z → AllJetAt subpow (brk z.2 ^ m) (fun u => a (symZoom ρ δ z u)) 0)
    (off : ∀ z : Hy (PS 4), ¬Active z → Ev (a =ᶠ[𝓝 z] 0)) : Burst a where
  off := off
  tempers := by
    refine ⟨m, fun _ => per, fun z _ j _ => ?_⟩
    by_cases hz : Active z
    · exact on z hz j
    · refine JetAt.zero.congr ((off z hz).mono fun e => ?_)
      have hc : Tendsto (symZoom ρ δ z) (𝓝 0) (𝓝 z) := by
        simpa only [symZoom_zero] using (symZoom_cd (k:=0) (z:=z) (ρ:=ρ) (δ:=δ)).continuous.tendsto 0
      exact e.comp_tendsto hc

protected lemma Burst.sum {ι : Type} {t : Finset ι} {a : Hy (ι → PS 4 → E)}
    (h : ∀ i, Burst (a i)) : Burst (fun z => ∑ i ∈ t, a i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Burst.drift' {a : Hy (PS 4 → E)} (ha : Burst a) (h : Soft S) :
    Burst (drift S a) := by
  refine Burst.congr ?_ ((drift_eq ..).mono Eq.symm)
  refine Burst.sum fun i => ?_
  have hi : Normal 0 (fun z => S.e z i) := h.velocity.apply i
  exact (ha.px i).bilinear hi.sized.tempers (ContinuousLinearMap.lsmul ℝ ℝ).flip

/-! ## The correction -/

def green (S : Score X) (M : Hy (PS 4 → X →L[ℝ] E)) : Hy (PS 4 → E) :=
  fun z => d • M z (kernel S z)

namespace Soft

variable {M : Hy (PS 4 → X →L[ℝ] E)}

lemma green_fleck (h : Soft S) (hn : Normal m M) (hb : Burst M) :
    Fleck m (green S M) where
  val z := by
    unfold green
    vgrow [hn.val z, h.value z, dsmall, brk_pow_pos z.2 m]
  toBurst := by
    refine Burst.of_active (m:=m) ?_ (fun z hz => ?_) fun z hz => ?_
    · filter_upwards [hn.per, h.per] with _ hp hk ξ y k
      dsimp only [green]
      dsimp only [TPer] at hp hk
      rw [hp ξ y k, hk ξ y k]
    · simpa only [green, mul_one, one_mul] using!
        (((hn.weaken zone.le zone.nonneg).allJet z).clm_apply (h.zoom hz)).const_smul dsmall.bound
    · refine (hb.off z hz).mono fun e => e.mono fun w hw => ?_
      dsimp only [green]
      rw [hw]
      simp

lemma green_der (h : Soft S) (hn : Normal m M) (z u : Hy (PS 4)) :
    Ev (fderiv ℝ (green S M) z u =
      d • (M z (fderiv ℝ (kernel S) z u) + fderiv ℝ M z u (kernel S z))) := by
  filter_upwards [hn.sized.diff, h.der z] with _ hm hd
  exact DFunLike.congr_fun (((hm z).hasFDerivAt.clm_apply hd.1.hasFDerivAt).const_smul d).fderiv u

lemma green_x (h : Soft S) (hn : Normal m M) (i) (z : Hy (PS 4)) :
    ‖px i (green S M) z‖ ≲ₛ chord * brk z.2 ^ m := by
  have hd : Ev (px i (green S M) z =
      d • (M z (px i (kernel S) z) + px i M z (kernel S z))) :=
    h.green_der hn z _
  have hc : d * R ≲ₛ chord := .rfl
  vgrow [hd, hc, clarge, dsmall, hn.val z, h.xCost i z, (hn.px i).val z, h.value z]

lemma green_freq (h : Soft S) (hn : Normal m M) (hb : Burst M) (i) :
    Fleck (m-1) (pξ i (green S M)) where
  toBurst := (h.green_fleck hn hb).toBurst.pξ i
  val z := by
    have hd : Ev (pξ i (green S M) z =
        d • (M z (pξ i (kernel S) z) + pξ i M z (kernel S z))) :=
      h.green_der hn z _
    have hr : brk z.2 ^ m * brk z.2 ^ (0-1:ℝ) ≲ₛ brk z.2 ^ (m-1) := by
      simp only [← Real.rpow_add (brk_pos _), ← add_sub_assoc, add_zero]
      exact .rfl
    vgrow [hd, hr, hn.val z, (hn.pξ i).val z, h.value z, h.freqCost i z,
      dmargin, dsmall, brk_pow_pos z.2 (m-1)]

lemma avg_fleck (h : Soft S) (hn : Normal m M) (hb : Burst M) (ht : Taper S.e m M)
    (z : Hy (PS 4)) :
    ‖M z (average S z)‖ ≺ₛ brk z.2 ^ m := by
  by_cases hz : Active z
  · by_cases he : 1 ≲ₛ ‖S.e z‖
    · have hs : ‖average S z‖ ≺ₛ 1 := h.silent _ _ ⟨h.vel z, he⟩
      vgrow [hn.val z, hs, brk_pow_pos z.2 m]
    · vgrow [ht z hz he, h.avg z]
  · have h0 : Ev (M z (average S z) = 0) := (hb.low hz).mono fun e => by rw [e]; rfl
    vgrow [h0, brk_pow_pos z.2 m]

lemma green_drift [CompleteSpace X] (h : Soft S)
    (hn : Normal m M) (hb : Burst M) (ht : Taper S.e m M) (z : Hy (PS 4)) :
    ‖drift S (green S M) z + M z (S.input z.1)‖ ≺ₛ brk z.2 ^ m := by
  have he : Ev (drift S (green S M) z + M z (S.input z.1) =
      M z (average S z) +
      M z (d • drift S (kernel S) z - (- S.input z.1 + average S z)) +
      d • drift S M z (kernel S z)) := by
    filter_upwards [h.green_der hn z (S.e z, 0)] with _ hd
    dsimp only [drift] at *
    rw [hd, smul_add, map_sub, map_smul, map_add, map_neg]
    abel
  vgrow [he, hn.val z, h.drift_kernel z, h.value z, hn.drift_bd h z,
    h.avg_fleck hn hb ht z, dsmall, brk_pow_pos z.2 m]

end Soft

structure Repair (m : ℝ) (c : Hy (PS 4 → E)) : Prop extends Fleck m c where
  freq (i) : Fleck (m-1) (pξ i c)
  space (i) (z : Hy (PS 4)) : ‖px i c z‖ ≲ₛ chord * brk z.2 ^ m

variable {a c : Hy (PS 4 → E)}

lemma Repair.twice (h : Repair m c) : Twice m c where
  toSized := h.toFleck.sized
  cost i z := by
    by_cases hz : Active z
    · refine (h.space i z).trans ?_
      simp only [Real.rpow_add (brk_pos _)]
      have hc : chord ≲ₛ brk z.2 ^ (5*γ) := by
        aprice [hz.beyond, big, glimits, brk_ev z.2]
      ugrow [hc]
    · vgrow [(h.toBurst.px i).low hz]

/-- Solve the short transport problem. -/
lemma solve [CompleteSpace X] (h : Soft S) (ha : Hush S True m a) :
    ∃ c : Hy (PS 4 → E), Repair m c ∧ Fleck m (drift S c + a) := by
  obtain ⟨M, hb, hn, ht, he⟩ := ha.rep
  have hc : Repair m (green S M) :=
    ⟨h.green_fleck hn hb, h.green_freq hn hb, h.green_x hn⟩
  refine ⟨_, hc, (hc.toBurst.drift' h).add ha.toBurst, fun z => ?_⟩
  simp only [Pi.add_apply]
  have eq : Ev (drift S (green S M) z + a z =
      drift S (green S M) z + M z (S.input z.1) + (a z - M z (S.input z.1))) :=
    .of_forall (by intro; abel)
  vgrow [eq, he z, h.green_drift hn hb (ht trivial) z]

/-! ## Energy commutators -/

variable {I : Type} [Fintype I] [DecidableEq I]

def inject (I : Type) [Fintype I] [DecidableEq I] :
    ℝ →L[ℝ] Matrix I I ℂ :=
  .toSpanSingleton ℝ 1

def eye (p : PS 4 → ℝ) : MSym 4 I I :=
  fun z => p z • 1

def comm (T U : FOp 4 I I) : FOp 4 I I :=
  Complex.I • (adj T ∘ₗ U - U ∘ₗ T)

section
omit [Tone] [Freq]
variable (p : PS 4 → ℝ) (a : MSym 4 I I)

lemma eye_mul : eye p * a = a * eye p := by
  funext z
  simp [eye]

lemma eye_star (z) : ((eye p : MSym 4 I I) z)ᴴ = eye p z := by
  simp [eye]

lemma eye_x (h : Differentiable ℝ p) (i) :
    px i (eye p : MSym 4 I I) = eye (px i p) :=
  funext (px_clm (inject I) h i)

lemma eye_ξ (h : Differentiable ℝ p) (i) :
    pξ i (eye p : MSym 4 I I) = eye (pξ i p) :=
  funext (pξ_clm (inject I) h i)

lemma eye_bracket (h : Differentiable ℝ p) : pbracket a (eye p) = -pbracket (eye p) a := by
  funext z
  simp only [Pi.neg_apply, pbracket, eye_x _ h, eye_ξ _ h, ← Finset.sum_neg_distrib]
  simp [eye]

lemma eye_cancel (h : Differentiable ℝ p) :
    Complex.I • (weyl (eye p * a + ih • pbracket (eye p) a) -
      weyl (a * eye p + ih • pbracket a (eye p))) =
    weyl (pbracket (eye p) a) := by
  rw [eye_mul, eye_bracket _ _ h, ← map_sub, add_sub_add_left_eq_sub, smul_neg,
    sub_neg_eq_add, ← add_smul, map_smul, smul_smul, show Complex.I * (ih + ih) = 1 by
      unfold ih
      field_simp
      ring, one_smul]

omit [DecidableEq I] [Fintype I]
variable (T U V : FOp 4 I I)

lemma comm_add : comm T (U + V) = comm T U + comm T V := by
  simp only [comm, LinearMap.comp_add, LinearMap.add_comp, ← smul_add, add_sub_add_comm]

lemma sub_comm_op : comm (T - U) V = comm T V - comm U V := by
  rw [comm, comm, comm, adj_sub, LinearMap.sub_comp, LinearMap.comp_sub,
    sub_sub_sub_comm]
  exact smul_sub ..

end

variable {p q : Hy (PS 4 → ℝ)}
variable {a c : Hy (MSym 4 I I)}
variable {T U T' : Hy (FOp 4 I I)}

omit [Tone] in
lemma Normal.scalar (hp : Normal m p) : Normal m (eye (I:=I) p) :=
  hp.map (inject I)

lemma Rustle.scalar (hp : Rustle S True m p) :
    Rustle S True m (eye (I:=I) p) :=
  hp.map (inject I)

def Velocity (S : Score X) (p : Hy (PS 4 → ℝ)) : Prop :=
  Ev (∀ z i, pξ i p z = S.e z i)

omit [NormedSpace ℝ X] in
lemma nominal_bracket (hc : Repair m c) (hp : Normal 1 p) (he : Velocity S p) :
    Fleck m (pbracket (eye p) c - drift S c) := by
  have ha := hp.scalar (I:=I)
  have hf (i) : Fleck m (px i (eye p) * pξ i c) :=
    ((ha.px i).sized.mul (hc.freq i)).order (by ring)
  refine ((Fleck.sum (t:=Finset.univ) fun i _ => hf i).neg).congr ?_
  filter_upwards [he, hp.sized.diff, drift_eq S c] with _ he hd h
  funext z
  rw [h, Pi.sub_apply, pbracket]
  simp only [Pi.mul_apply, eye_ξ _ hd]
  rw [Finset.sum_sub_distrib]
  have hi (i) : eye (pξ i p) z * px i c z = S.e z i • px i c z := by
    simp [eye, he]
  simp only [hi]
  abel

omit [DecidableEq I] in
lemma change_bracket (hc : Repair m c) (ha : Rustle S True 1 a) :
    Fleck m (pbracket a c) := by
  refine Fleck.sum fun i _ => .sub ?_
    (((ha.strike i).sized.mul (hc.freq i)).order (by ring))
  have hf := hc.toBurst.px i
  have hb := ha.toBurst.pξ i
  refine ⟨hb.bilinear hf.tempers cmatMulL, fun z => ?_⟩
  have k : ‖pξ i a z‖ ≲ₛ N⁻¹ := by simpa using! ha.cost i z
  change ‖cmatMulL (pξ i a z) (px i c z)‖ ≺ₛ _
  vgrow [k, hc.space i z, margin, brk_pow_pos z.2 m]

variable [QTAPI]

lemma comm_repair (hc : Repair m c)
    (hd : Ev (Differentiable ℝ p)) (ha : Twice 1 (eye (I:=I) p))
    (h : OrdOp subpow (1-1) (T - weyl (eye p))) :
    LittleOrd subpow m (comm T (weyl c) - weyl (pbracket (eye p) c)) := by
  have hadj : OrdOp subpow (1-1) (adj T - weyl (eye p)) := by
    refine (h.adj.congr (.of_forall (adj_sub ..))).sub_trans ?_
    have hf := littleAdj (l:=1-1) (ha.toSized.order (1/2))
    simpa only [eye_star] using! hf.ord
  have lit : LittleOrd subpow m (weyl c) := hc.toFleck.little _
  have l := ha.compose hc.twice (.inr hc.toBurst)
  have r := hc.twice.compose ha (.inl hc.toBurst)
  have l' : LittleOrd subpow m (adj T ∘ₗ weyl c - weyl (eye p) ∘ₗ weyl c) :=
    ((lit.post hadj).order (by ring)).congr (.of_forall (LinearMap.sub_comp ..))
  have r' : LittleOrd subpow m (weyl c ∘ₗ T - weyl c ∘ₗ weyl (eye p)) :=
    ((lit.comp h).order (by ring)).congr (.of_forall (LinearMap.comp_sub ..))
  refine (((l'.trans (l.order (by ring))).sub (r'.trans (r.order (by ring)))).const_smul
    Complex.I).congr (hd.mono fun hp => ?_)
  rw [sub_sub_sub_comm]
  rw [smul_sub, eye_cancel _ _ hp]
  rfl

omit [Tone] in
lemma nominal_comm (h : Lead 1 T (eye p)) (k : Lead m U a) :
    OrdOp subpow m (comm T U) := by
  have ha : Lead 1 (adj T) (eye p) := by simpa only [eye_star] using! h.adj
  have l := (ha.comp k).error.cong_order (l := m) (by ring)
  have r := (k.comp h).error.cong_order (l := m) (by ring)
  refine OrdOp.smul ((l.sub r).congr (.of_forall ?_)) (by ugrow [])
  intro
  rw [eye_mul, sub_sub_sub_cancel_right]

lemma change_comm (h : Shift S True 1 T (eye p)) (k : Lead m U a) :
    Voice S True m (comm T U) := by
  have ha := h.adj_real (.of_forall (eye_star _))
  have l := (ha.comp_right k (by simp) (by simp)).order (l:=m) (by ring)
  have r := (h.comp_left k).order (l:=m) (by ring)
  refine Voice.smul ((l.sub r).congr (.of_forall ?_)) _
  intro
  rw [eye_mul, sub_sub_sub_cancel_right]

/-- Package the Hamiltonian and its perturbation. -/
structure Motion (S : Score X) (T T' : Hy (FOp 4 I I))
    (p q : Hy (PS 4 → ℝ)) : Prop where
  nominal : Lead 1 T (eye p)
  change : Shift S True 1 (T' - T) (eye q)
  soft : Soft S
  velocity : Velocity S p
  ham : Normal 1 p
  increment : Rustle S True 1 q

namespace Motion

lemma actual (h : Motion S T T' p q) : OrdOp subpow 1 T' :=
  (h.change.little.ord.add h.nominal.ord).congr (.of_forall (sub_add_cancel ..))

lemma bound (h : Motion S T T' p q) (k : Lead m U a) :
    OrdOp subpow m (comm T' U) :=
  ((change_comm h.change k).ord.add (nominal_comm h.nominal k)).congr
    (.of_forall (by intro; rw [sub_comm_op, sub_add_cancel]))

lemma correction (h : Motion S T T' p q) (hc : Repair m c) :
    LittleOrd subpow m (comm T' (weyl c) - weyl (drift S c)) := by
  have n := comm_repair hc h.ham.sized.diff h.nominal.normal.twice h.nominal.error
  have e := comm_repair hc h.increment.twice.toSized.diff h.change.main.twice h.change.error.ord
  have bn := (nominal_bracket hc h.ham h.velocity).little (1/2)
  have be := (change_bracket hc h.change.main).little (1/2)
  refine (((e.add be).add n).add bn).congr (.of_forall ?_)
  intro
  rw [sub_comm_op, sub_add_cancel, map_sub]
  abel

lemma corrected [CompleteSpace X] (h : Motion S T T' p q) (k : Lead m U a) :
    ∃ C : Hy (FOp 4 I I), LittleOrd subpow m C ∧
      LittleOrd subpow m (comm T' (U+C) - comm T U) := by
  obtain ⟨b, hb, he⟩ := change_comm h.change k
  obtain ⟨c, hc, hf⟩ := solve h.soft hb
  refine ⟨weyl c, hc.toFleck.little _, ((he.add (h.correction hc)).add (hf.little (1/2))).congr
    (.of_forall ?_)⟩
  intro
  dsimp only
  rw [sub_comm_op, map_add, comm_add]
  abel

end Motion

/-! ## Link between principal increments -/

def Linked (ℓ v a c : Hy (MSym 4 I I)) (q : Hy (PS 4 → ℝ)) : Prop :=
  ∀ z : Hy (PS 4), Active z →
    ‖ℓ z * c z + a z * v z + a z * c z - eye q z‖ ≺ₛ 1

variable {ℓ v : Hy (MSym 4 I I)}

omit [QTAPI] in
lemma Linked.fleck (hl : Normal 2 ℓ) (hv : Normal (-1) v)
    (ha : Rustle S False 2 a) (hc : Rustle S True (-1) c)
    (hq : Rustle S True 1 q)
    (h : Linked ℓ v a c q) :
    Fleck (1-1) (ℓ*c + a*v + a*c - eye q) := by
  have hb : Burst (ℓ*c + a*v + a*c - eye q) :=
    (((hl.sized.mul hc.toFleck).toBurst.add (ha.toFleck.mul hv.sized).toBurst).add
      (ha.toFleck.mul hc.toFleck.sized).toBurst).sub hq.scalar.toBurst
  refine ⟨hb, fun z => ?_⟩
  simp only [sub_self, Real.rpow_zero]
  by_cases hz : Active z
  · exact h z hz
  · vgrow [hb.low hz]

omit [DecidableEq I] in
lemma Shift.left (k : Shift S True m U c) (h : Lead 0 T a)
    (he : Ev (a*c = c)) : Shift S True m (T ∘ₗ U) c where
  main := k.main
  error := ((k.comp_left h).order (by ring)).congr (he.mono fun he => by rw [he])

omit [DecidableEq I] [QTAPI] in
lemma Shift.congr {fade : Prop} (k : Shift S fade m T c) (he : Ev (T = U)) :
    Shift S fade m U c where
  main := k.main
  error := k.error.congr (he.mono fun he => by rw [he])

lemma Motion.product {L L' V V' : Hy (FOp 4 I I)}
    (hl : Lead 2 L ℓ) (hv : Lead (-1) V v)
    (ha : Shift S False 2 (L' - L) a) (hc : Shift S True (-1) (V' - V) c)
    (ht : Taper S.e (-1) v) (hd : ∀ i, Taper S.e (-1-1) (pξ i v))
    (hp : Normal 1 p) (he : Velocity S p) (hpv : Ev (ℓ*v = eye p))
    (hq : Rustle S True 1 q) (h : Linked ℓ v a c q)
    (soft : Soft S) :
    Motion S (L ∘ₗ V) (L' ∘ₗ V') p q where
  nominal := ((hl.comp hv).order (by norm_num)).congr hpv
  soft := soft
  velocity := he
  ham := hp
  increment := hq
  change := by
    refine ⟨hq.scalar, ?_⟩
    have hf := h.fleck hl.normal hv.normal ha.main hc.main hq
    have x := hc.comp_left hl
    have y := ha.comp_right hv (fun _ => ht) (fun _ => hd)
    have z := ha.comp_both hc
    refine ((((x.add y).add z).order (by norm_num)).add (.of_little (hf.little (1/2)))).congr
      (.of_forall ?_)
    intro
    rw [map_sub, map_add, map_add]
    simp only [LinearMap.sub_comp, LinearMap.comp_sub]
    abel

/-! ## Pairing formulas -/

def timed (t : ℝ) (T : FOp 4 I I) : FOp 4 I I :=
  (-Complex.I * t) • T

section
omit [Fintype I] [DecidableEq I] [QTAPI] [Tone]
variable {s : ℝ}

omit [Freq] in
lemma rate {T U : FOp 4 I I} (t : ℝ) {x : FSeq 4 I}
    (ht : Maps (vsob (s+1)) (vsob s) T)
    (hu : Maps (vsob s) (vsob (-s)) U)
    (hx : Fits (vsob (s+1)) x) :
    (pair (timed t T x) (U x)).re + (pair x (U (timed t T x))).re =
      (pair x (((t:ℂ) • comm T U) x)).re := by
  rw [vsob_neg] at hu
  have he := ht.pair_adj hx (hu.ap (hx.wmono (vsob_mono (by linarith))))
  simp only [timed, comm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    map_smul, pair_smul_left, pair_smul_right, pair_sub_right, he, ← Complex.add_re]
  congr 1
  rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma at_tau {τ : Hy ℝ} (hp : Ev (0 < τ)) (hτ : 1 ≲ₛ τ)
    (h : LittleOrd subpow m T) (s : ℝ) :
    Ev (Bd (vsob (s+m)) (vsob s) T τ) := by
  obtain ⟨C, hc, _, hb⟩ := (h s).out
  have le : Ev (C * |(1:ℝ)| ≤ τ) := by ugrow [hc, hτ, hp]
  exact (hb.and le).mono fun p => p.1.mono p.2

omit [Freq] in
lemma paired {T : FOp 4 I I} {τ r : ℝ} {x : FSeq 4 I}
    (h : Bd (vsob s) (vsob (-s)) T τ) (hx : Ball (vsob s) x r) :
    |(pair x (T x)).re| ≤ τ * r^2 := by
  rw [vsob_neg] at h
  exact (Complex.abs_re_le_norm _).trans ((hx.pair_le' (h.ap hx)).trans (by ring_nf; exact le_rfl))

lemma testMaps (h : OrdOp subpow (2*s) T) : Ev (Maps (vsob s) (vsob (-s)) T) := by
  simpa only [show -s+2*s=s by ring] using (h.bd (-s)).maps

lemma testTau {τ : Hy ℝ} (hp : Ev (0 < τ)) (hτ : 1 ≲ₛ τ)
    (h : LittleOrd subpow (2*s) T) :
    Ev (Bd (vsob s) (vsob (-s)) T τ) := by
  simpa only [show -s+2*s=s by ring] using at_tau hp hτ h (-s)

end

/-! ## Patch tests -/

open Render.High
variable {T U T' : Hy Endo}
variable {a : Hy Sym} {s : ℝ} {t τ : Hy ℝ}

omit [QTAPI] [Tone] in
lemma testWeight (m : ℝ) : ∃ a : Hy Sym, Lead m (weightOp (vsob m)) a := by
  simp only [← qt_weight (1/2)]
  have hb : Normal m (fun z => brk z.2 ^ m) := SymOn.brk_power le_rfl m
  exact ⟨_, .quant hb.scalar⟩

omit [Freq] [QTAPI] [Tone] in
lemma eb_weight (A : Endo) (x : Wave) (s : ℝ) :
    eb A (weightOp (vsob (2*s))) x = 2 * (wpair (vsob s) x (A x)).re := by
  rw [eb, pair_weightOp, pair_weightOp, two_mul s, vsob_add, ← wpair_eq, ← wpair_eq,
    ← conj_wpair _ x, Complex.conj_re, two_mul]

namespace Motion

lemma price (h : Motion S T T' p q) (ht : t ≲ₛ 1) (s : ℝ) :
    Ev (FinitePrice s (timed t T')) := by
  obtain ⟨a, k⟩ := testWeight (2*s)
  have m := testMaps ((h.bound k).smul (r:=↑t) (by vgrow [ht]))
  filter_upwards [m, testMaps k.ord, (h.actual.bd s).maps] with _ m u v
  obtain ⟨C, hC⟩ := m
  refine ⟨C/2, div_nonneg hC.nonneg (by norm_num), fun x hx => ?_⟩
  have hm := (abs_le.mp (paired hC (hx.fits _).self)).2
  rw [← rate t v u (hx.fits _), ← eb, eb_weight] at hm
  rw [(hx.fits _).wpair_self, Complex.ofReal_re]
  linarith only [hm]

variable [CompleteSpace X]

lemma corrects (h : Motion S T T' p q) (k : Lead (2*s) U a)
    (ht : t ≲ₛ 1) (hp : Ev (0 < τ)) (hτ : 1 ≲ₛ τ) :
    Ev (Corrects s τ (timed t T) (timed t T') U) := by
  obtain ⟨C, hc, hd⟩ := h.corrected k
  have hm := testTau hp hτ (hd.smul (c:=↑t) (by vgrow [ht]))
  filter_upwards [hm, testTau hp hτ hc, testMaps k.ord, testMaps (k.ord.add hc.ord),
    (h.nominal.ord.bd s).maps, (h.actual.bd s).maps] with _ m c u v n r
  refine ⟨_, c, fun x hx _ hb => ?_⟩
  rw [eb, eb, rate t r v hx, rate t n u hx, ← Complex.sub_re, ← pair_sub_right]
  have hd := paired m hb
  rw [smul_sub, LinearMap.sub_apply] at hd
  exact hd

end Motion

omit [Tone] [Freq] [QTAPI] in
lemma all_spare (k : ℤ) (p : Hy (ℤ → Prop)) (h : ∀ j : ℤ, Ev (p j)) :
    Ev (∀ j : ℤ, |j| ≤ k → p j) := by
  simp only [abs_le, ← Set.mem_Icc]
  exact (eventually_all_finite (Set.finite_Icc ..)).mpr fun j _ => h j

variable [QuantAPI]

omit [Tone] [QTAPI] in
lemma Lead.requant' (ha : ∀ j, UnitGrade subpow j m a) :
    Lead m (requant a) (fun z => trim z.2 • a z) :=
  ⟨extend ha, requant_error ha⟩

lemma Motion.tests [CompleteSpace X] (h : Motion S T T' p q)
    (ht : t ≲ₛ 1) (hp : Ev (0 < τ)) (hτ : 1 ≲ₛ τ)
    {k : Hy ℕ} (hk : ∀ j : ℕ, Ev (j ≤ k)) (s : ℝ) :
    Ev (Tests k s τ (timed t T) (timed t T')) := by
  have pr := all_spare 4 _ (fun j => h.price ht (s+j))
  have base (j : ℤ) :
      Ev (Corrects (s+j) τ (timed t T) (timed t T') (weightOp (vsob (2*(s+j))))) := by
    obtain ⟨_, hw⟩ := testWeight (2*(s+j))
    exact h.corrects hw ht hp hτ
  have tr : Ev (∀ a : Sym, HClass k (2*s) a → UnitBound k a (τ⁻¹) →
      Corrects s τ (timed t T) (timed t T') (requant a)) := by
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ev_imp.mpr fun hb =>
      h.corrects (.requant' ?_) ht hp hτ
    intro j
    have hc : Ev (HClass j (2*s) a) :=
      (ha.and (hk j)).mono fun p => p.1.of_le p.2
    refine ⟨hc, fun z hz => JetAt.of_bound (B:=τ⁻¹) (by ugrow [hτ]) ?_⟩
    filter_upwards [hc, hb, hk j, hz] with _ hc hb hk hz
    have hn : z.2 ≠ 0 := by intro he; simp [he] at hz
    exact ⟨hc.cd hn, jnorm_le_iff.mpr (fun i hi => hb z hz i (hi.trans hk))⟩
  filter_upwards [pr, all_spare 1 _ base, tr] with _ pr base tr
  exact ⟨pr, base, tr⟩

/-! ## Patch criterion

These hypotheses are verified in the construction of the actual
symbols. In particular the nominal symbols use a common trim, so
linkage is exact even at low frequency.
-/

def ell (P : Page) (c : Config) : Sym :=
  (P.diff c).top

def vee (P : Page) (c : Config) : Sym :=
  fun z => trim z.2 • P.v c z

def scalar (P : Page) (c : Config) : PS 4 → ℝ :=
  fun z => trim z.2 • P.p c z

def vel (P : Page) (c : Config) : PS 4 → V 4 :=
  fun z i => pξ i (scalar P c) z

def curtain (c : Config) : Sym :=
  fun z => Chart.η c.w (Cyl.wrap z.1) • 1

structure Nominal (P : Hy Page) (c : Hy Config) : Prop where
  times (b : Bool) : c.time b ≲ₛ 1
  cut : Normal 0 (curtain c)
  left : Lead 2 (P.L c 0) (ell P c)
  core (j : ℕ) : UnitGrade subpow j (-1) (P.v c)
  ham : Normal 1 (scalar P c)
  cut_vee : Ev (curtain c * vee P c = vee P c)
  link : Ev (ell P c * vee P c = eye (scalar P c))
  taper : Taper (vel P c) (-1) (vee P c)
  taper' (i) : Taper (vel P c) (-1-1) (pξ i (vee P c))

def alteration (A B D : Sym) : Change :=
  (qt 0 (A+B), weyl D)

structure Plays (S : Score X) (P : Hy Page) (c : Hy Config)
    (A B D : Hy Sym) (q : Hy (PS 4 → ℝ)) : Prop where
  smooth : Soft S
  direction : (S.e : Hy (PS 4 → V 4)) = (fun [UIdx] => vel P c)
  left : Rustle S False 2 A
  cross : Hush S False 1 (crossD A)
  next_term : Hush S False 1 B
  reality : Ev (∀ z : PS 4,
    ((A+B) (z.1, -z.2)).map (starRingEnd ℂ) = (A+B) z)
  core : Rustle S True (-1) D
  cut : Ev (curtain c * D = D)
  signal : Rustle S True 1 q
  link : Linked (ell P c) (vee P c) A D q

variable {P : Hy Page} {c : Hy Config} {A B D : Hy Sym}

omit [Tone] [QuantAPI] [QTAPI] in
lemma velocity_normal (h : Normal 1 (scalar P c)) :
    Normal 0 (vel P c) := by
  refine .pi fun i => ?_
  exact (h.pξ i).cong_order (sub_self _)

namespace Nominal

omit [QTAPI] [QuantAPI] in
lemma curtain_lead (h : Nominal P c) :
    Lead 0 (cutOp (Chart.η c.w)) (curtain c) := by
  simpa only [cutOp, ← qt_position (1/2)] using! Lead.quant h.cut

omit [QTAPI] in
lemma core_lead (h : Nominal P c) : Lead (-1) (P.core c 0) (vee P c) := by
  simpa only [Page.core, Prod.snd_zero, add_zero] using! Lead.requant' h.core

lemma right (h : Nominal P c) : Lead (-1) (P.Vop c 0) (vee P c) :=
  ((h.curtain_lead.comp h.core_lead).order (by ring)).congr h.cut_vee

end Nominal

namespace Plays

variable (h : Plays S P c A B D q)
include h

omit [QuantAPI] in
lemma first : Shift S False 2 ((alteration A B D).1) A :=
  .left_quant h.left (h.cross.order (by norm_num)) (h.next_term.order (by norm_num))

omit [QuantAPI] [QTAPI] in
lemma second : Shift S True (-1) ((alteration A B D).2) D :=
  .quant h.core

lemma motion (n : Nominal P c) :
    Motion S (P.L c 0 ∘ₗ P.Vop c 0) (P.L c (alteration A B D) ∘ₗ P.Vop c (alteration A B D))
      (scalar P c) q := by
  refine Motion.product n.left n.right
    (h.first.congr ?_) ((h.second.left n.curtain_lead h.cut).congr ?_)
    ?_ ?_ n.ham ?_ n.link h.signal h.link h.smooth
  · exact .of_forall (by intro; simp [Page.L])
  · exact .of_forall (by intro; simp [Page.Vop, Page.core, LinearMap.comp_add])
  · rw [h.direction]; exact n.taper
  · rw [h.direction]; exact n.taper'
  · exact .of_forall fun z i =>
      congrArg (fun e : Hy (PS 4 → V 4) => e z i) h.direction.symm

omit [QuantAPI] [QTAPI] in
lemma real :
    Ev (∀ u : Wave, vflipConj ((alteration A B D).1 u) = (alteration A B D).1 (vflipConj u)) :=
  h.reality.mono fun hr u => by
    dsimp only [alteration]
    rw [vflipConj_qt, funext hr]

theorem check [CompleteSpace X] (n : Nominal P c)
    {k : Hy ℕ} (hk : ∀ j : ℕ, Ev (j ≤ k))
    (hp : Ev (0 < τ)) (hτ : 1 ≲ₛ τ) (s : ℝ) :
    Ev (Check P c k s τ (alteration A B D)) := by
  have f := all_spare 6 _ (fun j => at_tau hp hτ h.first.little (s+j))
  have g := all_spare 6 _ (fun j => at_tau hp hτ h.second.little (s+j+1))
  have t : Ev (∀ e : Bool, Tests k s τ (P.gen c 0 e) (P.gen c (alteration A B D) e)) :=
    eventually_all.mpr fun e => (h.motion n).tests (n.times e) hp hτ hk s
  simp only [add_neg_cancel_right] at g
  filter_upwards [f, g, h.real, t] with _ f g r t
  exact ⟨⟨f, g⟩, r, t⟩

end Plays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook
