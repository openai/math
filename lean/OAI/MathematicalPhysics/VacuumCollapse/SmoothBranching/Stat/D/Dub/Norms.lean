module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.LP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.OTor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Algebra.Order.Star.Real

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketProof

/-!
# Norm comparison, dyadic blocks and operator estimates in the vacuum solve

We will work simultaneously with spacetime H^t, slice L² and jet costs.
Here are some ways to pass between them. This includes the basic Sobolev
trace when t > 1/2 (later there'll also be an energy trace using the PDE),
frequency-localization bounds for statistical packets, and Sobolev and high-pass
bounds for the cylinder Littlewood-Paley decomposition.

Then the first half of `YSpaceAPI`: budgeting slots and tail estimates
in the unknown space Y for the vacuum solve (V.D10–12).

We write the cylinder reduced linearized operator, `lhs`, as a sum of
terms using just scaled derivatives `rpd`, and estimate its coefficients
and their variability across nearby macro data. We use these estimates to
complete the Y space results (V.D10–12).

For the V.D closing solve we have cylinder fields but need energy and
division estimates; we also have to project at high regularity using a
Hilbertian setting. We use the spot decomposition and make all such
arguments independently on each spot torus. We only pay lower order
errors for this, as recorded in this file.

We extend each spot's metric and gauge block to the full torus,
preserving smoothness estimates and strict algebraic inequalities.
The torus operator model will just be principal, and will agree at
second order throughout the support of the spot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Cyl Micro

variable {n : ℕ} {b : Budget}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Hy ℝ} {f : Hy (V 4 → E)}

abbrev hTor (s : ℝ) : Gauge (V n → E) := torGauge (sob s)

theorem vt {s : Hy ℝ} : EvValid (hTor (n := n) (E := E) s) :=
  .of_forall (torGauge_valid _)

theorem vs : EvValid (sliceG (E := E)) := sliceG_valid.evValid

/-! ## Slice bounds as gauges; unslicing -/

theorem cslice (h : f ≲g[b, sliceG] A) : CSlice b f A :=
  fun j => .of_otor (gbound_sliceG.mp h j)

theorem of_cslice [FiniteDimensional ℝ E] (h : CSlice b f A) (hr : Ev (IsCd 0 f)) :
    f ≲g[b, sliceG] A :=
  gbound_sliceG.mpr fun j => (h j).otor (.of_forall (tPer_spot _ _))
    (hr.mono fun e => (e.contDiff_spot (by simp) _).continuous)

section

open Gauge
open Rig.Spaces (qvol tvol_finite qvol_prob)
attribute [local instance] tvol_finite qvol_prob

variable {g : Hy (V n → E)}

theorem otor_l (hp : Ev (TPer g)) (hc : Ev (Continuous g))
    (h : g ≲g[b, L2 tvol] A) : OTor b g A :=
  h.map ((hp.and hc).mono fun ⟨hp, hc⟩ _ h =>
    torBall_of_integral hp hc h.1 h.lintegral_sq)

variable [FiniteDimensional ℝ E]

theorem l_otor (h : OTor b g A) : g ≲g[b, L2 tvol] A := by
  obtain ⟨a, h, ha⟩ := h
  refine ⟨frameCost E * a, ?_, (b.of_bound (.const_mul _ .rfl)).trans ha⟩
  filter_upwards [h] with _ h
  change TorBall _ _ _ at h
  exact ⟨mul_nonneg (frameCost_nonneg E) h.nonneg, _,
    integrable_tvol (h.continuous.norm.pow 2), .of_forall fun _ => le_rfl, h.l2⟩

theorem unslice {g : Hy (V (n+1) → E)} (hp : Ev (TPer g)) (hc : Ev (Continuous g))
    (h : ∀ t : Hy ℝ, OTor b (fun x => g (tx t x)) A) :
    g ≲g[b, hTor 0] A := by
  simp only [hTor, sob_zero]
  refine otor_l hp hc ?_
  have hi : (fun _ : ℝ => (1 : ℝ)) ≲g[b, L2 qvol] 1 := by
    apply GBound.of_ball
    apply Ev.of_forall
    intro
    rw [show (1 : ℝ) = OneTwo.two.root (qvol.real Set.univ) * 1 from by simp]
    exact .lbound one_pos.le (.of_forall fun _ => by simp)
  simpa only [mul_one] using Rig.Spaces.sliced_product (fun t => l_otor (h t)) hi hc
    (fun _ => by simp only [one_mul]; exact .rfl)

theorem loc_unslice (h : f ≲g[b, sliceG] A) (hr : Ev (IsCd 0 f)) :
    f ≲g[b, hLoc 0] A :=
  .loc_of_spot (hr.mono fun h => h.1) fun j =>
    unslice (.of_forall (tPer_spot _ _)) (hr.mono fun h =>
      (h.contDiff_spot (by simp) _).continuous) (gbound_sliceG.mp h j)

end

/-! ## Trace in positive Sobolev order

Summing over the time frequency on each spatial mode costs a little
over half a derivative on the spacetime Fourier vector. We state this
for C³ input so the synthesis identities are immediate. -/

section
variable {s : ℝ}

private theorem mode_bound (hs : 1/2 < s) {v : Arr (Λ (n+1))}
    (hv : Fits (sob s) v) (hsum : Summable v) (k : Λ n) (z : V (n+1)) :
    let a := partOp Fin.tail k v
    ‖synth a z‖ ≤ embedC 1 s * wnorm (sob s) a := by
  intro a
  let e (i : Λ 1) : Λ (n+1) := Fin.cons (i 0) k
  have he : Function.Injective e := by
    intro i j h; ext m
    rw [Subsingleton.elim m 0]
    exact congrFun h 0
  have hb (i : Λ 1) : sob s i ≤ sob s (e i) := by
    refine Real.rpow_le_rpow (brk_nonneg _) (Real.sqrt_le_sqrt ?_) (by linarith only [hs])
    simp only [add_le_add_iff_left, Fin.sum_univ_one]
    rw [show freq i 0 = freq (e i) 0 by rfl]
    exact Finset.single_le_sum (f := fun x => (freq (e i) x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  have h : Ball (sob s) (fun i => a (e i)) (wnorm (sob s) a) :=
    ((hv.part Fin.tail k).self.reindex he).wmono hb
  have ha : Summable a := hsum.norm.of_norm_bounded (norm_projOp_apply _ _)
  apply (norm_synth_le ha z).trans
  rw [← he.tsum_eq]
  · simpa only [Pi.one_apply, norm_one, one_mul] using
      (ball_one_sob (by simpa using hs)).tsum_mul_le h
  · intro j hj
    have hk : Fin.tail j = k :=
      by_contra fun hn => hj (norm_eq_zero.mpr (projOp_notMem _ hn))
    exact ⟨fun _ => j 0, by simp only [e, ← hk, Fin.cons_self_tail]⟩

private theorem trace_complex (hs : 1/2 < s) {u : V (n+1) → ℂ}
    (hp : TPer u) (hc : Continuous u) (hsum : Summable (analyze u))
    {r : ℝ} (h : Ball (sob s) (analyze u) r) (t : ℝ) :
    Ball 1 (analyze fun x => u (tx t x)) (embedC 1 s * r) := by
  refine (h.parts Fin.tail).dom_mul (embedC_nonneg ..) fun k => ?_
  simp only [Wt.one_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (wnorm_nonneg _ _)]
  have e := analyze_slice_mode hsum t 0 k
  rw [synth_analyze hp hc hsum] at e
  have := congrArg norm e
  rw [norm_mul, norm_osc, one_mul] at this
  rw [this]
  exact mode_bound hs h.fits hsum k _

theorem trace_ball (hs : 1/2 < s) {u : V 4 → E} (hc : ContDiff ℝ 3 u)
    {r : ℝ} (h : TorBall (sob s) u r) (t : ℝ) :
    TorBall (n := 3) 1 (fun x => u (tx t x)) (embedC 1 s * r) := by
  refine ⟨slicePer h.per _, hc.continuous.comp ((txCLE _).continuous.comp
    (continuous_const.prodMk continuous_id)), mul_nonneg (embedC_nonneg ..) h.nonneg, fun L => ?_⟩
  let L' := Complex.ofRealCLM.comp L
  have hp : TPer (L' ∘ u) := h.per.map _
  have hd : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (L' ∘ u) :=
    L'.contDiff.comp (by simpa using hc)
  rw [mul_left_comm]
  exact trace_complex hs hp hd.continuous (summable_analyze hp hd (by norm_num)) (h.bound L) t

theorem tor_trace (hs : 1/2 < s) (hc : Ev (ContDiff ℝ 3 f))
    (h : f ≲g[b, hTor s] A) (t : Hy ℝ) :
    OTor b (n := 3) (fun x => f (tx t x)) A :=
  let ⟨_, h, ha⟩ := h
  ⟨_, (hc.and h).mono (fun ⟨hc, h⟩ => trace_ball hs hc h _),
    (b.of_bound (.const_mul _ .rfl)).trans ha⟩

theorem loc_trace (hs : 1/2 < s) (hc : Ev (IsCd 3 f)) (h : f ≲g[b, hLoc s] A) :
    f ≲g[b, sliceG] A :=
  gbound_sliceG.mpr fun j => tor_trace hs
    (hc.mono fun hc => hc.contDiff_spot (by decide) _) (h.loc_spot j)

end

theorem slice_cd {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {k : ℕ} (h : GBound R (cdGauge k) f A) : GBound R sliceG f A := by
  obtain ⟨C, _, he⟩ := look_cd_bound (n := 4) (E := E) mask_spotIn 0
  obtain ⟨a, h, ha⟩ := h
  refine ⟨C*a, ?_, GRel.pre (b.of_bound (.const_mul _ .rfl)) ha⟩
  filter_upwards [h] with _ h
  have h₀ := CdBall.lower h (Nat.zero_le _)
  refine sliceG_ball.mpr fun j t => torBall_of_bound (slicePer (tPer_spot _ _) _)
    ((h₀.1.contDiff_spot (by simp) j).continuous.comp ((txCLE _).continuous.comp
      (continuous_const.prodMk continuous_id))) fun x =>
      (le_of_eq jnorm_zero.symm).trans (he j f a h₀ _)

/-! ## Packets

The spectral restriction to a scale `p` lets us pay each derivative by
that scale, and for annular packets also gives gains at negative Sobolev
orders. To handle soft tails we buffer Fourier ℓ² majorants with
a reference sequence that decays just polynomially. -/

section
variable [Freq] {s : ℝ} {p : Hy ℝ}

private theorem soft_ball {u : Hy (Arr (Λ 4))} (hs : Soft u)
    (h : OBall subpow 1 u A) (hp : Scale p) (hA : Tame A)
    (hw : ∀ k : Hy (Λ 4), ¬ Tiny ‖u k‖ → sob s k ≲ₛ p^s) :
    OBall subpow (sob s) u (p^s*A) := by
  have h₁ : OBall subpow 1 (fun k => ↑‖u k‖) A :=
    h.dom fun _ => by simpa using Budget.Bound.refl (b := subpow) _
  have hb : OBall subpow (sob (n := 4) 3)⁻¹ 1 1 :=
    ⟨_, .of_forall (ball_one_sob (by norm_num)), subpow.of_bound (.const _)⟩
  have h₂ : OBall subpow 1 (fun k : Λ 4 => (↑(|A| * (sob 3 k)⁻¹) : ℂ)) A := by
    refine (hb.dom_mul (c := A) ?_).trans (by fgrow [])
    intro k
    simp only [Wt.one_apply, Wt.inv_apply, Pi.one_apply, norm_one,
      Complex.norm_real, Real.norm_eq_abs]
    fgrow []
  refine (h₁.add h₂).dom_mul fun k => ?_
  simp only [Wt.one_apply, Pi.add_apply, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have h3 : Ev (0 < sob 3 k) := .of_forall ((sob _).pos _)
  have hn : Ev (0 ≤ ‖u k‖) := .of_forall (norm_nonneg _)
  by_cases ht : Tiny ‖u k‖
  · have hh : Tiny (sob s k * ‖u k‖ * sob 3 k) := by
      have hv := hs (s+3+(s+3)) k
      simp only [sob_add, Wt.mul_apply] at hv
      fgrow [ht, hv]
    fgrow [hh.small ((hp.tame.rpow_posBase hp.pos s).mul hA), h3, hn]
  · fgrow [hw k ht, h3, hn]

variable [PacketAPI] [FiniteDimensional ℝ E]

theorem tor_spectral (hr : TReg f) (h : OTor subpow f A) (hp : Scale p) (hA : Tame A)
    (hw : ∀ k : Hy (Λ 4), Spect f k → sob s k ≲ₛ p^s) :
    f ≲g[subpow, hTor s] p^s*A := by
  let B := Module.finBasis ℝ E
  suffices H : ∀ L : E →L[ℝ] ℂ, L ∘ f ≲g[subpow, hTor s] p^s*A by
    have hh i := (H (Complex.ofRealCLM.comp (B.coord i).toContinuousLinearMap)).tor_clm
      (Complex.reCLM.smulRight (B i))
    refine (vt.sum (t := Finset.univ) fun i _ => hh i).congr (.of_forall ?_)
    intro; funext x
    rw [Finset.sum_apply]
    exact B.sum_repr _
  intro L
  have hL := h.post L
  exact (soft_ball (hr.map L).soft hL.analyze_cost hp hA
    (fun k hk => hw k ⟨L, hk⟩)).tor_analyze hL.per hL.continuous

omit [PacketAPI] [FiniteDimensional ℝ E] in
theorem reg_cd0 (hr : CReg f) : Ev (IsCd 0 f) := by
  simpa using hr.cd (.of_forall one_ne_zero) 0

theorem loc_spectral (hp : Scale p) (hA : Tame A) (h : f ≲g[subpow, sliceG] A)
    (hl : CLow p f) (hs : 0 ≤ s ∨ CPacket p f) :
    f ≲g[subpow, hLoc s] p^s*A := by
  refine .loc_of_spot hl.zero fun j => tor_spectral (hl.spot j).reg ?_ hp hA ?_
  · simpa only [sob_zero] using (loc_unslice h (reg_cd0 hl.reg)).loc_spot j
  intro k hk
  have hb : Ev (0 < brk (freq k)) := .of_forall (brk_pos _)
  have hu : brk (freq k) ≲ₛ p := by
    have : Ev (brk (freq k) ≤ 1 + Fintype.card (Fin 4) * ‖freq k‖) := .of_forall (brk_le _)
    fgrow [hp.lower, hb, this, (hl.spot j).spect hk]
  cases hs with
  | inl hs =>
    exact hu.rpow (Budget.subpow_powers ..) (.const _) (.of_forall hs) (hp.pos.mono le_of_lt)
  | inr hh =>
    have hs : brk (freq k) ≐ₛ p := ⟨hu, ((hh.spot j).spect hk).2.trans
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _)))⟩
    exact (hs.rpow (Budget.subpow_powers ..) (.const _) hb hp.pos).1

theorem nice_slice (hp : Scale p) (hA : Tame A) (h : f ≲g[subpow, sliceG] A)
    (hl : CLow p f) :
    CNice subpow p (p^(3/2 : ℝ)*A) f :=
  (show CSlip False p f A from ⟨hp, hA, hl.bundle, cslice h⟩).stamp.nice

end

/-! ## Block and high-pass estimates

On each torus use exact support and multiplier bounds. Then put spots,
bounded by the cylinder localization theory. For the high-pass remainder
this also uses that we have a true reconstruction on the punctured space
(and that our input vanishes at zero). -/

section

variable {s t : ℝ}

theorem loc_patchSum [DilationAPI] {η : V n → ℝ} (hm : Mask η) {g : Hy (ℤ → V n → E)}
    (h : ∀ j : Hy ℤ, g j ≲g[b, hTor s] A) :
    patchSum η g ≲g[b, hLoc s] A := by
  have h' : g ≲g[b, Gauge.pi (fun _ : ℤ => hTor s)] A :=
    (gbound_pi_iff (.of_forall fun _ => torGauge_valid _)).mpr h
  obtain ⟨C, _, he⟩ := patchSum_loc_bound (E := E) hm s
  obtain ⟨_, h', ha⟩ := h'
  exact ⟨_, h'.mono (fun h => he h.2), (b.of_bound (.const_mul _ .rfl)).trans ha⟩

theorem loc_put [DilationAPI] {g : Hy (ℤ → V n → E)}
    (h : ∀ j : Hy ℤ, g j ≲g[b, hTor s] A) :
    putSpots g ≲g[b, hLoc s] A :=
  loc_patchSum mask_spotOut h

def fee (r : ℝ) := max ((1/2 : ℝ)^r) ((3 : ℝ)^r)

theorem fee_pos (r : ℝ) : 0 < fee r := by unfold fee; positivity

theorem fee_bound {x p r : ℝ} (hp : 0 < p)
    (hl : p/2 ≤ x) (hu : x ≤ 3*p ∨ r ≤ 0) :
    x^r ≤ fee r * p^r := by
  rcases le_or_gt r 0 with hr|hr
  · rw [div_eq_inv_mul, ← one_div] at hl
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) hl hr).trans
    rw [Real.mul_rpow (by positivity) hp.le]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · apply (Real.rpow_le_rpow ((by positivity : 0 ≤ p/2).trans hl)
      (hu.resolve_right hr.not_ge) hr.le).trans
    rw [Real.mul_rpow (by positivity) hp.le]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

private theorem gain {p r : ℝ} (hp : 0 < p) {g u : V n → E}
    (h : TorBall (sob s) g r) (hu : TPer u) (hc : Continuous u)
    (m : Λ n → ℝ) (he : ∀ L k, rayAnalyze L u k = m k * rayAnalyze L g k)
    (hm : ∀ k, m k ∈ Set.Icc 0 1)
    (hw : ∀ k, m k ≠ 0 → p/2 ≤ brk (freq k) ∧ (brk (freq k) ≤ 3*p ∨ t-s ≤ 0)) :
    TorBall (sob t) u (fee (t-s) * p^(t-s) * r) := by
  have hfee : 0 ≤ fee (t-s) * p^(t-s) := mul_nonneg (fee_pos _).le (by positivity)
  refine ⟨hu, hc, mul_nonneg hfee h.nonneg, fun L => ?_⟩
  rw [mul_left_comm]
  change Ball _ (rayAnalyze L u) _
  refine (h.ray L).dom_mul hfee fun k => ?_
  have hb := (sob s).pos k
  have hm₀ := (hm k).1
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm₀]
  by_cases hk : m k = 0
  · rw [hk, zero_mul, mul_zero]
    exact mul_nonneg hfee (by positivity)
  · rw [show sob t k = brk (freq k)^(t-s) * sob s k from by
      rw [sob_apply, sob_apply, ←Real.rpow_add (brk_pos _), sub_add_cancel]]
    rw [mul_assoc]
    exact mul_le_mul (fee_bound hp (hw k hk).1 (hw k hk).2)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hm k).2) hb.le)
      (by positivity) hfee

variable [FiniteDimensional ℝ E]

theorem band_ball {p r : ℝ} (hp : 1 ≤ p) {g : V n → E}
    (h : TorBall (sob s) g r) (t : ℝ) :
    TorBall (sob t) (tLP p g) (fee (t-s) * p^(t-s) * r) :=
  have hp' : 0 < p := by positivity
  have hs := sends_tLP hp' g
  gain hp' h hs.per hs.continuous (fun k => lpBandSym p (freq k))
    (fun L k => by rw [hs.ray]; rfl)
    (fun _ => ⟨lpBandSym_nonneg .., lpBandSym_le_one ..⟩)
    fun _ hk => ⟨(lpBandSym_brk hp hk).1, .inl (lpBandSym_brk hp hk).2⟩

private theorem high_ball {p r : ℝ} (hp : 0 < p) {g : V n → E}
    (h : TorBall (sob s) g r) (ht : t ≤ s) {l : ℕ} (hl : p/2 ≤ dyFreq l) :
    TorBall (sob t) (g - ∑ i ∈ Finset.range (l+1), tLP (dyFreq i) g)
      (fee (t-s) * p^(t-s) * r) := by
  have hs (i : ℕ) := sends_tLP (dyFreq_pos i) g
  refine gain hp h (h.per.sub ?_) (h.continuous.sub ?_)
    (fun k => 1 - lpLowSym (dyFreq l) (freq k)) ?_ ?_ ?_
  · intro x k
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hs i).per x k
  · apply (continuous_congr (fun x => Finset.sum_apply x _ _)).mpr
    exact continuous_finsetSum _ fun i _ => (hs i).continuous
  · intro L k
    rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [fun i => (hs i).ray]
    simp only [lpBandC_apply, dyFreq, ← Finset.sum_mul,
      ← Complex.ofReal_sum, lpBandSym_sum, Complex.ofReal_sub, Complex.ofReal_one,
      sub_mul, one_mul]
  · exact fun _ => ⟨sub_nonneg.mpr (lpLowSym_le_one ..),
      sub_le_self _ (lpLowSym_nonneg ..)⟩
  · intro k hk
    refine ⟨hl.trans (le_of_not_gt fun hn => hk ?_), .inr (sub_nonpos.mpr ht)⟩
    rw [lpLowSym_eq_one (dyFreq_pos _) ((eucl_le_brk _).trans hn.le), sub_self]

theorem tor_band {p : Hy ℝ} (hp : Ev (1 ≤ p)) {g : Hy (V n → E)}
    (h : g ≲g[b, hTor s] A) (t : ℝ) :
    tLP p g ≲g[b, hTor t] p^(t-s)*A :=
  let ⟨_, h, ha⟩ := h
  ⟨_, (hp.and h).mono (fun e => band_ball e.1 e.2 t),
    (b.of_bound (.const_mul _ .rfl)).mul ha⟩

variable [DilationAPI]

theorem loc_band {p : Hy ℝ} (hp : Ev (1 ≤ p)) (h : f ≲g[b, hLoc s] A) (t : ℝ) :
    cLP p f ≲g[b, hLoc t] p^(t-s)*A := by
  simp only [cLP_def]
  exact loc_put fun j => tor_band hp (h.loc_spot j) t

theorem loc_high {p : Hy ℝ} (hp : Ev (1 ≤ p)) {S : Hy (Finset ℕ)}
    (hs : Ev (∃ l, S = Finset.range (l+1) ∧ p/2 ≤ dyFreq l))
    (h : f ≲g[b, hLoc s] A) (ht : t ≤ s) :
    f - ∑ i ∈ S, cLP (dyFreq i) f ≲g[b, hLoc t] p^(t-s)*A := by
  have hh (j : Hy ℤ) : spot j f - ∑ i ∈ S, tLP (dyFreq i) (spot j f)
      ≲g[b, hTor t] p^(t-s)*A := by
    obtain ⟨a, h, ha⟩ := h.loc_spot j
    refine ⟨fee (t-s) * p^(t-s) * a, ?_, (b.of_bound (.const_mul _ .rfl)).mul ha⟩
    filter_upwards [h, hp, hs] with _ h hp hs
    obtain ⟨l, e, hl⟩ := hs
    rw [e]
    exact high_ball (by positivity) h ht hl
  refine (loc_put (g := fun j => spot j f -
    ∑ i ∈ S, tLP (dyFreq i) (spot j f)) hh).congr ?_
  filter_upwards [h.loc_at_zero] with _ he
  simp only [cLP_def, ← map_sum]
  conv_rhs => lhs; rw [← putSpots_spot he]
  rw [← map_sub]
  congr 1; ext j; simp

end

/-! Some bookkeeping for the logarithmic block range. -/

theorem prefix_blocks {N : ℝ} (hN : 1 ≤ N) :
    ∃ l, blocks N = Finset.range (l+1) ∧ N^3/2 ≤ dyFreq l :=
  ⟨_, rfl, (half_le_self (by positivity)).trans (pow_lastBlock hN).1⟩

theorem prefix_filter {N p : ℝ} (hN : 1 ≤ N) (hp : 1 ≤ p) (hu : p ≤ N^3) :
    ∃ l, {i ∈ blocks N | dyFreq i ≤ p} = Finset.range (l+1) ∧ p/2 ≤ dyFreq l := by
  obtain ⟨l, hl, hl'⟩ := exists_nat_pow_near hp (show (1 : ℝ) < 2 by norm_num)
  have hm : StrictMono dyFreq := pow_right_strictMono₀ (by norm_num)
  have htop := hm.le_iff_le.mp (hl.trans (hu.trans (pow_lastBlock hN).1))
  refine ⟨l, ?_, (div_le_iff₀ (by norm_num)).mpr (by simpa [pow_succ, dyFreq] using hl'.le)⟩
  ext i
  simp only [Finset.mem_filter, blocks, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => Nat.lt_succ_iff.mp (hm.lt_iff_lt.mp (h.2.trans_lt hl')),
    fun h => ⟨h.trans htop, (hm.monotone h).trans hl⟩⟩

theorem sum_few {X I : Hy Type} [∀ [UIdx], AddCommGroup X] [∀ [UIdx], Module ℝ X]
    [∀ [UIdx], Nonempty I] {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {p : Family (Gauge X)} (hp : EvValid p)
    {S : Family (Finset I)} (hs : Nat.cast S.card ≲[b] 1)
    {v : Family (I → X)} (h : ∀ i : Family I, Ev (i ∈ S) → GBound R p (v i) A) :
    GBound R p (∑ i ∈ S, v i) A := by
  obtain ⟨a, ha, _, h⟩ := hp.uniform_const (· ∈ S) v A h
  refine ⟨S.card * a, ?_, by simpa only [one_mul] using GRel.mul_right hs ha⟩
  filter_upwards [hp, h] with _ hp h
  simpa only [Finset.sum_const, nsmul_eq_mul] using hp.sum (b := fun _ => a) h

theorem cd_zero {q : Hy ℝ} {i : Hy ℕ} (hp : Ev (0 < q)) (h : f ≲g[b, scC q i] A) :
    f ≲g[b, cdGauge 0] A := by
  simpa only [pow_zero, one_mul] using scC_at hp h (.of_forall (Nat.zero_le _))

/-! ## Dyadic inputs for the statistical wave

Every metric slot lies in the right packet bundle because the `clip`s
are genuine dyadic blocks (or zero). Their slice costs are in the gauge.
This proves suitability for the generator and amplitude bounds on sums
over the allowed slots. -/

local notation "N" => Freq.N

variable [Freq] {C : Hy Calendar} {t : Tune} {d : Hy Core}
  {δ : ℝ} {Q : Hy ℝ} {p : Hy Parts}

theorem dy_scale {j : Hy ℕ} (hj : Ev (j ∈ blocks N)) : Scale (dyFreq j) := block_scale hj

omit [Freq] in
theorem dy_lb (j : Hy ℕ) : Ev (1 ≤ dyFreq j) := .of_forall (one_le_dyFreq j)

section
variable [PacketAPI] [Later] [BridgeAPI]

theorem band_bundle [FiniteDimensional ℝ E] (hq : Scale Q) (h : f ≲g[poly, cdGauge 0] 1) :
    CBundle True Q (cLP Q f) := by
  obtain ⟨a, h, ha⟩ := h
  refine bundle_cLP hq (h.mono ?_) fun x => .trans (.of_le (.of_forall (norm_nonneg _))
    (h.mono fun h => CdBall.eval h x)) ha
  intro _ h
  simpa only [Nat.cast_zero] using (CdBall.isCd h)

theorem clip_bundle (B : Hy ℝ) {v : Hy Tensor} (hv : v ≲g[poly, cdGauge 0] 1)
    {j : Hy ℕ} (hj : Ev (j ∈ blocks N)) :
    CBundle True (dyFreq j) (clip B j v) := by
  by_cases h : Ev (dyFreq j ≤ B)
  · exact (band_bundle (dy_scale hj) hv).congr (h.mono fun h => by rw [clip, ite_eq_left h])
  · exact CBundle.zero.congr ((ev_not.mpr h).mono fun h => by rw [clip, ite_eq_right h]; rfl)

omit [PacketAPI] [Later] [BridgeAPI] in
theorem times_log : Real.log N * A ≲ₛ A := by
  simpa only [one_mul, subpow] using Freq.huge.log_subpow.mul (.refl A)

theorem batch_allowed (hc : Calendar.Good C) (h : Ev (p ∈ batch N C.l δ d)) :
    Allowed d δ (topFreq N δ) p where
  stop := h.mono fun h => batch_stop h
  launch k := by
    have hk := hc.huge k (.const _)
    refine ⟨Real.log N * radius N δ, ?_, times_log⟩
    filter_upwards [h, hk] with _ h hk using Gas.PhaseBall.of_le h.2.1 (Nat.cast_le.mp hk.le)
  slot {j} hj := by
    have hs : p.1 ≲g[subpow, slotsG N d] radius N δ :=
      ⟨_, h.mono (fun h => h.1), times_log⟩
    obtain ⟨hs, ht⟩ := (gbound_slotG (dy_scale hj).pos).mp (gbound_slotsG.mp hs j hj)
    refine ⟨?_, cslice (hs.trans (by fgrow [])), cslice (ht.trans (by fgrow []))⟩
    obtain ⟨B, h⟩ := ev_exists.mp (h.mono fun h => h.2.2)
    obtain ⟨v, h⟩ := ev_exists.mp (h.mono fun h => h.2)
    refine (clip_bundle B (v := v) (cd_zero (i := 100) Freq.huge.pos ?_) hj).congr
      (h.mono fun h => (congrFun h.2 j).symm)
    have hv : v ≲g[subpow, scC N 100] radius N δ :=
      ⟨_, h.mono (fun h => h.1), times_log⟩
    exact (hv.mono subpow_le_poly).trans (radius_tame _).1

end

section
variable [PacketAPI]

theorem slot_nice {q : Hy ℝ} {v : Hy Tensor} (hq : Scale q) (h : Slot d δ q v) :
    CNice subpow q (radius N δ) v := by
  have hA := (radius_tame δ).mul (hq.tame.rpow_posBase hq.pos (-1 - sExp))
  exact (show CSlip True q v _ from ⟨hq, hA, h.bundle, h.slice⟩).stamp.nice.mono
    (by dgrow [hq.pos, hq.lower])

theorem nice_through {B : Hy ℝ} (hq : Ev (1 ≤ Q)) (hp : Allowed d δ B p) :
    CNice subpow Q (radius N δ) (Parts.through N Q p) := by
  simp only [Parts.through_apply]
  refine cnice_of_scC hq fun i => sum_few scC_evValid ?_ fun j hj => ?_
  · exact blocks_subset_card (.of_forall fun h => (Finset.mem_filter.mp h).1)
  · have hjb := hj.mono fun h => (Finset.mem_filter.mp h).1
    have hs := dy_scale hjb
    refine ((slot_nice hs (hp.slot hjb)).mono_freq (hs.pos.mono ne_of_gt) ?_).scC hq i
    exact .of_le (hs.pos.mono le_of_lt) (hj.mono fun h => (Finset.mem_filter.mp h).2)

end

omit [Freq] in
theorem v_through (M Q : ℝ) (y : Y) :
    Parts.v M (crop Q y) = Parts.through M Q (crop Q y) := by
  rw [Parts.v_apply, Parts.through_apply]
  symm
  exact Finset.sum_subset (Finset.filter_subset ..) fun i hi hn =>
    crop_stop Q y i (not_le.mp fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩))

omit [Freq] in
theorem through_crop (M : ℝ) {p q : ℝ} (hp : p ≤ q) (y : Y) :
    Parts.through M p (crop q y) =
      ∑ j ∈ (blocks M).filter (dyFreq · ≤ p), cLP (dyFreq j) y.v := by
  rw [Parts.through_apply, crop_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [clip, ite_eq_left ((Finset.mem_filter.mp hj).2.trans hp)]

theorem high_through [DilationAPI] {s t : ℝ} {B : Hy ℝ} {y : Hy Y}
    (hq : Ev (1 ≤ Q)) (hu : Ev (Q ≤ N^3)) (hb : Ev (Q ≤ B))
    (h : y.v ≲g[subpow, hLoc s] A) (ht : t ≤ s) :
    y.v - Parts.through N Q (crop B y) ≲g[subpow, hLoc t] Q^(t-s) * A :=
  (loc_high hq (((Freq.huge.one_lt.and hq).and hu).mono fun ⟨⟨h, hq⟩, hu⟩ =>
    prefix_filter h.le hq hu) h ht).congr
    (hb.mono fun hb => by rw [through_crop N hb])

/-! ## Tail estimates

For `Groomed` we need to partial-sum the slots through the wave and gas cutoffs.
Both are within the logarithmic range. For either tail of v we get a high-pass
gain. At the wave cutoff spend three extra derivatives from the Y gauge.
At the gas cutoff, for both v and w, we ask a thousandth of a derivative less;
that suffices, and saves a little more than δ in the exponent. -/

private theorem step_ag (ht : t.Good) : Ev (1 ≤ N^t.ag ∧ N^t.ag ≤ N) :=
  Freq.huge.one_lt.mono fun h =>
    ⟨Real.one_le_rpow h.le ht.ag.1.le, (Real.rpow_le_rpow_of_exponent_le h.le
      (ht.ag.2.le.trans (by norm_num [gap]))).trans (Real.rpow_one N).le⟩

theorem lb_crop (ht : t.Good) : Ev (1 ≤ cropFreq N t.beta) :=
  (Freq.huge.one_lt.and ht.crop_cut).mono fun h => h.1.le.trans h.2.1

theorem crop_power (ht : t.Good) {j : ℕ} (hj : j ≤ 30+t.k) :
    cropFreq N t.beta ^ j ≲ₛ N ^ j * N ^ (t.δ / 100) := by
  have h : (1 + 10*t.beta) * j ≤ j + t.δ / 100 := by
    have hj' : (j : ℝ) ≤ 30 + t.k := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_left hj' ht.beta_pos.le, ht.beta_le, ht.beta_k, ht.δ_pos]
  refine .trans (.of_ev_eq ?_) ((freq_le h).trans (.of_ev_eq ?_))
  · exact Freq.huge.pos.mono fun a => (Real.rpow_mul_natCast a.le ..).symm
  · exact Freq.huge.pos.mono fun a => by rw [Real.rpow_add a, Real.rpow_natCast]

section

variable {i : ℕ} {y : Hy Y} (ht : t.Good)
local notation "R(" t ")" => radius N (Tune.δ t)
local notation "cut(" t ")" => cropFreq N (Tune.beta t)
include ht

section
variable [PacketAPI] [Later] [BridgeAPI]

theorem allowed_crop (hc : Calendar.Good C) (hy : BudgetY C t d i y) :
    Allowed d t.δ (topFreq N t.δ) (crop cut(t) y) :=
  batch_allowed hc (ht.in_batch hy)

theorem lo_crop (hc : Calendar.Good C) (hy : BudgetY C t d i y) :
    CNice subpow (N^t.ag) R(t) (Parts.lo N t.ag (crop cut(t) y)) :=
  nice_through ((step_ag ht).mono And.left) (allowed_crop ht hc hy)

theorem nice_crop (hc : Calendar.Good C) (hy : BudgetY C t d i y) :
    CNice subpow cut(t) R(t) (Parts.v N (crop cut(t) y)) :=
  (nice_through (lb_crop ht) (allowed_crop ht hc hy)).congr (.of_forall (v_through ..).symm)

private theorem smooth (hc : Calendar.Good C) (hi : RunLevel t i) (hy : BudgetY C t d i y) :
    Parts.v N (crop cut(t) y) ≲g[subpow, scC N (30+i)] N^(-1 - 0.9*t.δ) := by
  refine (gbound_scC Freq.huge.pos).mpr fun j hj => ?_
  have h := (nice_crop ht hc hy).scC (lb_crop ht) j
  refine ((gbound_scC ht.crop_cut.pos).mp h j le_rfl).trans ?_
  dgrow [crop_power ht (hj.trans (Nat.add_le_add_left hi.2 30)), ht.powers]

end

variable [DilationAPI]

private theorem tail (hy : BudgetY C t d i y) :
    y.v - Parts.v N (crop cut(t) y) ≲g[subpow, scH N (i+2 : ℝ)]
      N^(-1 - sExp - t.beta) * R(t) := by
  obtain ⟨_, _, hv⟩ := (gbound_vG Freq.huge.pos).mp (gbound_yG.mp hy.soft).1
  obtain ⟨ha, hb⟩ := (gbound_metricG Freq.huge.pos).mp hv
  have hu : Ev (cut(t) ≤ N^3) := by
    have h : cut(t) ≺ₛ N^3 := by dgrow [ht.powers] unfolding [cropFreq]
    filter_upwards [h.strict.lt, Freq.huge.pos] with _ h hp
    exact (le_abs_self _).trans (h.le.trans (abs_of_pos (by positivity)).le)
  simp only [v_through]
  refine (gbound_scH Freq.huge.pos).mpr
    ⟨(high_through (lb_crop ht) hu (.of_forall le_rfl) ha (by norm_num [sExp])).trans ?_,
     (high_through (lb_crop ht) hu (.of_forall le_rfl) hb (by push_cast; linarith)).trans ?_⟩
  · dgrow [ht.powers] unfolding [cropFreq]
  · push_cast
    rw [show i+(2:ℝ) - (4+i+1) = -3 from by ring]
    dgrow [ht.powers] unfolding [cropFreq]

private theorem gas_v {s : ℝ} {Y' : Hy Y}
    (h : Y'.v ≲g[subpow, hLoc (s+1)] N^(5*t.beta) * A) :
    Y'.v - Parts.lo N t.ag (crop cut(t) Y') ≲g[subpow, hLoc (s+1-1/1000)] A * N^(-t.δ) := by
  have hu := step_ag ht
  have hb := (hu.and ht.crop_cut).mono fun h => h.1.2.trans h.2.1
  have hu' := (hu.and Freq.huge.one_lt).mono fun h =>
    h.1.2.trans (show _ ≤ N^3 from le_self_pow₀ h.2.le (by decide))
  refine (high_through (hu.mono And.left) hu' hb h
    (sub_le_self _ (by norm_num))).trans ?_
  rw [sub_sub_cancel_left]
  dgrow [ht.powers]

private theorem gas_at (hy : BudgetY C t d i y)
    {s : ℝ} (hs : sExp ≤ s) (hi : s ≤ i) :
    y.u - Parts.lo N t.ag (crop cut(t) y)
      ≲g[subpow, hLoc (s+1-1/1000)] N^(s-sExp) * (R(t) * N^(-t.δ)) := by
  obtain ⟨hv, hw, -⟩ := gbound_yG.mp hy.soft
  have hv := ((gbound_vG Freq.huge.pos).mp hv).2.2
  have hw := ((gbound_wG Freq.huge.pos).mp hw).2.2
  simp only [Y.u_apply, add_sub_right_comm (α := Tensor)]
  refine hLoc_evValid.add ((gas_v ht (Y' := y) (s := s) (A := N^(s-sExp)*R(t)) ?_).trans
    (.of_ev_eq (.of_forall (mul_assoc ..)))) ?_
  · refine (gbound_twoG_at Freq.huge.pos hv (.of_forall (add_le_add_left hs 1))
      (.of_forall (add_le_add_left (hi.trans (by gcongr; omega)) 1))).trans ?_
    dgrow [Freq.huge.pos]
  · have hlo : 0 ≤ s+1-1/1000 := by unfold sExp at hs; linarith only [hs]
    have hu := (sub_le_self (s+1) (by norm_num : (0:ℝ) ≤ 1/1000)).trans (add_le_add_left hi 1)
    refine (gbound_twoG_at Freq.huge.pos hw (.of_forall hlo) (.of_forall hu)).trans ?_
    dgrow [ht.powers]

end

theorem groomed [PacketAPI] [Later] [BridgeAPI] [DilationAPI]
    {i : ℕ} {y : Hy Y}
    (hc : Calendar.Good C) (ht : t.Good) (hi : RunLevel t i) (hy : BudgetY C t d i y) :
    Groomed t i y (crop (cropFreq N t.beta) y) where
  smooth := smooth ht hc hi hy
  tail := tail ht hy
  gas := by
    have hs := sExp_le hi.pos
    refine (gbound_twoG Freq.huge.pos).mpr ⟨?_, ?_⟩
    · simpa only [sub_self, Real.rpow_zero, one_mul] using gas_at ht hy le_rfl hs
    · rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]
      exact gas_at ht hy hs le_rfl

end

section

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Cyl Micro

open Matrix EAlg
open scoped ContDiff

local notation "N" => Freq.N

variable {m : ℕ}

/-! ## Scaled derivatives and coefficients -/

def action (a : V 4 → Mat m 10) (v : Tensor) : V 4 → V m :=
  fun x => a x *ᵥ v x

def coL : DiffSlot → RowArg → Mat 10 10
  | .val => fun r => -r.C
  | .grad j => fun r => -(r.B j - ∑ i, r.η i • r.A i j)
  | .hess i j => fun r => -r.A i j

def readL (v : Tensor) : DiffSlot → Tensor
  | .val => v
  | .grad j => rpd j v
  | .hess i j => rpd i (rpd j v)

def matL (d : Core) (s : DiffSlot) : V 4 → Mat 10 10 :=
  puncture fun x => coL s (d.row x)

def coH (j : Ix) (r : RowArg) : Mat 4 10 :=
  lorenz r.g0 (Pi.single j 1)

def matH (d : Core) (j : Ix) : V 4 → Mat 4 10 :=
  puncture fun x => coH j (d.row x)

theorem lhs_eq (d : Core) {v : Tensor} (hv : IsCd 2 v) :
    lhs d v = ∑ s, action (matL d s) (readL v s) := by
  funext x
  simp only [Finset.sum_apply, action, matL]
  by_cases hx : x = 0
  · simp [hx, lhs_origin]
  simp only [puncture_eq _ hx]
  rw [lhs_apply, act_lin, ← Jets.ofWJ_toWJ (jPhys v x), phys_wj hv, rj2_eq hv, DiffSlot.sum_split]
  rw [← Core.row_η d]
  set r := d.row x
  change -(r.C *ᵥ v x + (∑ i, r.B i *ᵥ rpd i v x) +
    ∑ i, ∑ j, r.A i j *ᵥ (rpd i (rpd j v) x - r.η i • rpd j v x)) = _
  simp only [coL, readL, mulVec_sub, mulVec_smul, Finset.sum_sub_distrib, neg_mulVec,
    sub_mulVec, sum_mulVec, smul_mulVec, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => r.η i • (r.A i j *ᵥ rpd j v x))]
  abel

theorem harmonic_eq (d : Core) (v : Tensor) :
    harmonic d v = ∑ i, action (matH d i) (rpd i v) := by
  funext x
  simp only [Finset.sum_apply, action, matH, harmonic]
  by_cases hx : x = 0
  · simp [hx]
  simp only [puncture_eq _ hx, coH, Core.row_g0]

theorem coL_cd (s : DiffSlot) (r : RowArg) (hr : r.Admissible) :
    ContDiffAt ℝ ∞ (coL s) r := by
  have ha (i j : Ix) : ContDiffAt ℝ ∞ (fun r => r.A i j) r :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hr.regular.A_cd i) j
  cases s with
  | val => exact hr.regular.C_cd.neg
  | grad j =>
    have hη : ContDiffAt ℝ ∞ RowArg.η r := contDiffAt_snd.snd.fst
    unfold coL
    exact ((contDiffAt_pi.mp hr.regular.B_cd j).sub (.sum fun i _ =>
      (contDiffAt_pi.mp hη i).smul (ha i j))).neg
  | hess i j => exact (ha i j).neg

theorem coH_cd (j : Ix) (r : RowArg) (hr : r.Admissible) :
    ContDiffAt ℝ ∞ (coH j) r :=
  lorenz_cd RowArg.g0_cd.contDiffAt contDiffAt_const hr.regular.reg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (V 4 → E)} {A : Hy ℝ}
  {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [gr : GRel R b]
  {d d' : Hy Core} {v : Hy Tensor} {k : ℕ}

theorem niceL (hd : Background d) (s : DiffSlot) :
    CNice sharp 1 1 (matL d s) :=
  hd.row_cd (coL_cd s)

theorem niceH (hd : Background d) (j : Ix) :
    CNice sharp 1 1 (matH d j) :=
  hd.row_cd (coH_cd j)

theorem cd_fuzz [Freq] {g : Hy (V 4 → E)} (hf : CReg f) (hg : CReg g)
    (h : f ≋ g) (j : ℕ) : (f-g) ≺₀g[poly, cdGauge j] 1 := by
  obtain ⟨a, ha, hc⟩ := (hf.sub hg).cdGauge_small (Fuzz.sub_zero_iff.mpr h).norm j
  exact ⟨a, ha, hc.little⟩

theorem varyL [Freq] [Later] (hd : Background d) (hd' : Background d')
    (hn : Nudge d d') (s : DiffSlot) (j : ℕ) :
    matL d s - matL d' s ≺₀g[poly, cdGauge j] 1 :=
  cd_fuzz (niceL hd s).reg_sharp (niceL hd' s).reg_sharp (hn.row_cd hd hd' (coL_cd s)) j

theorem cd_down (h : GBound R (cdGauge k) f A) {j : ℕ} (hj : j ≤ k) :
    GBound R (cdGauge j) f A :=
  h.map (.of_forall fun _ hf => CdBall.lower hf hj)

theorem reg_cd (h : GBound R (cdGauge k) f A) : Ev (IsCd k f) :=
  h.mem.mono fun | ⟨_, h⟩ => h.1

include gr in
theorem cd_rpd (h : GBound R (cdGauge (k+1)) f A) (i : Ix) :
    GBound R (cdGauge k) (rpd i f) A := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨C, -, hc⟩ := exists_cd_rpd_bound (n := 4) (E := E) k
  exact ⟨_, ha.mono (hc i f a), GRel.pre (b.of_bound (.const_mul C .rfl)) h⟩

include gr in
theorem cd_readL (h : GBound R (cdGauge (k+2)) v A) (s : DiffSlot) :
    GBound R (cdGauge k) (readL v s) A := by
  cases s with
  | val => exact cd_down h (by omega)
  | grad i => exact cd_down (cd_rpd h i) (by omega)
  | hess i j => exact cd_rpd (cd_rpd h j) i

theorem cd_action {a : Hy (V 4 → Mat m 10)}
    (ha : GBound R (cdGauge k) a 1) (hv : v ≲g[b, cdGauge k] A) :
    GBound R (cdGauge k) (action a v) A := by
  obtain ⟨c, hc, hc'⟩ := ha
  obtain ⟨r, hr, hr'⟩ := hv
  let L : Mat m 10 →L[ℝ] V 10 →L[ℝ] V m := mulVecB
  refine ⟨‖L‖ * (2 ^ k * c * r), (hc.and hr).mono fun p => CdBall.bilinear L p.1 p.2, ?_⟩
  have h := GRel.mul_left (GRel.pre (b.of_bound (.const_mul (2^k) .rfl)) hc') hr'
  simp only [one_mul] at h
  exact GRel.pre (b.of_bound (.const_mul _ .rfl)) h

theorem lhs_cd (hd : Background d) (hb : sharp ≤ b)
    (h : v ≲g[b, cdGauge (k+2)] A) :
    lhs d v ≲g[b, cdGauge k] A := by
  have hr : Ev (IsCd 2 v) := by
    simpa using reg_cd (cd_down h (Nat.le_add_left 2 k))
  refine GBound.congr ?_ (hr.mono fun e => (lhs_eq d e).symm)
  exact cd_evValid.sum fun s _ =>
    cd_action (((niceL hd s).cdGauge k).mono hb) (cd_readL h s)

theorem harmonic_cd (hd : Background d) (hb : sharp ≤ b)
    (h : v ≲g[b, cdGauge (k+1)] A) :
    harmonic d v ≲g[b, cdGauge k] A := by
  simp only [harmonic_eq]
  exact cd_evValid.sum fun i _ =>
    cd_action (((niceH hd i).cdGauge k).mono hb) (cd_rpd h i)

theorem vary_lhs [Freq] [Later] (hd : Background d) (hd' : Background d')
    (hn : Nudge d d') (h : v ≲g[poly, cdGauge (k+2)] A) :
    lhs d v - lhs d' v ≺₀g[poly, cdGauge k] A := by
  have hr : Ev (IsCd 2 v) := by
    simpa using reg_cd (cd_down h (Nat.le_add_left 2 k))
  refine (cd_evValid.sum (t := Finset.univ) fun s _ =>
    cd_action (varyL hd hd' hn s k) (cd_readL h s)).congr (hr.mono fun e => ?_)
  rw [lhs_eq d e, lhs_eq d' e]
  funext x
  simp only [Finset.sum_apply, action, Pi.sub_apply, sub_mulVec, Finset.sum_sub_distrib]

/-! ## Slots: coarse control; moving between nearby macro data -/

variable [Freq] [DilationAPI] {j : Hy ℕ}

theorem clip_cd (B : Hy ℝ) (hj : Ev (j ∈ blocks N))
    (h : v ≲g[poly, cdGauge 0] A) (j' : ℕ) :
    clip B j v ≲g[poly, cdGauge j'] A := by
  by_cases hc : Ev (dyFreq j ≤ B)
  · have hq := dy_scale hj
    refine GBound.congr ?_ (hc.mono fun e => by rw [clip, ite_eq_left e])
    refine ((loc_band (dy_lb j) h.cd_loc (j'+3)).loc_cd (by linarith)).trans ?_
    fgrow [hq.tame.rpow_posBase hq.pos ((j':ℝ)+3-↑(0:ℕ))]
  · exact cd_evValid.zero.congr ((ev_not.mpr hc).mono fun e => by rw [clip, ite_eq_right e]; rfl)

variable [Later]

theorem clips (hd : Background d) (B : Hy ℝ) (h : v ≲g[poly, cdGauge 0] A) :
    (fun j => clip B j v) ≲g[poly, slotsG N d] A := by
  refine gbound_slotsG.mpr fun j hj => ?_
  have hq := dy_scale hj
  have hv := clip_cd B hj h (0+2)
  have hL := lhs_cd hd (sharp_le.trans subpow_le_poly) hv
  refine (gbound_slotG hq.pos).mpr ⟨(slice_cd hv).trans ?_, (slice_cd hL).trans ?_⟩
  · fgrow [hq.tame.rpow_posBase hq.pos (-1-sExp)]
  · fgrow [hq.tame.rpow_posBase hq.pos dExp]

theorem control (hd : Background d) (B : Hy ℝ) :
    Ev (∃ c : ℝ, ∀ v : Tensor, ∀ r, cdGauge 100 v r →
      slotsG N d (fun j => clip B j v) (c*r)) := by
  obtain ⟨c, -, -, hc⟩ := slotsG_evValid.uniform
    (fun p : Tensor × ℝ => cdGauge 100 p.1 p.2)
    (fun p j => clip B j p.1) Prod.snd fun _ hp =>
      clips hd B (cd_down (GBound.of_ball hp) (by decide))
  exact hc.mono fun hc => ⟨c, fun v r h => by
    rw [← abs_of_nonneg ((cdGauge_valid _).nonneg h)]
    exact hc (v,r) h⟩

omit [DilationAPI] in
theorem slot_move (hd : Background d) (hd' : Background d') (hn : Nudge d' d)
    {q : Hy ℝ} (hq : Scale q) (h : v ≲g[poly, cdGauge 2] A)
    (hs : Ev (slotG d q v A)) :
    Ev (slotG d' q v (2*A)) := by
  have hdif : lhs d' v - lhs d v ≺₀g[poly, sliceG] (q^dExp*A) :=
    (slice_cd (vary_lhs (k := 0) hd' hd hn h)).trans (by
      fgrow [hq.tame.rpow_posBase hq.pos dExp])
  have hb := vs.little_iff.mp (hdif.little_mono (Budget.base_le _)) 1 zero_lt_one
  filter_upwards [hs, hq.pos, hb] with _ hs hq hb
  have ha := slotG_valid.nonneg hs
  rw [one_mul, abs_of_nonneg (by positivity)] at hb
  rw [slotG_ball hq] at hs ⊢
  rw [two_mul, mul_add, mul_add]
  refine ⟨sliceG_valid.mono hs.1 (le_add_of_nonneg_right (by positivity)), ?_⟩
  simpa only [sub_add_cancel] using sliceG_valid.add hb hs.2

theorem slots_move (hd : Background d) (hd' : Background d') (hn : Nudge d' d)
    (B : Hy ℝ) (h : v ≲g[poly, cdGauge 0] A)
    (hs : Ev (slotsG N d (fun j => clip B j v) A)) :
    Ev (slotsG N d' (fun j => clip B j v) (2*A)) := by
  simp only [slotsG_ball] at hs ⊢
  exact ev_forall.mpr fun j => ev_imp.mpr fun hj =>
    slot_move hd hd' hn (dy_scale hj) (clip_cd B hj h 2)
      ((hs.and hj).mono fun p => p.1 j p.2)

theorem move (hd : Background d) (hd' : Background d') (hn : Nudge d' d)
    (β : ℝ) (i : ℕ) :
    Ev (∀ v r, vG N β d i v r → vG N β d' i v (2*r)) := by
  refine ev_forall.mpr fun u => ev_forall.mpr fun r => ev_imp.mpr fun h => ?_
  have hs := slots_move hd hd' hn (cropFreq N β)
    (cd_zero (i := midLevel i) Freq.huge.pos (GBound.of_ball (h.mono fun ht => ht.1)))
    (h.mono fun ht => ht.2.1)
  filter_upwards [h, hs] with _ h hs
  have hr := vG_valid.nonneg h
  have h₂ := vG_valid.mono h (show r ≤ 2*r by linarith)
  exact ⟨h₂.1, hs, h₂.2.2⟩

omit [Freq] [Later] in
theorem ySpaceAPI [PacketAPI] [BridgeAPI] : YSpaceAPI where
  batch_allowed hc _ _ _ := batch_allowed hc
  groomed hc ht _ := groomed hc ht
  move hc _ hd hd' hn _ :=
    move (hc.bg hd) (hc.bg hd') (hc.nudge hn.symm) _ _
  control hc _ hd := control (hc.bg hd) _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Dub.ySpaceAPI

end

open SmoothBranching.Extensions

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Cyl Micro

open _root_.Matrix EAlg
open Rig.Spaces
open scoped _root_.ContDiff

local notation "X" => V 4

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : Hy X} {d : Hy Core}

/-! ## Extending off the spot -/

abbrev Frame := Ten ℝ × Block

def domain : Set Frame := {p | Wave.GoodPair p.1 p.2}

theorem open_domain : IsOpen domain := Wave.makePolarBase.open_pair

def bland : Frame := (ten (eta 4), 1, 1, 0)

def mix (p : ℝ × Frame) : Frame :=
  (ten (blend p.1 (EAlg.mat p.2.1)), p.1 • p.2.2 + (1-p.1) • bland.2)

private theorem mix_cd : ContDiff ℝ ∞ mix := by
  exact (ten.contDiff.comp (blend_smooth.comp (contDiff_fst.prodMk
    (EAlg.mat.contDiff.comp contDiff_snd.fst)))).prodMk
    ((contDiff_fst.smul contDiff_snd.snd).add ((contDiff_const.sub contDiff_fst).smul contDiff_const))

private theorem mix_zero (p : Frame) : mix (0,p) = bland := by
  simp [mix, Rig.Spaces.blend_zero, bland]

private theorem mix_one (p : Frame) : mix (1,p) = p := by
  simp [mix, blend_one, ten_mat]

private theorem bland_mem : bland ∈ domain :=
  ⟨by simpa only [bland, mat_ten, symmMat_of_isSymm (isSymm_eta _)] using sliced_eta 4,
   by simp only [bland, Block.Pos, Block.A, Block.B, symmMat_of_isSymm isSymm_one]
      exact ⟨.one, .one⟩⟩

private theorem mix_mem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (p : Frame) (hp : p ∈ domain) : mix (t,p) ∈ domain := by
  rcases ht.1.eq_or_lt with rfl|ht₀
  · rw [mix_zero]; exact bland_mem
  rcases ht.2.eq_or_lt with rfl|ht₁
  · rw [mix_one]; exact hp
  change Wave.GoodPair p.1 p.2 at hp
  constructor
  · have h := blend_sliced t hp.sliced
    simpa only [mix, mat_ten, symmMat_of_isSymm h.isSymm] using h
  · have hb : bland.2.Pos := (show Wave.GoodPair .. from bland_mem).pos
    simp only [mix, Block.Pos, Block.A, Block.B, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, map_add, map_smul]
    exact ⟨(hp.pos.1.smul ht₀).add (hb.1.smul (sub_pos.mpr ht₁)),
      (hp.pos.2.smul ht₀).add (hb.2.smul (sub_pos.mpr ht₁))⟩

structure Posh (f : Hy (X → E)) : Prop where
  per : Ev (TPer f)
  jet (x : Hy X) : AllJetAt sharp 1 f x

namespace Posh
variable {f : Hy (X → E)}

theorem cd (h : Posh f) (k : ℕ) : Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun x => (h.jet x k).cd

protected theorem pd (h : Posh f) (i : Ix) : Posh (pd i f) :=
  ⟨h.per.mono fun p => p.pd i, fun x => (h.jet x).pd i⟩

theorem prod {g : Hy (X → F)} (h : Posh f) (k : Posh g) :
    Posh (fun x => (f x, g x)) :=
  ⟨(h.per.and k.per).mono (fun p x i => Prod.ext (p.1 x i) (p.2 x i)),
    fun x => (h.jet x).prodMk (k.jet x)⟩

theorem via {g : E → F} {s : Set E}
    (h : Posh f) (hs : ∀ x : Hy X, Halo 2 s (f x))
    (hg : ∀ a ∈ s, ContDiffAt ℝ ∞ g a) :
    Posh (fun x => g (f x)) :=
  ⟨h.per.mono (fun p x i => congrArg g (p x i)),
    fun x => (h.jet x).comp_left ((hs x).allJetAt hg)⟩

theorem comp [FiniteDimensional ℝ E] {g : E → F}
    (h : Posh f) (hg : ContDiff ℝ ∞ g) : Posh (fun x => g (f x)) :=
  h.via (fun x => .univ_of_norm (h.jet x).val) (fun _ _ => hg.contDiffAt)

theorem wrap_mask {θ : X → ℝ} (h : Mask θ) : Posh (wrapFun θ) := by
  refine ⟨.of_forall (tPer_wrapFun _), fun x k => ?_⟩
  have hc := h.smooth
  have hx : AllJetAt sharp 1 θ (wrap x) :=
    .of_compact (isCompact_closedBall (0 : X) (1/2)) (fun _ _ => hc.contDiffAt)
      (.of_forall (mem_closedBall_zero_iff.mpr (norm_wrap _)))
  refine ⟨.of_forall ((h.short.contDiff_wrap hc).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  simpa only [h.short.jnorm_wrap] using (hx k).bound

end Posh

def frame (d : Core) (j : ℤ) : X → Frame :=
  wrapFun fun y => mix (torMask y, d.g (dy j y), d.block (dy j y))

theorem frame_scroll (d : Core) (i j : ℤ) :
    frame (scroll i d) j = frame d (i+j) := by
  simp only [frame, dy_add]
  rfl

theorem frame_band (d : Core) (j : ℤ) {x : X} (hx : x ∈ spotBand) :
    frame d j x = (d.g (dy j x), d.block (dy j x)) := by
  have hr := interior_subset (spot_subset hx)
  simp only [frame, wrapFun, ring_wrap hr, torMask_one hr, mix_one]

structure Framed (p : Hy (X → Frame)) : Prop extends Posh p where
  halo (x : Hy X) : Halo 2 domain (p x)

theorem Framed.mem {p : Hy (X → Frame)} (h : Framed p) : Ev (∀ x, p x ∈ domain) :=
  ev_forall.mpr fun x => (h.halo x).mem open_domain

theorem framed (hd : Background d) (j : Hy ℤ) : Framed (frame d j) where
  toPosh := by
    obtain ⟨θ, h, e⟩ := mask_torMask.enlarge
    have eq (d : Core) (j : ℤ) : frame d j = fun x =>
        mix (wrapFun torMask x, look j θ (fun y => (d.g y, d.block y)) x) := by
      funext x
      simp only [frame, wrapFun, look_apply]
      by_cases hz : torMask (wrap x) = 0
      · rw [hz, mix_zero, mix_zero]
      rw [e.self_of_nhdsSet _ (subset_closure
        (show wrap x ∈ Function.support torMask from hz)), one_smul]
    have hl : Posh (look j θ fun y => (d.g y, d.block y)) :=
      ⟨.of_forall (tPer_look _ _ _), fun x n =>
        look_jet ((hd.g.prodMk hd.block).cdGauge n) h j x⟩
    simp only [eq]
    exact ((Posh.wrap_mask mask_torMask).prod hl).comp mix_cd
  halo x := by
    by_cases hx : Ev (wrap x = 0)
    · refine (Halo.const bland_mem).congr (hx.mono fun h => ?_)
      simp [frame, wrapFun, h, mask_torMask.at_zero, mix_zero]
    have hy : Ev (dy j (wrap x) ≠ 0) :=
      (ev_not.mpr hx).mono fun h => (dy_eq_zero j).not.mpr h
    have ht := Halo.of_isCompact (k := 2) isCompact_Icc (.of_forall (torMask_range (wrap x)))
    exact (ht.prod ((hd.metric hy).prod (hd.blockPos hy))).map
      (fun _ _ => mix_cd.continuous.continuousAt)
      (fun _ h => mix_mem _ h.1 _ ⟨h.2.1, h.2.2⟩)

/-- Extension of scaled derivative weight. -/
def ρ (x : X) : ℝ := wrapFun (torMask * (rad-1)) x + 1

theorem ρ_band {x : X} (hx : x ∈ spotBand) : ρ x = rad x := by
  have hr := interior_subset (spot_subset hx)
  simp [ρ, wrapFun, ring_wrap hr, torMask_one hr]

theorem ρ_posh : Posh ρ :=
  (Posh.wrap_mask (mask_torMask.mul_off (θ := rad-1)
    fun _ hx => (contDiffAt_rad hx).sub contDiffAt_const)).comp (contDiff_id.add contDiff_const)

theorem ρ_lb (x : X) : 1/256 ≤ ρ x := by
  simp only [ρ, wrapFun, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  rcases torMask_range (wrap x) with ⟨hl, hu⟩
  rcases hl.eq_or_lt with h|h
  · rw [← h]; norm_num
  nlinarith [(torMask_support h.ne').1]

theorem ρ_halo (x : Hy X) : Halo 2 (Set.Ioi 0) (ρ x) :=
  ((Halo.univ_of_norm (ρ_posh.jet x).val).of_closed isClosed_Ici
    (.of_forall (ρ_lb x))).mono fun _ h => lt_of_lt_of_le (show (0:ℝ)<1/256 by norm_num) h

/-! ## Principal operators -/

abbrev Scene := X → Frame

def topL (p : Scene) (i j : Ix) : X → Mat 10 10 :=
  fun x => -Gravity.linA (p x).1 (p x).2 i j

def topH (p : Scene) (i : Ix) : X → Mat 4 10 :=
  fun x => lorenz (p x).1 (Pi.single i 1)

def dρ (i : Ix) (f : X → E) : X → E := fun x => ρ x • pd i f x

def model (p : Scene) (v : Tensor) : Tensor :=
  ∑ i, ∑ j, action (topL p i j) (dρ i (dρ j v))

def ometer (p : Scene) (v : Tensor) : X → V 4 :=
  ∑ i, action (topH p i) (dρ i v)

variable {p : Hy Scene}

theorem Framed.topL (h : Framed p) (i j : Ix) : Posh (Dub.topL p i j) := by
  apply h.toPosh.via (g := fun f => -Gravity.linA f.1 f.2 i j) h.halo
  intro a ha
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp (Gravity.linA_cd contDiffAt_fst contDiffAt_snd
    (Wave.GoodPair.regular ha)) i) j).neg

theorem Framed.topH (h : Framed p) (i : Ix) : Posh (Dub.topH p i) := by
  apply h.toPosh.via (g := fun f => lorenz f.1 (Pi.single i 1)) h.halo
  intro a ha
  exact lorenz_cd contDiffAt_fst contDiffAt_const (Wave.GoodPair.regular ha)

def Agree (a : X → E) (b : ℤ → X → E) : Prop :=
  ∀ k x, wrap x ∈ spotBand → b k x = a (dy k (wrap x))

theorem agreeL (d : Core) (i j : Ix) :
    Agree (matL d (.hess i j)) (fun k => topL (frame d k) i j) := by
  intro k x hx
  rw [matL, puncture_eq _ ((dy_eq_zero _).not.mpr hx.1)]
  simp only [coL, RowArg.A, Core.row_g0, Core.row_b0, topL, frame, wrapFun,
    torMask_one (interior_subset (spot_subset hx)), mix_one]

theorem agreeH (d : Core) (i : Ix) :
    Agree (matH d i) (fun k => topH (frame d k) i) := by
  intro k x hx
  rw [matH, puncture_eq _ ((dy_eq_zero _).not.mpr hx.1)]
  simp only [coH, Core.row_g0, topH, frame, wrapFun,
    torMask_one (interior_subset (spot_subset hx)), mix_one]

variable {m : ℕ}

theorem action_sub (a : X → Mat m 10) (v w : Tensor) :
    action a (v-w) = action a v - action a w :=
  funext fun _ => mulVec_sub ..

theorem Agree.atSpot {a : X → Mat m 10} {b : ℤ → X → Mat m 10}
    (h : Agree a b) (k : ℤ) (v : Tensor) :
    spot k (action a v) = action (b k) (spot k v) := by
  funext x
  simp only [action, spot, look_apply, mulVec_smul]
  by_cases hz : spotIn (wrap x) = 0
  · simp [hz]
  rw [h k x (support_spotIn hz)]

theorem Agree.put {a : X → Mat m 10} {b : ℤ → X → Mat m 10}
    (h : Agree a b) (u : ℤ → Tensor) :
    putSpots (fun k => action (b k) (u k)) = action a (putSpots u) := by
  funext x
  simp only [action, putSpots, patchSum_apply, patch_apply, mulVec_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : spotOut (dy (-k) x) = 0
  · simp [hz]
  have hx := support_spotOut hz
  have e := ring_wrap (interior_subset (spot_subset hx))
  rw [h k _ (e.symm ▸ hx), e, dy_dy_neg]

theorem spot_dρ (i : Ix) (k : ℤ) {f : X → E} (hf : IsCd 1 f) :
    spot k (rpd i f) - dρ i (spot k f) =
      -(fun x => ρ x • look k (pd i spotIn) f x) := by
  funext x
  simp only [Pi.sub_apply, spot, look_apply, dρ, pd_look i mask_spotIn hf, Pi.add_apply,
    Pi.div_apply, smul_add, smul_smul, Pi.neg_apply]
  have e : ρ x * (spotIn (wrap x) / rad (wrap x)) = spotIn (wrap x) := by
    by_cases hz : spotIn (wrap x) = 0
    · simp [hz]
    have hx := support_spotIn hz
    have hr : ρ x = rad (wrap x) := by
      simp [ρ, wrapFun, torMask_one (interior_subset (spot_subset hx))]
    rw [hr, mul_div_cancel₀ _ (lt_of_lt_of_le (by norm_num) (mem_spotBand.mp hx).1).ne']
  rw [e]; abel

theorem put_dρ (i : Ix) {u : ℤ → X → E} (hu : ∀ k, ContDiff ℝ 1 (u k)) :
    rpd i (putSpots u) - putSpots (fun k => dρ i (u k)) = patchSum (rpd i spotOut) u := by
  unfold putSpots
  rw [rpd_patchSum i mask_spotOut hu, sub_eq_iff_eq_add, add_right_inj]
  funext x
  rw [patchSum_finsum mask_spotOut.mul_rad.annular, patchSum_finsum mask_spotOut.annular]
  refine finsum_congr fun k => ?_
  simp only [patch_apply, dρ, smul_smul, Pi.mul_apply]
  by_cases hz : spotOut (dy (-k) x) = 0
  · simp [hz]
  rw [ρ_band (support_spotOut hz)]

theorem ρ_cd : ContDiff ℝ ∞ ρ :=
  contDiff_infty.mpr fun k => ev_const.mp (ρ_posh.cd k)

theorem dρ_cd (i : Ix) {f : X → E} {n m : ℕ∞ω} (hf : ContDiff ℝ m f)
    (h : n+1 ≤ m) (hn : n ≤ ∞ := by simp) :
    ContDiff ℝ n (dρ i f) :=
  (ρ_cd.of_le hn).smul (hf.pd i h)

theorem dρ_sub (i : Ix) {f g : X → E} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    dρ i (f-g) = dρ i f - dρ i g :=
  funext fun _ => by rw [Pi.sub_apply, dρ, pd_sub (hf.differentiable one_ne_zero _)
    (hg.differentiable one_ne_zero _), smul_sub]; rfl

/-! ## Mismatch estimates -/

variable {t : ℝ} {v : Hy Tensor} {f : Hy (X → E)} {u : Hy (ℤ → X → E)} {A : Hy ℝ}

private theorem sob_high : SobProd 4 (|t|+3) t t := by
  left; exact ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t],
    le_rfl, by push_cast; linarith [abs_nonneg t]⟩

theorem Posh.bound (h : Posh f) (s : ℝ) : f ≲g[sharp, hTor s] 1 :=
  (tor_gbound_of_jnorm h.per (h.cd _) fun _ => (h.jet _ _).bound).tor_of_le (Nat.le_ceil s)

variable [Freq]

section
theorem loc_deriv [DilationAPI]
    (h : f ≲g[subpow, hLoc (t+1)] A) (hf : Ev (IsCd 1 f)) (i : Ix) :
    rpd i f ≲g[subpow, hLoc t] A := by
  simpa only [add_sub_cancel_right] using h.loc_rpd hf i

variable [FiniteDimensional ℝ E] [Later] [TorBoxAPI]

theorem Posh.bilin [FiniteDimensional ℝ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {g : Hy (X → F)} (h : Posh f) (k : g ≲g[subpow, hTor t] A)
    (L : E →L[ℝ] F →L[ℝ] G) :
    (fun x => L (f x) (g x)) ≲g[subpow, hTor t] A := by
  simpa only [one_mul] using ((h.bound _).mono sharp_le).tor_bilin k L sob_high

theorem tor_ρ (h : f ≲g[subpow, hTor t] A) :
    (fun x => ρ x • f x) ≲g[subpow, hTor t] A :=
  ρ_posh.bilin h (ContinuousLinearMap.lsmul ℝ ℝ)

theorem tor_dρ (h : f ≲g[subpow, hTor (t+1)] A) (hf : Ev (ContDiff ℝ 1 f)) (i : Ix) :
    dρ i f ≲g[subpow, hTor t] A :=
  tor_ρ (by simpa only [add_sub_cancel_right] using h.tor_pd hf i)

variable [DilationAPI]

theorem spot_lost (h : f ≲g[subpow, hLoc t] A) (hf : Ev (IsCd 1 f))
    (i : Ix) (k : Hy ℤ) :
    spot k (rpd i f) - dρ i (spot k f) ≲g[subpow, hTor t] A :=
  (vt.neg (tor_ρ (h.loc_look (mask_spotIn.pd i) k))).congr
    (hf.mono fun h => (spot_dρ i k h).symm)

theorem spot_lost₂ (h : f ≲g[subpow, hLoc (t+1)] A) (hf : Ev (IsCd 2 f))
    (i j : Ix) (k : Hy ℤ) :
    spot k (rpd i (rpd j f)) - dρ i (dρ j (spot k f)) ≲g[subpow, hTor t] A := by
  have hf₁ : Ev (IsCd 1 f) := hf.mono fun h => h.of_le (by decide)
  have hg : Ev (IsCd 1 (rpd j f)) := hf.mono fun h => h.rpd j le_rfl
  have hx : Ev (ContDiff ℝ 1 (spot k (rpd j f))) :=
    hg.mono fun h => h.contDiff_spot (by decide) k
  have hy : Ev (ContDiff ℝ 1 (dρ j (spot k f))) :=
    hf.mono fun h => dρ_cd j (h.contDiff_spot (by decide) k) le_rfl
  refine (vt.add (spot_lost (loc_deriv h hf₁ j) hg i k)
    (tor_dρ (spot_lost h hf₁ j k) ((hx.and hy).mono fun p => p.1.sub p.2) i)).congr
    ((hx.and hy).mono fun p => ?_)
  rw [dρ_sub i p.1 p.2, sub_add_sub_cancel]

omit [FiniteDimensional ℝ E] [Later] [TorBoxAPI] in
theorem put_lost (h : ∀ k : Hy ℤ, u k ≲g[subpow, hTor t] A)
    (hu : Ev (∀ k, ContDiff ℝ 1 (u k))) (i : Ix) :
    rpd i (putSpots u) - putSpots (fun k => dρ i (u k)) ≲g[subpow, hLoc t] A :=
  (loc_patchSum (mask_spotOut.rpd i) h).congr (hu.mono fun h => (put_dρ i h).symm)

theorem put_lost₂ (h : ∀ k : Hy ℤ, u k ≲g[subpow, hTor (t+1)] A)
    (hu : Ev (∀ k, ContDiff ℝ 2 (u k))) (i j : Ix) :
    rpd i (rpd j (putSpots u)) - putSpots (fun k => dρ i (dρ j (u k))) ≲g[subpow, hLoc t] A := by
  have hu₁ : Ev (∀ k, ContDiff ℝ 1 (u k)) := hu.mono fun h k => (h k).of_le (by decide)
  have hw : Ev (∀ k, ContDiff ℝ 1 (dρ j (u k))) := hu.mono fun h k => dρ_cd j (h k) le_rfl
  have hx : Ev (IsCd 1 (rpd j (putSpots u))) :=
    hu.mono fun h => (isCd_putSpots (by decide) h).rpd j le_rfl
  have hy := hw.mono (isCd_putSpots (by decide))
  refine (hLoc_evValid.add (loc_deriv (put_lost h hu₁ j)
    ((hx.and hy).mono fun p => p.1.sub p.2) i)
    (put_lost (fun k => tor_dρ (h k) (hu₁.mono fun h => h k) j) hw i)).congr ?_
  refine (hx.and hy).mono fun p => ?_
  rw [rpd_sub i p.1 p.2, sub_add_sub_cancel]

end

variable [Later] [TorBoxAPI]

theorem Posh.action {a : Hy (X → Mat m 10)}
    (ha : Posh a) (h : v ≲g[subpow, hTor t] A) :
    Dub.action a v ≲g[subpow, hTor t] A :=
  ha.bilin h mulVecB

variable [DilationAPI]

theorem loc_action {a : Hy (X → Mat m 10)}
    (ha : CNice sharp 1 1 a) (h : v ≲g[subpow, hLoc t] A) :
    action a v ≲g[subpow, hLoc t] A := by
  have high (s : ℝ) : a ≲g[subpow, hLoc s] 1 :=
    (((ha.cdGauge _).cd_loc).loc_of_le (Nat.le_ceil s)).mono sharp_le
  simpa only [one_mul] using! (high _).loc_bilin h mulVecB sob_high

/-- Lower orders in the spot decomposition. -/
def minor (d : Core) (v : Tensor) : Tensor :=
  action (matL d .val) v + ∑ j, action (matL d (.grad j)) (rpd j v)

omit [Freq] [Later] [TorBoxAPI] [DilationAPI] in
theorem lhs_split (d : Core) {v : Tensor} (hv : IsCd 2 v) :
    lhs d v = minor d v +
      ∑ i, ∑ j, action (matL d (.hess i j)) (rpd i (rpd j v)) := by
  rw [lhs_eq d hv, DiffSlot.sum_split]
  rfl

theorem loc_minor (hd : Background d)
    (h : v ≲g[subpow, hLoc (t+1)] A) (hv : Ev (IsCd 1 v)) :
    minor d v ≲g[subpow, hLoc t] A :=
  hLoc_evValid.add (loc_action (niceL hd _) (h.loc_of_le (by linarith)))
    (hLoc_evValid.sum fun j _ => loc_action (niceL hd _) (loc_deriv h hv j))

theorem mismatch (hd : Background d) (h : v ≲g[subpow, hLoc (t+1)] A)
    (hv : Ev (IsCd 2 v)) (k : Hy ℤ) :
    spot k (lhs d v) - model (frame d k) (spot k v) ≲g[subpow, hTor t] A := by
  have hm := loc_minor hd h (hv.mono fun h => h.of_le (by decide))
  refine (vt.add (hm.loc_spot k) (vt.sum (t := Finset.univ) fun i _ =>
    vt.sum (t := Finset.univ) fun j _ =>
    ((framed hd k).topL i j).action (spot_lost₂ h hv i j k))).congr (hv.mono fun h => ?_)
  simp only [lhs_split _ h, map_add, map_sum, (agreeL _ _ _).atSpot,
    model, action_sub, Finset.sum_sub_distrib, add_sub_assoc]

theorem mismatchH (hd : Background d) (h : v ≲g[subpow, hLoc t] A)
    (hv : Ev (IsCd 1 v)) (k : Hy ℤ) :
    spot k (harmonic d v) - ometer (frame d k) (spot k v) ≲g[subpow, hTor t] A := by
  refine (vt.sum (t := Finset.univ) fun i _ =>
    ((framed hd k).topH i).action (spot_lost h hv i k)).congr (.of_forall ?_)
  intro
  simp only [harmonic_eq, map_sum, (agreeH _ _).atSpot, ometer, action_sub, Finset.sum_sub_distrib]

omit [Freq] [Later] [TorBoxAPI] [DilationAPI] in
private theorem put_model (d : Core) (w : ℤ → Tensor) :
    putSpots (fun k => model (frame d k) (w k)) =
      ∑ i, ∑ j, action (matL d (.hess i j))
        (putSpots fun k => dρ i (dρ j (w k))) := by
  simp only [← (agreeL _ _ _).put, ← map_sum]
  apply congrArg putSpots
  funext k
  simp only [Finset.sum_apply, model]

theorem mismatch_put {w : Hy (ℤ → Tensor)} (hd : Background d)
    (h : ∀ k : Hy ℤ, w k ≲g[subpow, hTor (t+1)] A) (hw : Ev (∀ k, ContDiff ℝ 2 (w k))) :
    lhs d (putSpots w) - putSpots (fun k => model (frame d k) (w k)) ≲g[subpow, hLoc t] A := by
  have hv := hw.mono (isCd_putSpots (by decide))
  have hm := loc_minor hd (loc_put h) (hv.mono fun h => h.of_le (by decide))
  refine (hLoc_evValid.add hm (hLoc_evValid.sum (t := Finset.univ) fun i _ =>
    hLoc_evValid.sum (t := Finset.univ) fun j _ =>
    loc_action (niceL hd (.hess i j)) (put_lost₂ h hw i j))).congr (hv.mono fun h => ?_)
  simp only [lhs_split _ h, put_model, action_sub, Finset.sum_sub_distrib, add_sub_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Dub
