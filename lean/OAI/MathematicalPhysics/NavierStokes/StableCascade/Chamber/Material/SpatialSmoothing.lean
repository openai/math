module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialEstimates
public import OAI.Analysis.ODE.CompleteFlow.Basic
public import OAI.Analysis.IncompressibleFlow.Vorticity.TransportEstimates
import OAI.Analysis.Calculus.JointSpatial.Calculus
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Spatial smoothing

Short steps using a centered estimate, with growing jet radius;
continuity bootstrap. We gain the parabolic scale up to polynomial
losses, even in the presence of large transport.
-/

open OAI.Analysis Calculus.JetBounds Calculus.JointSpatial
open Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open HeatKernel IncompressibleFlow.Vorticity
open NormEstimates OAI.Analysis.ODE.CompleteFlow
open PotentialTheory.BiotSavart VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff

namespace StableCascade.Chamber.Material

open scoped FastNormed FastVector

local notation "Field" => ℝ → R3 → R3

/-! ## Budgets with continuous price -/

/-- A budgeting claim has a continuous price on `S`. -/
def Priced {X : Type*} [TopologicalSpace X] (S : Set X) (P : X → ℝ → Prop) : Prop :=
  ∃ c : X → ℝ, ContinuousOn c S ∧ ∀ x ∈ S, ∀ A, P x A ↔ c x ≤ A

namespace Priced

variable {X : Type*} [TopologicalSpace X] {S : Set X} {P Q : X → ℝ → Prop}

lemma congr (h : Priced S P) (he : ∀ x ∈ S, ∀ A, Q x A ↔ P x A) : Priced S Q :=
  let ⟨_, hc, hc'⟩ := h
  ⟨_, hc, fun x hx A => (he x hx A).trans (hc' x hx A)⟩

lemma per {d : ℕ} {f : X → V d → ℝ} {L : ℝ} (hL : 0 < L)
    (hp : ∀ x ∈ S, IsPer L (f x))
    (hc : ContinuousOn (Function.uncurry f) (S ×ˢ univ)) :
    Priced S (fun x A => ∀ y, f x y ≤ A) := by
  refine ⟨fun x => sSup (f x '' closure (perBox L)), continuousOn_iff_continuous_domRestrict.mpr
    ((isCompact_closure_perBox L).continuous_sSup (f := fun x : S => f x)
      (hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.property, trivial⟩))), ?_⟩
  intro x hx A
  have hy : Continuous (f x) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
  dsimp only
  rw [← (hp x hx).range_eq_image hL subset_closure,
    csSup_le_iff ((hp x hx).isCompact_range hL hy).bddAbove (range_nonempty _)]
  simp

lemma bootstrap {a b : ℝ} (hab : a ≤ b)
    {P : ℝ → ℝ → Prop} (h : Priced (Icc a b) P)
    {A : ℝ} (hi : P a A)
    (step : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, P s A) → ∃ C < A, P t C) :
    P b A := by
  obtain ⟨c, hc, hp⟩ := h
  apply (hp b (right_mem_Icc.mpr hab) A).mpr
  refine (bootstrap_uIcc (a := a) (b := b)
    (by rwa [uIcc_of_le hab]) ((hp a (left_mem_Icc.mpr hab) A).mp hi)
    ?_ b right_mem_uIcc).le
  rw [uIcc_of_le hab]
  intro t ht hh
  rw [uIcc_of_le ht.1] at hh
  obtain ⟨C, hC, ht'⟩ := step t ht (fun s hs => (hp s ⟨hs.1, hs.2.trans ht.2⟩ A).mpr (hh s hs))
  exact lt_of_le_of_lt ((hp t ht C).mp ht') hC

end Priced

lemma continuousOn_jet {T E F : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : T → E → F} {S : Set (T × E)}
    (hf : SpatialContDiffOn k f S) (σ : ℝ) {r : T × E → ℝ} (hr : ContinuousOn r S) :
    ContinuousOn (fun p => jetNorm k σ (r p) (f p.1) p.2) S :=
  continuousOn_finsetSum _ fun i hi =>
    (((continuousOn_const.sup hr).pow i).div_const _).mul
      (hf.cont i (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))).norm

lemma Priced.of_cx {T : Type*} [TopologicalSpace T]
    {K : ℕ} {w : T → R3 → R3} {L : ℝ} {I : Set T} {r : T → ℝ}
    (hw : CxPer K L w I) (hL : 0 < L) (hr : ContinuousOn r I) :
    Priced I (fun t A => JetBoundOn K 2 (r t) (w t) univ A) := by
  refine (Priced.per hL (fun t ht => IsPer.jetNorm (hw.per t ht) K 2 (r t))
    (continuousOn_jet hw.toSpatialContDiffOn 2 (hr.comp continuousOn_fst (fun _ h => h.1)))).congr ?_
  intro t ht A
  exact ⟨fun h x => (h x trivial).le, fun h x _ => ⟨hw.smooth ⟨ht, trivial⟩, h x⟩⟩

/-! ## A centered parabolic jet estimate

Apply the Duhamel formula centered at 0, with initial data of constant
jet cost, forcing jet cost allowed linear growth.
Estimate the gradient jet at 0 at terminal time. -/

namespace Centered

open scoped FastVorticity

/-- Two Gaussian moments. -/
def Moments (B : ℝ) : Prop :=
  ∀ i : Fin 3, ∀ t : ℝ, 0 < t →
    let g := partialDeriv i (gaussianKernel t)
    (∫ y, ‖g y‖) ≤ B * (√t)⁻¹ ∧
    Integrable (fun y => ‖y‖ * ‖g y‖) ∧ ∫ y, ‖y‖ * ‖g y‖ ≤ B

lemma eventually_moments : ∀ᶠ B in atTop, Moments B := by
  unfold Moments
  rw [eventually_all]
  intro i
  obtain ⟨C, _, hc⟩ := integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := ℝ) [i] (le_refl 0) 1
  obtain ⟨D, _, hd⟩ := integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := ℝ) [i] zero_le_one 1
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop D] with B hC hD t ht
  have hs : t ∈ heatSector 1 := by simp [heatSector, ht.le, abs_of_pos ht]
  obtain ⟨-, b0⟩ := hc ht hs
  obtain ⟨i1, b1⟩ := hd ht hs
  simp at b0 i1 b1
  rw [neg_div, Chamber.rpow_neg_half ht.le] at b0
  exact ⟨b0.trans (mul_le_mul_of_nonneg_right hC (by positivity)), i1, b1.trans hD⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {k : ℕ} {r A B D ν a b : ℝ}

open KernelOperators in
private lemma grad_prop (hm : Moments B) (hν : 0 < ν) (hab : a < b) {f : BUC (k+1) R3 E}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hw : ∀ x, JetBoundAt k 2 r (⇑f) x (A + D*‖x‖)) :
    JetBoundAt k 2 r (⇑(BUC.fderivCLM ℝ (Chamber.prop (fun _ => ν) (k+1) (k+1) b a f))) 0
      (3*A*B*(√ν)⁻¹ * (b-a)^(-(1/2:ℝ)) + 3*D*B) := by
  rw [BUC.coe_fderivCLM, (Chamber.visc_real hν).diffusive.coe_prop hab.le le_rfl,
    Chamber.elapsed, intervalIntegral.integral_const, smul_eq_mul]
  let t := (b-a)*ν
  have ht : 0 < t := mul_pos (sub_pos.mpr hab) hν
  suffices ∀ i, JetBoundAt k 2 r (partialDeriv i (heat t f)) 0 (A * (B*(√t)⁻¹) + D*B) by
    apply (JetBoundAt.d_of_partialDeriv this).weaken
    unfold t
    rw [Real.sqrt_mul (sub_nonneg.mpr hab.le), mul_inv, Chamber.rpow_neg_half (sub_nonneg.mpr hab.le)]
    push_cast
    exact le_of_eq (by ring)
  intro i
  let φ := partialDeriv i (gaussianKernel t)
  have hl : MemLp φ 1 volume := ((solution_gaussianKernel _).solution_diff [i]).memLp ht le_rfl
  let u := f.order (Nat.le_succ k)
  change JetBoundAt k 2 r (partialDeriv i (heat t u)) _ _
  rw [← convBUC_partialDeriv i ht u, convBUC_apply hl]
  have ig := memLp_one_iff_integrable.mp hl
  have hi : Integrable (fun y => φ y • u.shift (-y)) :=
    integrable_action (U := fun y => BUC.shiftLI ℝ (-y)) (shift_meas ℝ) ig u
  obtain ⟨b0, i1, b1⟩ := hm i t ht
  let iA := ig.norm.const_mul A
  let iD := i1.const_mul D
  refine ((BUC.integralJetAt hi 0).bound (iA.add iD) ?_).weaken ?_
  · refine Eventually.of_forall fun y => ((hw (-y+0)).shift.const_smul (φ y)).weaken ?_
    change _ ≤ A*‖φ y‖ + D*(‖y‖*‖φ y‖)
    rw [add_zero, norm_neg]; exact le_of_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add iA iD, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left b0 hA) (mul_le_mul_of_nonneg_left b1 hD)

/-- Centered gradient jet bound by the Duhamel formula in BUC. -/
lemma grad_terminal (hm : Moments B) (hν : 0 < ν)
    (hab : a < b) {L} (hL : 0 < L) {w F : ℝ → R3 → E}
    (hw : CxPer ∞ L w (Icc a b)) (hf : CxPer ∞ L F (Icc a b))
    (he : HasDtR w (fun t x => ν • coordLaplacian (w t) x + F t x) (Icc a b))
    {S : ℝ} (hi : JetBoundOn k 2 r (w a) univ S)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hsource : ∀ t ∈ Icc a b, ∀ x, JetBoundAt k 2 r (F t) x (A + D*‖x‖)) :
    JetBoundAt k 2 r (fderiv ℝ (w b)) 0
      (3*S*B*(√ν)⁻¹ * (√(b-a))⁻¹ +
        (6*A*B*(√ν)⁻¹ * √(b-a) + (b-a)*(3*D*B))) := by
  have hd := ((Chamber.visc_real hν).classical_iff hL
    ((hf.of_le (by per_order)).cxRPer hL isCompact_Icc)
    (hw.of_le (by per_order))).mp he
  obtain ⟨u, _, hu⟩ := (hw.of_le (nat_le_infty (k+1))).exists_buc hL
  obtain ⟨f, hc, hg⟩ := (hf.of_le (nat_le_infty (k+1))).exists_buc hL
  have hch := HistOn.of_continuousOn hc isCompact_Icc
  rw [← hu b (right_mem_Icc.mpr hab.le),
    ← BUC.coe_fderivCLM (𝕜 := ℝ),
    (hd.congr hg hu).buc (Chamber.visc_real hν).diffusive hab.le (.inl rfl) hch, map_add]
  have split (x y : BUC k R3 (R3 →L[ℝ] E)) : ⇑(x+y) = fun p => x p + y p := rfl
  rw [split]
  apply JetBoundAt.add
  · have ici (x) : JetBoundAt k 2 r (⇑(u a)) x (S + 0*‖x‖) := by
      rw [hu a (left_mem_Icc.mpr hab.le), zero_mul, add_zero]
      exact hi x trivial
    simpa only [Chamber.rpow_neg_half (sub_nonneg.mpr hab.le), zero_mul, mul_zero, add_zero] using
      grad_prop hm hν hab (hi 0 trivial).nonneg le_rfl ici
  rw [Chamber.response, intervalIntegral.integral_of_le hab.le]
  have int := ((Chamber.visc_real hν).diffusive.integrable_prop hab.le (.inl rfl) hch).1
  rw [← (BUC.fderivCLM ℝ).integral_comp_comm int]
  have hi := Volterra.majorant_integrable (by norm_num : (-1:ℝ) < -(1/2))
    (3*A*B*(√ν)⁻¹) a b b
  have hj : IntervalIntegrable (fun _ => 3*D*B) volume a b := intervalIntegrable_const
  refine ((BUC.integralJetAt ((BUC.fderivCLM ℝ).integrable_comp int) 0).bound
    (hi.add hj).1 ?_).weaken ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine grad_prop hm hν ht.2 hA hD ?_
    rw [hg t (Ioo_subset_Icc_self ht)]
    exact hsource t (Ioo_subset_Icc_self ht)
  · rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_add hi hj,
      Volterra.integral_majorant (by norm_num), Volterra.cost, intervalIntegral.integral_const,
      smul_eq_mul, Real.sqrt_eq_rpow (b-a), show -(1/2:ℝ) + 1 = 1/2 by norm_num]
    exact le_of_eq (by ring)

end Centered

/-! ## Centering on a trajectory -/

section

variable {I : Set ℝ} {L ν : ℝ} {v w : Field}

lemma period_VC (h : CxPer ∞ L v I) (hL : 0 < L)
    (hI : I.OrdConnected) : CompleteVelocity ∞ v I := by
  apply CompleteVelocity.of_bound (by simp) le_rfl hI h.toSpatialContDiffOn
  intro s t hs ht
  obtain ⟨C, hC⟩ := (((h.of_le (nat_le_infty 0)).mono (hI.uIcc_subset hs ht)).cxRPer
    hL isCompact_uIcc).exists_jetOn hL
  exact ⟨C, fun r hr y => (hC r hr y trivial).norm_le⟩

namespace Centered

private def source (v w : R3 → R3) (p x : R3) : R3 :=
  -lieTwo (fun y => v y - v p) w x

variable {P : ℝ → R3}

private lemma cx_shift (hw : CxPer ∞ L w I)
    (hP : ContinuousOn P I) :
    CxPer ∞ L (fun t y => w t (P t+y)) I where
  toSpatialContDiffOn := hw.toSpatialContDiffOn.comp
    ((cxOn_param (hP.comp continuousOn_fst (fun _ h => h.1))).add cxOn_id)
    (fun _ h => ⟨h.1, trivial⟩)
  per t ht i y := by
    dsimp
    rw [← add_assoc]
    exact hw.per t ht i _

private lemma cx_source (hL : 0 < L) (hv : CxPer ∞ L v I)
    (hw : CxPer ∞ L w I) (hP : ContinuousOn P I) :
    CxPer ∞ L (fun t => source (v t) (w t) (P t)) I := by
  have hc : ContinuousOn (fun t => v t (P t)) I :=
    hv.continuousOn.comp (continuousOn_id.prodMk hP) (fun _ ht => ⟨ht, trivial⟩)
  exact ((hv.sub (.of_time hc)).bil hw hL .lieTwo (by per_order) (by per_order)).neg

private lemma centered (hw : CxPer ∞ L w I)
    (he : VorticityEquation (fun _ => ν) v 0 w I)
    (hP : ∀ t ∈ I, HasDerivWithinAt P (v t (P t)) I t) :
    HasDtR (fun t y => w t (P t+y))
      (fun t y => ν • coordLaplacian (fun z => w t (P t+z)) y +
        source (v t) (w t) (P t) (P t+y)) I := by
  intro y
  have hc : ContinuousOn (fun t => P t+y) I :=
    fun t ht => ((hP t ht).add_const y).continuousWithinAt
  refine ⟨hw.continuousOn.comp (continuousOn_id.prodMk hc)
    (fun _ ht => ⟨ht, trivial⟩), fun t ht => ?_⟩
  convert (hw.toSpatialContDiffOn.of_le (by simp)).chain ht univ_mem
    (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (((hP t ht).add_const y).mono inter_subset_left)
    ((he (P t+y)).deriv t ht) using 1
  dsimp
  rw [coordLaplacian_comp_add_left]
  simp only [source, lieTwo, lieBracket, advect_eq_fderiv,
    coordDivergence, partialDeriv, fderiv_sub_const, map_sub]
  abel

end Centered
end

/-! ## Spatial bootstrap -/

/-- Fixed thresholds throughout the material argument. -/
structure Large (B : ℝ) : Prop where
  moments : Centered.Moments B
  big : 16 ≤ B
  shell : shellC 3 ≤ B
  near : newtonC ≤ B
  far : 64*newtonC^2 ≤ B

lemma eventually_large : ∀ᶠ B in atTop, Large B := by
  filter_upwards [Centered.eventually_moments, eventually_ge_atTop (16:ℝ),
    eventually_ge_atTop (shellC 3), eventually_ge_atTop newtonC,
    eventually_ge_atTop (64*newtonC^2)] with _ hm a b c d
  exact ⟨hm, a, b, c, d⟩

open Centered

namespace Setup

variable {K : ℕ} {B L ν T s a : ℝ} {I : Set ℝ} {H v w : Field}
  (h : Setup K B L ν T s a I H v w)

include h

lemma two : 2 ≤ B :=
  le_trans (by exact_mod_cast h.order) h.order_le

lemma mem_past : s ∈ Icc (s-T) s :=
  right_mem_Icc.mpr (sub_le_self _ h.past.le)

lemma mem : s ∈ I := h.sub h.mem_past

lemma rx_pos : 0 < rx B ν T := by
  unfold rx; pay [h.two, h.visc, h.past]

lemma rx_le : rx B ν T ≤ (B^128)⁻¹ := by
  unfold rx; pay [h.two, h.visc, h.past, h.visc_le]

lemma rx_eq : ν / rx B ν T ^ 2 = B^256 / T := by
  unfold rx; pay [h.two, h.visc, h.past]

lemma log_rx : Real.log (L / rx B ν T) ≤ 129*B := by
  calc
    _ ≤ Real.log ((L/(ν*T))*B^128) := Real.log_le_log (div_pos h.pos h.rx_pos) (by
      unfold rx; pay [h.two, h.visc, h.past, h.visc_le, h.pos])
    _ ≤ _ := by
      have hB : 0 < B := by linarith [h.two]
      rw [Real.log_mul (div_pos h.pos (mul_pos h.visc h.past)).ne' (by positivity),
        Real.log_pow]
      norm_num
      linarith [h.log, Real.log_le_sub_one_of_pos hB]

variable [KernelTheory] {t r : ℝ}

private lemma lip (ht : t ∈ Icc (s-T) s) (x y : R3) :
    ‖v t x - v t y‖ ≤ B*‖x-y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.1.diff (h.sub ht) z)
    (fun z _ => h.grad t ht z) trivial trivial

/-- Velocity oscillation jets without any log loss (important at
the arbitrarily tiny initial radii). Use the low Lipschitz bound
and recovery from localized curl. -/
private lemma oscillations (hb : Large B) (ht : t ∈ Icc (s-T) s)
    (hr : 0 < r) (hs : r ≤ B⁻¹)
    (hw : JetBoundOn K 2 r (w t) univ (4*B))
    (x c : R3) :
    JetBoundAt K 2 r (fun y => v t y - c) x (B^12*r + ‖v t x-c‖) := by
  have hk : 1 ≤ K := le_trans (by decide) h.order
  have hj := h.space t ht
  let u y := (v t y - v t x) - (H t y - H t x)
  have hu : u = fun y => biotSavart L (w t) y - biotSavart L (w t) x := by
    unfold u
    rw [h.velocity t (h.sub ht)]
    funext y
    simp only [Pi.add_apply, selfVel]
    abel
  have hm (y) (hy : y ∈ Metric.closedBall x (B*r)) : ‖u y‖ ≤ B^4*r := by
    apply ((norm_sub_le ..).trans (add_le_add (h.lip ht y x)
      (hj.norm_sub_le (hr.trans_le hs) hk convex_univ trivial trivial))).trans
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    pay [hb.big, hr, hy]
  have j := jetAt_centered_biotSavart (le_trans (by norm_num) hb.big) hb.near hb.shell hr h.pos hk
    hw hu hm
  have k := hj x trivial
  have b := (k.sub (.const (H t x))).tighten hr hs
  rw [sub_self, norm_zero, zero_add] at b
  refine (((j.add b).weaken (B := B^12*r) (by pay [k.norm_le, hr, hb.big])).add
    (.const (v t x-c))).congr (.of_forall fun y => by dsimp only [u]; abel)

/-- End of a short Duhamel step at fixed radius. -/
private lemma improves (hb : Large B) {l : ℝ} (hlt : l < t)
    (hsub : Icc l t ⊆ Icc (s-T) s)
    (hshort : t-l ≤ (B^64)⁻¹)
    (hr : 0 < r) (hs : r ≤ B⁻¹)
    (hscale : r ≤ √(ν*(t-l))/B^64)
    (hj : ∀ τ ∈ Icc l t, JetBoundOn K 2 r (w τ) univ (4*B)) :
    JetBoundOn K 2 r (w t) univ (B + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := h.order; omega : K ≠ 0)
  intro x _
  have hB : 0 < B := by linarith [hb.big]
  have hin := hsub.trans h.sub
  let P (τ) := flow v t τ x
  have hv := h.smooth.1.cx
  have ht := right_mem_Icc.mpr hlt.le
  have hp (τ) (hτ : τ ∈ I) : HasDerivWithinAt P (v τ (P τ)) I τ :=
    (period_VC hv h.pos h.interval).flow_deriv (hin ht) hτ x
  have hc : ContinuousOn P I := fun τ hτ => (hp τ hτ).continuousWithinAt
  have hu := cx_shift h.cx hc
  -- Centered velocity cheap locally; allow linear growth away.
  have src τ (hτ : τ ∈ Icc l t) y :
      JetBoundAt k 2 r (fun z => source (v τ) (w τ) (P τ) (P τ+z)) y
        (B^24 + B^24/r * ‖y‖) := by
    have vel := h.oscillations hb (hsub hτ) hr hs (hj τ hτ) (P τ+y) (v τ (P τ))
    refine ((vel.lieTwo (hj τ hτ _ trivial) hr).neg.shift).weaken ?_
    have lip := h.lip (hsub hτ) (P τ+y) (P τ)
    rw [add_sub_cancel_left] at lip
    have hk : (k:ℝ)+1 ≤ B := by exact_mod_cast h.order_le
    norm_num [pdCost]
    pay [hb.big, hr, lip, hk, Nat.cast_nonneg (α := ℝ) k]
  have hi := (hj l (left_mem_Icc.mpr hlt.le)).order (Nat.le_succ _)
  have hz := grad_terminal hb.moments h.visc hlt h.pos (hu.mono hin)
    ((cx_shift (cx_source h.pos hv h.cx hc) hc).mono hin)
    ((centered h.cx h.eqn hp).mono hin)
    (hi.shift (P l)) (by positivity) (by positivity) src
  have h0 := (hz.of_fderiv ((hu.smooth ⟨hin ht, trivial⟩).of_le (by per_order))).le
  rw [max_eq_right hr.le, jetNorm_shift, show P t = x by simp [P, flow_self], add_zero] at h0
  refine ⟨(h.cx.smooth ⟨hin ht, trivial⟩).of_le (by per_order), h0.trans ?_⟩
  apply add_le_add (h.vort t (hsub ht) x)
  pay [hb.big, h.visc, sub_pos.mpr hlt, hr, hshort, hscale]

omit h [KernelTheory] in
/-- Over a tiny final fraction the radius barely grows. -/
private lemma expand (hB : 16 ≤ B) (hk : (K:ℝ) ≤ B) (hν : 0 < ν) {i : ℝ} (hit : i < t)
    {τ} (ht : t-(t-i)/B^64 ≤ τ) {f : R3 → R3}
    (hf : JetBoundOn K 2 (rx B ν (τ-i)) f univ (2*B)) :
    JetBoundOn K 2 (rx B ν (t-i)) f univ (4*B) := by
  let u := 1 - (B^64)⁻¹
  have hlo : 0 < u := sub_pos.mpr (by pay [hB])
  have hhi : u ≤ 1 := sub_le_self _ (by pay [hB])
  have hp : 1/2 ≤ u^K := by
    have hh := one_add_mul_le_pow (a := -(B^64)⁻¹) (by unfold u at hlo; linarith) K
    have : (K:ℝ)*(B^64)⁻¹ ≤ 1/2 := by pay [hB, hk, Nat.cast_nonneg (α := ℝ) K]
    exact le_trans (by linarith) hh
  have hh : (t-i)*u ≤ τ-i := by unfold u; rw [div_eq_mul_inv] at ht; linarith
  refine ((hf.scale (one_le_inv₀ hlo |>.mpr hhi)).shrink ?_).weaken ?_
  · unfold rx
    pay [hh, hlo, hhi, sub_pos.mpr hit, hν, hB]
  · rw [inv_pow]; pay [hp, hB]

/-- Continuity bootstrap with the radius growing as the square root of
elapsed time. In the bootstrap step only use a tiny fraction of time
(restart at l), applying the centered estimate at *fixed* radius. -/
private lemma terminal (hb : Large B) : JetBoundOn K 2 (rx B ν T) (w s) univ (2*B) := by
  let i := s-T
  have his : i ≤ s := h.mem_past.1
  have hw := (h.cx.mono h.sub).of_le (nat_le_infty K)
  have ha := left_mem_Icc.mpr his
  have hi : JetBoundOn K 2 (rx B ν (i-i)) (w i) univ B :=
    fun x _ => ⟨hw.smooth ⟨ha, trivial⟩, by simpa [rx] using h.vort i ha x⟩
  have hB : B < 2*B := by pay [hb.big]
  rw [← show s-i = T from sub_sub_cancel _ _]
  apply (Priced.of_cx hw h.pos (r := fun t => rx B ν (t-i))
    (by unfold rx; fun_prop)).bootstrap his (hi.weaken hB.le)
  intro t ht hj
  rcases ht.1.eq_or_lt with heq | hit
  · subst t
    exact ⟨B, hB, hi⟩
  let l := t-(t-i)/B^64
  have step : t-l = (t-i)/B^64 := sub_sub_cancel _ _
  have hti := sub_pos.mpr hit
  have hu : t-i ≤ T := by unfold i; linarith [ht.2]
  have hlt : l < t := sub_pos.mp (by rw [step]; pay [hb.big, hti])
  have hil : i ≤ l := by
    have : (t-i)/B^64 ≤ t-i := by pay [hb.big, hti]
    linarith
  refine ⟨B+1, by linarith [hb.big], h.improves hb hlt (Icc_subset_Icc hil ht.2)
    ?_ ?_ ?_ ?_ (fun τ hτ => expand hb.big h.order_le h.visc hit hτ.1
      (hj τ ⟨hil.trans hτ.1, hτ.2⟩))⟩
  · rw [step]; pay [hb.big, hti, hu, h.past_le]
  · unfold rx; pay [hb.big, hti, h.visc]
  · unfold rx; pay [hb.big, hti, h.visc, hu, h.visc_le]
  · rw [step]; unfold rx; pay [hb.big, hti, h.visc]

/-- Spatial smoothing to initialize the material bootstrap. -/
lemma initial (hb : Large B) :
    JetBoundOn K 2 (rx B ν T) (w s) univ (2*B) ∧
    JetBoundOn K 2 (rx B ν T) (selfVel L w s) univ (3*B) ∧
    JetBoundOn K 2 (rx B ν T) (v s) univ (B^2) := by
  have hs : rx B ν T ≤ B⁻¹ := by pay [hb.big, h.rx_pos, h.rx_le]
  have hw := h.terminal hb
  have hv : JetBoundOn K 2 (rx B ν T) (v s) univ (2*B) := by
    intro x _
    have hj := h.oscillations hb h.mem_past h.rx_pos hs (hw.weaken (by pay [hb.big])) x 0
    simp only [sub_zero] at hj
    exact hj.weaken (by pay [hb.big, h.rx_pos, h.rx_le, h.vel x])
  refine ⟨hw, ?_, hv.weaken (by pay [hb.big])⟩
  rw [show selfVel L w s = fun x => v s x - H s x by
    rw [h.velocity s h.mem]; funext; exact (add_sub_cancel_left ..).symm]
  exact (hv.sub ((h.space s h.mem_past).shrink hs)).weaken (by linarith)

end Setup

end StableCascade.Chamber.Material

end

end OAI.MathematicalPhysics.NavierStokes
