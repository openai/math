module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Tame
public import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicDuhamel
public import OAI.Analysis.Calculus.JetBounds.Interpolation
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
public import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Tame transport estimate

* The nonlinearity at C^{k-1} is tame given sup bounds
  (linear cost in high norms of order k).
* Duhamel to C^{k, 0.9} gains a small factor ~ δ^{.05}
  if restarting δ time before target.
* Thus a bound ~ δ^{-k} for the high norms closes easily, if
  charging the free term only at C^{k−1} (~ δ^{1-k} by interpolation).
* Descend by induction from very short scales where the bound is free.

For the velocity feedback bound, we show that the high norm of the
Biot--Savart velocity is controlled by its sup and the vorticity high norm.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set Filter _root_.MeasureTheory
open scoped Real NormEstimates.FastNormed FastVector

namespace Vorticity

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Commutation with derivatives through order k comes for free with a BUC integral;
lets us use e.g. pointwise jet or Hölder estimates on the integrand. -/
theorem BUC.integralJetAt [CompleteSpace F] [FiniteDimensional ℝ E]
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {f : P → BUC k E F} (hi : Integrable f μ) (x : E) :
    IntegralJetAt k μ (fun p => ⇑(f p)) ⇑(∫ p, f p ∂μ) x := by
  rw [show ⇑(∫ p, f p ∂μ) = fun x => ∫ p, f p x ∂μ from
    funext fun x => ((BUC.evalCLM ℝ x).integral_comp_comm hi).symm]
  exact SmoothIntegrand.integralJetAt (smoothIntegrand_of_jetNorm_fd isOpen_univ one_pos hi.norm
    (.of_forall fun p => (f p).jetOn)
    (fun x _ => (BUC.evalCLM ℝ x).continuous.comp_aestronglyMeasurable
      hi.aestronglyMeasurable)) (mem_univ _)

private lemma holder_from_jets {f : E → F} {R t A : ℝ} (hR : 2 ≤ R) (hk : k+1 ≤ R)
    (ht : 0 < t) (hA : 0 ≤ A)
    (h : JetBoundOn k 1 1 f univ (R^2/√t*A))
    (h' : JetBoundOn (k+1) 1 1 f univ (R^5/t*A)) :
    HolderJetOn k (9/10) 1 f univ (R^6*A*t^(-19/20:ℝ)) := by
  apply (h'.holder_between h convex_univ one_pos ⟨by norm_num, by norm_num⟩).weaken
  pay [hR, hk, ht, hA, (by positivity : 0 ≤ (k:ℝ)+1)]

end

namespace Chamber.Tame

open scoped FastVorticity

variable {𝕜 : Type} {d i : ℕ} {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

variable (𝕜 d E) in
structure Large (i : ℕ) (R : ℝ) : Prop where
  big : 4 ≤ R
  order : (i+1:ℕ) + 1 ≤ R
  two : 2^(i+1) ≤ R
  cost : interpCost 1 ^ (i+1) ≤ R
  low : ∃ C, PropBounds 𝕜 d E i C ∧ C ≤ R
  high : ∃ C, PropBounds 𝕜 d E (i+1) C ∧ C ≤ R

section Heat

variable [CompleteSpace E]
variable {ν : ℝ → 𝕜} {R a b : ℝ}

variable (𝕜 d E) in
lemma eventually_large (i : ℕ) : ∀ᶠ R in atTop, Large 𝕜 d E i R := by
  obtain ⟨C, hC⟩ := exists_propBounds 𝕜 d E i
  obtain ⟨C', hC'⟩ := exists_propBounds 𝕜 d E (i+1)
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop _,
    eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop C, eventually_ge_atTop C']
    with R h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, ⟨_, hC, h5⟩, _, hC', h6⟩

omit [CompleteSpace E] in
private lemma gain (hc : ∃ C, PropBounds 𝕜 d E i C ∧ C ≤ R)
    (hab : a < b) (hd : b-a ≤ 1) (h : Diffusive ν (Icc a b))
    (hl : Lower ν (Icc a b) R) (f : BUC i (V d) E) :
    ‖prop ν i (i+1) b a f‖ ≤ R^2/√(b-a)*‖f‖ := by
  obtain ⟨C, hc, hle⟩ := hc
  apply ((prop (d := d) (E := E) ν i (i+1) b a).le_opNorm f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (hc.gain h hab (.inr rfl) hl le_rfl hd).trans
  pay [hc.one_le, hle, sub_pos.mpr hab]

lemma Large.holder (hb : Large 𝕜 d E i R)
    (hab : a < b) (hd : b-a ≤ 1) (h : Diffusive ν (Icc a b))
    (hl : Lower ν (Icc a b) R) (f : BUC i (V d) E) :
    HolderJetOn (i+1) (9/10) 1 (prop ν i (i+1) b a f) univ
      (R^6*‖f‖*(b-a)^(-19/20:ℝ)) := by
  have hp := sub_pos.mpr hab
  apply holder_from_jets (le_trans (by norm_num) hb.big) hb.order hp (norm_nonneg _)
    (BUC.norm_le_iff.mp (gain hb.low hab hd h hl f))
  let s := (a+b)/2
  have has : a < s := by unfold s; linarith
  have hsb : s < b := by unfold s; linarith
  have hv := h.restrict has.le (le_refl b)
  rw [← h.prop_comp_lt has hsb.le, hv.coe_prop_lt hsb,
    ← hv.coe_prop_lt hsb (i+1+1)]
  have h₁ := gain hb.low has (by linarith) (h.restrict le_rfl hsb.le)
    (hl.mono (Icc_subset_Icc_right hsb.le)) f
  apply BUC.norm_le_iff.mp
  apply (gain hb.high hsb (by linarith) hv
    (hl.mono (Icc_subset_Icc_left has.le)) _).trans
  apply (mul_le_mul_of_nonneg_left h₁ (by pay [hb.big, sub_pos.mpr hsb])).trans
  rw [show b-s=(b-a)/2 by unfold s; ring, show s-a=(b-a)/2 by unfold s; ring]
  pay [hb.big, hp]

lemma Large.holder_response (hb : Large 𝕜 d E i R)
    (hab : a ≤ b) (hd : b-a ≤ 1) (h : Diffusive ν (Icc a b))
    (hl : Lower ν (Icc a b) R)
    {S : ℝ → BUC i (V d) E} {A : ℝ} (hS : HistOn S (Icc a b))
    (hs : ∀ t ∈ Icc a b, ‖S t‖ ≤ A) :
    HolderJetOn (i+1) (9/10) 1 (response ν (i+1) S a b) univ
      (20*(R^6*A)*(b-a)^(1/20:ℝ)) := by
  have hp : (-1:ℝ) < -19/20 := by norm_num
  have eq := Volterra.integral_majorant hp (R^6*A) a b
  rw [Volterra.cost, show (-19/20:ℝ)+1=1/20 by norm_num] at eq
  have eq' : 20*(R^6*A)*(b-a)^(1/20:ℝ) = ∫ t in a..b, R^6*A*(b-t)^(-19/20:ℝ) := by
    rw [eq]; ring
  rw [response, eq', intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine HolderJetOn.integral
    (fun x _ => BUC.integralJetAt (h.integrable_prop hab (.inr rfl) hS).1 x)
    (Volterra.majorant_integrable hp _ _ _ _).1 ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply (hb.holder ht.2 ((sub_le_sub_left ht.1.le b).trans hd)
    (h.restrict ht.1.le le_rfl) (hl.mono (Icc_subset_Icc_left ht.1.le)) (S t)).weaken
  have htp := sub_pos.mpr ht.2
  pay [hb.big, htp, hs t ⟨ht.1.le, ht.2.le⟩]

end Heat

omit [NormedSpace 𝕜 E] in
private lemma interp {k : ℕ} {R δ A : ℝ} {f : V d → E}
    (hc : interpCost 1 ^ k ≤ R)
    (hδ : 0 < δ) (hd : δ ≤ 1)
    (hf : JetBoundOn k 1 1 f univ A) (hs : ∀ x, ‖f x‖ ≤ δ^k*A) :
    JetBoundOn k 1 δ f univ (R*(δ^k*A)) := by
  intro x _
  obtain h := (hf.subset (subset_univ (Metric.closedBall x _))).interp_scale
    one_pos (fun y _ => hs y) hδ hd le_rfl
  rw [mul_one] at h
  exact h.weaken (mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans (hs x)))

section Local

variable {ν : ℝ → 𝕜} {R a b A δ : ℝ}

lemma Large.restart (hb : Large 𝕜 d E i R)
    (hδ : 0 < δ) (hd : δ ≤ 1)
    (f : BUC (i+1) (V d) E) (hf : ‖f‖ ≤ A) (hs : ∀ x, ‖f x‖ ≤ δ^(i+1)*A) :
    ‖f.order (Nat.le_succ i)‖ ≤ R*δ*A := by
  have h := interp hb.cost hδ hd (BUC.norm_le_iff.mp hf) hs
  obtain h' := (h.order (Nat.le_succ i)).scale (one_le_inv₀ hδ |>.mpr hd)
  rw [inv_mul_cancel₀ hδ.ne'] at h'
  apply BUC.norm_le_iff.mpr
  apply h'.weaken
  rw [inv_pow, pow_succ]
  pay [hb.big, hδ, pow_pos hδ i, (norm_nonneg _).trans hf]

variable [CompleteSpace E]

/-- Local absorption lemma. Also handles through-data case with shorter restart. -/
lemma Large.improve (hb : Large 𝕜 d E i R)
    {u : ℝ → BUC (i+1) (V d) E} {S : ℝ → BUC i (V d) E}
    (he : Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b))
    (hv : Diffusive ν (Icc a b)) (hl : Lower ν (Icc a b) R) (hS : HistOn S (Icc a b))
    (hab : a ≤ b) (hd : b-a ≤ δ) (hδ : 0 < δ) (hsmall : δ ≤ (R^2048)⁻¹)
    (hs : ∀ t ∈ Icc a b, ‖S t‖ ≤ R^50*A)
    (h0 : ‖u a‖ ≤ A) (hsup : ∀ x, ‖u a x‖ ≤ δ^(i+1)*A)
    (hinit : b-a < δ → ‖u a‖ ≤ A/R^5) :
    ‖u b‖ ≤ A/R^2 ∧
    (b-a = δ → HolderJetOn (i+1) (9/10) 1 (u b) univ (A/R^2)) := by
  have h1 : δ ≤ 1 := by pay [hb.big, hδ, hsmall]
  have hA := (norm_nonneg _).trans h0
  have hresp := (hb.holder_response hab (hd.trans h1) hv hl hS hs).weaken
    (B := A/R^4) (by pay [hb.big, hδ, hsmall, sub_nonneg.mpr hab, hd, hA])
  have hadd : A/R^4 + A/R^4 ≤ A/R^2 := by pay [hb.big, hA]
  rw [he.buc hv hab (.inr rfl) hS]
  rcases hd.eq_or_lt with heq|hlt
  · have hp : a < b := sub_pos.mp (heq.symm ▸ hδ)
    have hu := hb.restart hδ h1 (u a) h0 hsup
    have hx := hb.holder hp (hd.trans h1) hv hl ((u a).order (Nat.le_succ i))
    rw [hv.coe_prop_lt hp] at hx
    have hm : HolderJetOn (i+1) (9/10) 1 (prop ν (i+1) (i+1) b a (u a)) univ (A/R^4) := by
      rw [hv.coe_prop_lt hp]
      apply hx.weaken
      rw [heq]
      pay [hb.big, hA, hδ, hsmall, hu]
    have hout := (hm.add hresp).weaken hadd
    exact ⟨BUC.norm_le_iff.mpr hout.jetOn, fun _ => hout⟩
  · obtain ⟨C, hC, hCR⟩ := hb.low
    refine ⟨?_, fun heq => (hlt.ne heq).elim⟩
    apply (norm_add_le ..).trans
    refine le_trans (add_le_add ?_ (BUC.norm_le_iff.mpr hresp.jetOn)) hadd
    apply ((prop (d := d) (E := E) ν _ _ b a).le_opNorm (u a)).trans
    pay [hb.big, hA, hC.flat hv hab (i+1), hCR, hinit hlt]

end Local

variable {ν : ℝ → 𝕜} {R D a b : ℝ} {u : ℝ → BUC (i+1) (V d) E} {S : ℝ → BUC i (V d) E}

/-- Hypotheses about a Duhamel solution with tame forcing. -/
structure Controlled (ν : ℝ → 𝕜) (u : ℝ → BUC (i+1) (V d) E) (S : ℝ → BUC i (V d) E)
    (a b R D : ℝ) : Prop where
  cost : Large 𝕜 d E i R
  base : 1 ≤ D
  eqn : Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b)
  visc : Visc ν (Icc a b)
  lower : Lower ν (Icc a b) R
  hist : HistOn S (Icc a b)
  cont : ContinuousOn u (Icc a b)
  sup : ∀ t ∈ Icc a b, ∀ x, ‖u t x‖ ≤ R^4
  src : ∀ t ∈ Icc a b, ‖S t‖ ≤ R^40 * (D + ‖u t‖)

section Step

/-- Iterate from large frequencies where P is free. -/
private lemma descend {N : ℝ} (hn : 0 < N) (P Q : ℝ → Prop)
    (base : ∀ᶠ n in atTop, P n)
    (step : ∀ n ≥ N, P (2*n) → P n ∧ Q n) :
    P N ∧ Q N := by
  have back n (hh : N ≤ n) (k : ℕ) (hp : P (2^k*n)) : P n := by
    induction k generalizing n with
    | zero => simpa using hp
    | succ k ih =>
      rw [pow_succ, mul_assoc] at hp
      exact (step n hh (ih (2*n) (by linarith) hp)).1
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
    (by positivity : 0 < 2*N)).eventually base).exists
  exact step N le_rfl (back _ (by linarith) k hk)

variable [CompleteSpace E] {t : ℝ}

/-- Descend on inverse restart length N. -/
private lemma Controlled.step (h : Controlled ν u S a b R D)
    {N : ℝ} (hn : R^2048 ≤ N)
    (ih : ∀ s ∈ Icc a b, (2*(2*N)⁻¹ ≤ s-a ∨ ‖u a‖ ≤ D) →
      ‖u s‖ ≤ R^4*(2*N)^(i+1)*D)
    (ht : t ∈ Icc a b) (hi : 2*N⁻¹ ≤ t-a ∨ ‖u a‖ ≤ D) :
    ‖u t‖ ≤ R^4*N^(i+1)*D ∧
    (2*N⁻¹ ≤ t-a → HolderJetOn (i+1) (9/10) 1 (u t) univ (R^4*N^(i+1)*D)) := by
  have hR := h.cost.big
  have hD := h.base
  have hn1 : 1 ≤ N := by pay [hn, hR]
  have hn0 : 0 < N⁻¹ := by pay [hn1]
  have hp : 1 ≤ N^(i+1) := one_le_pow₀ hn1
  let c := max a (t-N⁻¹)
  have hct : c ≤ t := max_le ht.1 (sub_le_self _ hn0.le)
  have sub := Icc_subset_Icc (le_max_left a (t-N⁻¹)) ht.2
  have hcd : t-c ≤ N⁻¹ := sub_le_comm.mp (le_max_right ..)
  have full (hl : 2*N⁻¹ ≤ t-a) : t-c=N⁻¹ := by
    unfold c; rw [max_eq_right (by linarith), sub_sub_cancel]
  let A := R^5*N^(i+1)*D
  have hu (s) (hs : s ∈ Icc c t) : ‖u s‖ ≤ A := by
    apply (ih s (sub hs) (hi.imp_left (by rw [mul_inv, ← mul_assoc]; intro; linarith [hs.1]))).trans
    unfold A; rw [mul_pow]; pay [hp, h.cost.two, hR, hD, show (0:ℝ)<2^(i+1) by positivity]
  have hi' (hd : t-c < N⁻¹) : ‖u c‖ ≤ A / R^5 := by
    have hc : c = a := (max_choice ..).resolve_right (by change c ≠ _; intro; linarith)
    rw [hc]
    apply (hi.resolve_left fun h => hd.ne (full h)).trans
    unfold A; pay [hp, hD, hR]
  have hs (s) (hs : s ∈ Icc c t) : ‖S s‖ ≤ R^50 * A := by
    apply (h.src s (sub hs)).trans
    have := hu s hs
    unfold A at *; pay [this, hR, hD, hp]
  have hv (x) : ‖u c x‖ ≤ N⁻¹^(i+1) * A := by
    apply (h.sup c (sub (left_mem_Icc.mpr hct)) x).trans
    unfold A; rw [inv_pow]; pay [hp, hD, hR]
  obtain ⟨ho, hh⟩ := h.cost.improve (h.eqn.mono sub) (h.visc.diffusive.mono sub)
    (h.lower.mono sub) (h.hist.mono sub) hct hcd hn0 (by pay [hR, hn]) hs
    (hu c (left_mem_Icc.mpr hct)) hv hi'
  have he : A / R^2 ≤ R^4*N^(i+1)*D := by unfold A; pay [hR, hD, hp]
  exact ⟨ho.trans he, fun hl => (hh (full hl)).weaken he⟩

lemma Controlled.bounds (h : Controlled ν u S a b R D) :
    (∀ t ∈ Icc a b, (2*(R^2048)⁻¹ ≤ t-a ∨ ‖u a‖ ≤ D) →
      ‖u t‖ ≤ R^4*(R^2048)^(i+1)*D) ∧
    ∀ t ∈ Icc a b, 2*(R^2048)⁻¹ ≤ t-a →
      HolderJetOn (i+1) (9/10) 1 (u t) univ (R^4*(R^2048)^(i+1)*D) := by
  have hr := h.cost.big
  refine descend (by pay [hr])
    (fun n => ∀ t ∈ Icc a b, (2*n⁻¹ ≤ t-a ∨ ‖u a‖ ≤ D) →
      ‖u t‖ ≤ R^4*n^(i+1)*D)
    (fun n => ∀ t ∈ Icc a b, 2*n⁻¹ ≤ t-a →
      HolderJetOn (i+1) (9/10) 1 (u t) univ (R^4*n^(i+1)*D)) ?_ ?_
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
    filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 1] with n hn hn' t ht _
    exact (hB t ht).trans ((hn.trans (le_self_pow₀ hn' (by omega : i+1 ≠ 0))).trans
      (by pay [hr, h.base, one_le_pow₀ hn' (n := i+1)]))
  · exact fun _ hn ih => ⟨fun _ ht hv => (h.step hn ih ht hv).1,
      fun _ ht hv => (h.step hn ih ht (.inl hv)).2 hv⟩

end Step

section Source

variable {B : (V d → V d 𝕜) → (V d → E) → V d → E}
  {Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E}

/-- The tame product estimate. Pick a common interpolation scale for both factors. -/
lemma Large.nonlinearity (hb : Large 𝕜 d E i R)
    (hB : IsTrAdv B Z) (hZ : ‖Z‖ ≤ R) (hd : d ≤ R) {W : ℝ} (hW : R^4 ≤ W)
    {v : V d → V d 𝕜} {f : V d → E}
    (hv : JetBoundOn (i+1) 1 1 v univ W) (hf : JetBoundOn (i+1) 1 1 f univ W)
    (sv : ∀ x, ‖v x‖ ≤ R^4) (sf : ∀ x, ‖f x‖ ≤ R^4) :
    JetBoundOn i 1 1 (B v f) univ (R^10*W) := by
  have hR := hb.big
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨δ, he, heq⟩ := intermediate_value_Ioc (f := fun x : ℝ => x^(i+1)*W)
    zero_le_one (by fun_prop) (show R^4 ∈ _ from
      ⟨by simpa using pow_pos hr 4, by simpa using hW⟩)
  dsimp only at heq
  rw [← heq] at sv sf
  have hj := (interp hb.cost he.1 he.2 hv sv).trAdv hB
    (interp hb.cost he.1 he.2 hf sf) he.1
  rw [heq] at hj
  have hs := hj.scale ((one_le_inv₀ he.1).mpr he.2)
  rw [inv_mul_cancel₀ he.1.ne'] at hs
  apply hs.weaken
  rw [inv_pow, pdCost, max_self, Real.rpow_one]
  rw [pow_succ] at heq
  have hi : (i:ℝ)+1 ≤ R := by
    simpa using le_trans (le_add_of_nonneg_right zero_le_one) hb.order
  pay [he.1, pow_pos he.1 i, hR, hW, hZ, hd, hi, heq]

lemma Large.src_bound (hb : Large 𝕜 d E i R)
    (hB : IsTrAdv B Z) (hZ : ‖Z‖ ≤ R) (hd : d ≤ R) (hD : 1 ≤ D)
    {L : ℝ} (hL : 0 < L)
    {v : V d → V d 𝕜} {f g : V d → E}
    (hv : SpatiallyPeriodic (i+1:ℕ) L v)
      (hf : SpatiallyPeriodic (i+1:ℕ) L f) (hg : SpatiallyPeriodic i L g)
    (sv : ∀ x, ‖v x‖ ≤ R^4) (sf : ∀ x, ‖f x‖ ≤ R^4)
    (feed : bcNorm (i+1) v ≤ R^20*(D+bcNorm (i+1) f)) (bg : bcNorm i g ≤ D) :
    bcNorm i (-B v f + g) ≤ R^40*(D+bcNorm (i+1) f) := by
  have hR := hb.big
  have h0 : 0 ≤ bcNorm (i+1) f := jetSupNorm_nonneg ..
  have hj := hb.nonlinearity hB hZ hd (by pay [hR, hD, h0]) ((hv.jetOn hL).weaken feed)
    ((hf.jetOn hL).weaken (by pay [hR, hD, h0])) sv sf
  apply ((hj.neg.add ((hg.jetOn hL).weaken bg)).sup_le univ_nonempty).trans
  pay [hR, hD, h0]

end Source

private lemma finish (i : ℕ) (hr : 4 ≤ R) (hd : 1 ≤ D) :
    let M := R^4*(R^2048)^(i+1)*D
    let N := R^(10000*(i+1+1))*D
    M ≤ N ∧ R^20*(D+M) ≤ N := by
  have h1 : 1 ≤ R := le_trans (by norm_num) hr
  have hp : 1 ≤ (R^2048)^(i+1) := one_le_pow₀ (one_le_pow₀ h1)
  have hh : R^25*((R^2048)^(i+1)*D) ≤ R^(10000*(i+1+1))*D := by
    rw [← mul_assoc, ← pow_mul, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (zero_le_one.trans hd)
  constructor
  · exact le_trans (by pay [hp, hr, hd]) hh
  · exact le_trans (by pay [hp, hr, hd]) hh

theorem eventually_tameTr [CompleteSpace E]
    {B : (R3 → V 3 𝕜) → (R3 → E) → R3 → E} (hB : IsTransport B)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ R in atTop, TameTr B k R := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨Z, hZ⟩ := hB
  have hB : IsTransport B := ⟨_, hZ⟩
  filter_upwards [eventually_large 𝕜 3 E i, eventually_ge_atTop ‖Z‖] with R hb hz
  have hr : 1 ≤ R := le_trans (by norm_num) hb.big
  constructor
  intro D L a b ν v F f hD hL hn hnl hv hF hf hf2 he sv sf bF feed
  have hg := forcing_cxRPer hB hL hv hF (hf.cxRPer hL isCompact_Icc)
  have hc : Controlled ν (fun t => toBUC (i+1) (f t))
      (fun t => toBUC i (forcing B v F f t)) a b R D := by
    refine ⟨hb, hD, ?_, hn, lower_of_inv hr hnl, (hg.brcOn_toBUC hL).histOn measurableSet_Icc,
      hf.continuousOn_toBUC hL, ?_, ?_⟩
    · have hd := (hn.trEq_iff_duhamel hB hL (hv.of_le (by simp))
        (hF.of_le (by simp)) hf2).mp he
      exact hd.congr (fun t ht => hg.coe_toBUC hL t ht) (fun t ht => hf.coe_toBUC hL t ht)
    · intro t ht
      rw [hf.coe_toBUC hL t ht]
      exact sf t ht
    · intro t ht
      rw [(hg.slice t ht).norm_toBUC hL, (hf.slice t ht).norm_toBUC hL]
      exact hb.src_bound hZ hz (le_trans (by norm_num) hb.big) hD hL (hv.slice t ht)
        (hf.slice t ht) (hF.slice t ht) (sv t ht) (sf t ht) (feed t ht) (bF t ht)
  obtain ⟨h1, h2⟩ := finish i hb.big hD
  have vel (t) (ht : t ∈ Icc a b) (hf : bcNorm (i+1) (f t) ≤ R^4*(R^2048)^(i+1)*D) :=
    (feed t ht).trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) (by pay [hr])).trans h2)
  constructor
  · intro t ht hd
    have hh := hc.bounds.2 t ht ((by pay [hb.big] : 2*(R^2048)⁻¹ ≤ (R^2)⁻¹).trans hd)
    rw [hf.coe_toBUC hL t ht] at hh
    exact ⟨hh.weaken h1, vel t ht (hh.jetOn.sup_le univ_nonempty)⟩
  · intro hi t ht
    have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
    have hh := hc.bounds.1 t ht (.inr (((hf.slice a ha).norm_toBUC hL).le.trans hi))
    rw [(hf.slice t ht).norm_toBUC hL] at hh
    exact ⟨hh.trans h1, vel t ht hh⟩

end Chamber.Tame

/-! ## Static feedback -/
open Metric
open scoped ContDiff

variable [KernelTheory] {𝕜 : Type} [RCLike 𝕜] {u w : R3 → V 3 𝕜} {L r R A M : ℝ} {k : ℕ}

/-- Localization identity. Even if the input vorticity is not solenoidal,
it is effectively the curl up to a smooth term and a gradient. -/
lemma localize_biotSavart (hw : ContDiff ℝ 1 w) (hL : 0 < L) (hr : 0 < r)
    {c} (hu : u = fun y => biotSavart L w y - c) :
    u = biotSavart r (w - newtonErrorOp L w) + newtonErrorOp r u := by
  have hc : ContDiff ℝ 1 u := hu ▸ (contDiff_biotSavart (k := 1) hw (.inl hL)).sub contDiff_const
  have hd : coordDivergence u = 0 := by
    rw [← coordDivergence_biotSavart hw (.inl hL), hu, coordDivergence_op.eq]
    funext x; simp only [diffOp, partialDeriv, fderiv_sub_const]
  have hv : curl u = curl (biotSavart L w) := by
    rw [hu, curl_op.eq]; funext x; simp only [diffOp, partialDeriv, fderiv_sub_const]
  have hp : ContDiff ℝ 1 (newtonianPotential L (coordDivergence w)) :=
    contDiff_newtonianPotential (k := 0) (contDiff_coordDivergence hw le_rfl) (.inl hL)
  rw [curl_biotSavart hw (.inl hL), add_sub_right_comm] at hv
  have hh := biotSavart_curl_pos hc hd hr
  rw [hv, biotSavart_add (hw.continuous.sub (smooth_newtonErrorOp hw.continuous L).continuous)
    (contDiff_grad hp (k := 0) le_rfl).continuous (.inl hr),
      biotSavart_grad hp (.inl hr), add_zero] at hh
  exact sub_eq_iff_eq_add.mp hh.symm

/-- Oscillation-to-jet bound for the Biot--Savart law at any cutoff L,
independent of L. Local around x as regards velocity; needs global
vorticity control. Use with R sufficiently large (absolute threshold). -/
lemma jetAt_centered_biotSavart (hR : 4 ≤ R) (hN : newtonC ≤ R) (hS : shellC 3 ≤ R)
    (hr : 0 < r) (hL : 0 < L) (hk : 1 ≤ k) (hw : JetBoundOn k 2 r w univ A)
    {c x} (hu : u = fun y => biotSavart L w y - c)
    (hm : ∀ y ∈ closedBall x (R*r), ‖u y‖ ≤ M) :
    JetBoundAt k 2 r u x (R^6*r*A + R^2*M) := by
  have h : 0 < R*r := by pay [hR, hr]
  have hx := hm x (mem_closedBall_self h.le)
  have hM := (norm_nonneg _).trans hx
  have hA := hw.nonneg univ_nonempty
  rcases le_total L (R*r) with hl|hl
  · have j := JetBoundOn.biotSavart hw hL x trivial
    have hc := (norm_sub_le (biotSavart L w x) (u x)).trans (add_le_add j.norm_le hx)
    rw [hu, sub_sub_cancel] at hc
    rw [hu]
    exact (j.sub (JetBoundAt.const c)).weaken (by
      pay [hR, hN, hS, hr, hL, hM, hA, newtonC_pos, shellC_pos (d := 3), hc, hl])
  · have hc := hw.contDiff
    have he : JetBoundOn k 2 r (newtonErrorOp L w) univ (newtonC*A) :=
      fun y _ => (newtonErrorOp_jetNorm hc.continuous hL y k
        (fun z _ => (hw z trivial).norm_le)).shrink (by pay [hl, hR, hr, hN, newtonC_pos])
    have hj := JetBoundOn.biotSavart (hw.sub he) h x trivial
    have hc' := hc.of_le (show 1 ≤ (k:ℕ∞ω) by exact_mod_cast hk)
    have hv : Continuous u := hu ▸
      (contDiff_biotSavart (k := 1) hc' (.inl hL)).continuous.sub continuous_const
    rw [localize_biotSavart hc' hL h hu]
    refine (hj.add ((newtonErrorOp_jetNorm hv h x k
      (fun z hz => hm z (closedBall_subset_closedBall (by linarith) hz))).shrink
      (by pay [hr, hR, hN, newtonC_pos]))).weaken ?_
    pay [hR, hN, hS, hr, hM, hA, newtonC_pos, shellC_pos (d := 3)]

theorem Chamber.eventually_tameStatic (𝕜 : Type) [RCLike 𝕜] (hk : 1 ≤ k) :
    ∀ᶠ R in atTop, TameStatic 𝕜 k R := by
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop newtonC,
    eventually_ge_atTop (shellC 3), eventually_ge_atTop (shellC 3 * newtonC),
    eventually_ge_atTop (((k:ℝ)+1)^k)] with R hR hN hS hSN hp
  constructor
  · intro D L v H u hD hL he hH hu hb hv
    apply JetBoundOn.sup_le _ univ_nonempty
    intro x hx
    have j := (hH.jetOn hL).weaken hb
    have w := hu.jetOn hL
    have hm y : ‖biotSavart L u y‖ ≤ R^4 + D := by
      rw [show biotSavart L u y = v y - H y by rw [he]; exact (add_sub_cancel_left ..).symm]
      exact (norm_sub_le ..).trans (add_le_add (hv y) (j y trivial).norm_le)
    have hj := jetAt_centered_biotSavart hR hN hS one_pos hL hk
      (w.mono le_rfl (by norm_num) le_rfl) (c := 0) (x := x)
      (funext (fun _ => (sub_zero _).symm)) (fun y _ => hm y)
    have hs := (hj.orderChange (τ := 1) zero_le_one (by norm_num)).scale
      (show 1 ≤ (k:ℝ)+1 by simp)
    rw [Real.rpow_one, mul_one_div_cancel (by positivity)] at hs
    rw [he]
    refine ((j x hx).add hs).weaken ?_
    pay [w.nonneg univ_nonempty, hD, hR, hp, show 0 < ((k:ℝ)+1)^k by positivity]
  · intro L H u hL hLR hH hu x
    apply (norm_add_le ..).trans
    apply (add_le_add (hH x) (norm_biotSavart_local hL (fun y _ => hu y))).trans
    pay [hR, hSN, hL, hLR, newtonC_pos, shellC_pos (d := 3)]

end Vorticity

namespace Vorticity.Chamber

theorem tameTheory [KernelTheory] : TameTheory where
  static 𝕜 _ _ hk := eventually_tameStatic 𝕜 hk
  tr hB _ hk := Tame.eventually_tameTr hB hk

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
