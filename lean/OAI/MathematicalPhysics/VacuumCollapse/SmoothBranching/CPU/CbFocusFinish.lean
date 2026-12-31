module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocusMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Local packet analysis, proofs of higher rules

Packet version of the frequency tests of Cb3.1.
Ending with `makeFocusTheory`. Uses the Jet and
Fourier calculus.

## Outline

1. Products of mask and local symbol, phase symbols.
2. Finite-order decay and rapid decay off-band.
3. Synthesis by truncation (arbitrary cutoff, then sharp cutoff).
4. Everywhere smooth masks.
5. Differentiating.
6. Recovering symbol estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

noncomputable section
section

open Ultra Param
open scoped ContDiff FastInstances

namespace FocusEst
open SmoothBranching.Extensions
open scoped RealArith Ultra.Grow

variable [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E : Type} [NormedAddCommGroup E]
variable {p q a b : Hy ℝ} {x k : Hy (V n)} {χ : Hy (V n → ℂ)}

/-! ## Mask times symbol -/

lemma center {y : Hy (V n)} (h : WFMask p x χ) (e : Mic p x y) :
    WFMask p y χ :=
  ⟨h.1, fun z hz ↦ e.symm.trans (h.2 z hz)⟩

lemma mul_supp (h : WFMask p x χ) (f : Hy (V n → ℂ)) :
    MicSupp p x (fun y ↦ χ y * f y) :=
  fun y hy ↦ h.2 y (hy.mono left_ne_zero_of_mul)

lemma mul_jet [Fact Scale.Ok] {f : Hy (V n → ℂ)} {j : Hy ℕ}
    (h : WFMask p x χ) (sj : Std YY j) (hq : Ev (p ≤ q))
    (hf : ∀ y : Hy (V n), Mic p x y → Jet j q b f y)
    (y : Hy (V n)) :
    Jet j q b (fun z ↦ χ z * f z) y := by
  by_cases hy : Mic p x y
  · simpa only [zero_add] using ((h.1 y j sj).mono_p hq).mul (hf y hy) sj
  · exact Jet.zero.congr ((mul_supp h f).zero_nhds hy)

lemma mul_mask [Fact Scale.Ok] {f : Hy (V n → ℂ)}
    (h : WFMask p x χ)
    (hf : ∀ y : Hy (V n), Mic p x y → Typed p 0 f y) :
    WFMask p x (fun y ↦ χ y * f y) :=
  ⟨fun y _ sj ↦ mul_jet h sj (.of_forall le_rfl) (fun z hz ↦ hf z hz _ sj) y, mul_supp h f⟩

open Micro (cis)

lemma typed_wave [Fact Scale.Ok] (hk : ‖k‖ ≲[sub] hh ^ (-p)) (y : Hy (V n)) :
    Typed p 0 (fun z ↦ cis (k ⬝ᵥ z)) y := by
  apply Typed.cis
  simp only [← dotProduct_sub]
  let B : V n →L[ℝ] V n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ dotProductBilin ℝ ℝ)
  exact ((Typed.const hk).bilinear B Typed.id_sub).congr_cost (.of_forall (neg_add_cancel _))

lemma shift [NormedSpace 𝕜 E]
    {l : Hy (V n)} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok)
    (e : ‖l - k‖ ≲[sub] hh ^ (-p)) :
    FoundK 𝕜 p f x l a := by
  have := ok.fact
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  refine ⟨m, hm, _, mul_mask hχ (fun y _ ↦ typed_wave e y), ?_⟩
  simp only [← probe_mul, probe_cis_mul, sub_sub_cancel]
  exact v

/-! ## Decay -/

open Micro (brk ft)
open Metric

lemma jet_cd {g : Hy (V n → ℂ)} {j : Hy ℕ}
    (h : ∀ y : Hy (V n), Jet j q b g y) :
    Ev (ContDiff ℝ j g) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun y ↦ (h y).cd

lemma ft_cost {f : Hy (V n → ℂ)} {j : Hy ℕ} {r : Hy ℝ}
    (ok : Scale.Ok) (hq : Ev (0 ≤ q)) (sj : Std YY j)
    (hf : ∀ y : Hy (V n), Jet j q b f y)
    (hr : Ev (0 ≤ r)) (cr : r ≲[sub] hh ^ p)
    (hs : Ev (tsupport f ⊆ closedBall x r)) (k : Hy (V n)) :
    ‖ft f k‖ * brk k ^ j ≲[sub] hh ^ (b + n * p - j * q) := by
  have := ok.fact
  let A : Hy ℝ := hh ^ (b - j * q)
  have unif (w : Hy (List (Fin n) × V n)) (hw : Ev (w.1.length ≤ j)) :
      ‖pds w.1 f w.2‖ ≲[sub] A := by
    refine ((hf w.2).val_pds hw).trans (ok.rpow_le ?_)
    filter_upwards [hw, hq] with _ e h
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) h) _
  obtain ⟨C, hC, _, v⟩ := sub.uniform (fun w : List (Fin n) × V n => w.1.length ≤ j)
    (fun w => ‖pds w.1 f w.2‖) (fun _ => A) unif
  have le : Ev (‖ft f k‖ * brk k ^ j ≤ (1 + (n : ℝ)) ^ j * (C * |A|) * (2*r) ^ n) := by
    filter_upwards [hr, jet_cd hf, hs, v] with _ hr cf hs v
    simpa only [one_smul, Fintype.card_fin] using Micro.norm_ft_decay
      (B := C * |A|) one_pos hr cf hs (fun l hl y => by simpa using v (l, y) hl) k
  refine (Budget.Bound.of_le (.of_forall (mul_nonneg (norm_nonneg _)
    (pow_nonneg (Micro.brk_pos _).le _))) le).trans ?_
  have h₁ : (1 + (n : ℝ)) ^ j ≲[sub] 1 := by
    simpa only [mul_zero, Real.rpow_zero] using pow_cost
      (show 1 + (n : ℝ) ≲[sub] hh ^ (0 : ℝ) by simp; exact .const _) ok sj
  have h₂ : (2*r) ^ n ≲[sub] hh ^ ((n : ℝ) * p) :=
    pow_cost ((Budget.Bound.const 2).mul_left cr) ok (.const _)
  unfold A
  ugrow [ok.pos, h₁, h₂, show C ≲[sub] 1 from sub.bound_one.mpr hC]

section

variable [NormedSpace 𝕜 E] [NormedSpace ℝ E] {f : Hy (V n → E)}

lemma found_cost {j : Hy ℕ}
    (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok) (hp : Ev (0 ≤ p))
    (sj : Std YY j)
    (hf : ∀ y : Hy (V n), Mic p x y → Jet j q b f y) :
    hh ^ a * brk k ^ j ≲[sub] hh ^ (b + n * p - j * max p q) := by
  have := ok.fact
  obtain ⟨m, hm, h⟩ := foundK_iff.mp h
  let g : Hy (V n → ℂ) := fun y ↦ m (f y)
  have jg (y : Hy (V n)) (hy : Mic p x y) : Jet j (max p q) b g y :=
    ((hf y hy).focus_project hm).mono_p (.of_forall (le_max_right ..))
  have cg : MicCont p g x :=
    fun y hy ↦ (jg y hy).cd.mono fun e ↦ e.continuousAt
  obtain ⟨χ, hχ, v⟩ := (found_iff_ft cg).mp h
  obtain ⟨r, hr, _, cr, s⟩ := (mul_supp hχ g).tsupport.radius
  exact (v.mul .rfl).trans (ft_cost ok (hp.mono (le_max_of_le_left ·)) sj
    (mul_jet hχ sj (.of_forall (le_max_left ..)) jg) hr cr s k)

lemma decay {j : Hy ℕ} {w : Hy ℝ}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (sb : Std YY b) (sj : Std YY j)
    (hf : ∀ y : Hy (V n), Mic p x y → Jet j q b f y)
    (sw : Std YY w) (hk : hh ^ (-w) ≲[sub] ‖k‖ + 1) :
    Ev (b + n * p + j * (w - max p q) ≤ a) := by
  have lo : hh ^ (-w) ≲[sub] brk k :=
    hk.trans ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Micro.norm_le_brk _))).add (.of_le (.of_forall zero_le_one)
      (.of_forall (Micro.one_le_brk _))))
  apply (ok.rpow_le_rpow sa (by ustd [sb, sp, sj, sw, sq])).mp
  simp only [mul_sub]
  have g := pow_gain lo ok sj
  simp only [mul_neg] at g
  ugrow [ok.pos, found_cost h ok hp sj hf, g]

lemma freq_bound (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hf : MicTyped p q f x) :
    ‖k‖ ≲[sub] hh ^ (-(max p q)) := by
  obtain ⟨b, sb, hf⟩ := hf
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (Micro.norm_le_brk _))).trans ?_
  by_contra e
  have w : hh ^ a * brk k ^ (0 : ℕ) ≺[powb] 1 :=
    rapid (a := b + n * p) ok (by ustd [sb, sp]) (by ustd [sp, sq])
      (fun _ sj ↦ found_cost h ok hp sj (fun y hy ↦ hf y hy _ sj)) e (.const _)
  simp only [pow_zero, mul_one] at w
  exact w (ok.powb_rpow sa).2

end

/-! ## Synthesis -/

open Micro (freq osc)

omit [Scale] in
lemma invert {f : V n → ℂ} {x y : V n}
    (cf : Continuous f) (hs : Function.support f ⊆ closedBall x (1/4))
    (hy : ‖y - x‖ ≤ 1/3)
    (h : Summable fun j ↦ ft f (freq j) * osc j y) :
    f y = ∑' j, ft f (freq j) * osc j y := by
  have h' : Summable fun j ↦ ft f (freq j) := by
    rw [← summable_norm_iff] at h ⊢
    simpa only [norm_mul, Micro.norm_osc, mul_one] using h
  have hc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hy' : dist y x < 1 - 1/4 := by rw [dist_eq_norm]; exact hy.trans_lt (by norm_num)
  calc
    f y = Micro.periodSum f y := (Micro.periodSum_eq_ball hs hy').symm
    _ = _ := by
      rw [← Micro.synth_ft_period hc cf h', Micro.synth_eq h']
      exact tsum_congr fun _ ↦ mul_comm ..

omit [Scale] in
lemma weight_sum :
    Summable fun j : Micro.Λ n ↦ (brk (freq j) ^ (n + 1))⁻¹ := by
  have h : -(↑(n+1 : ℕ) : ℝ) < -(n : ℝ) := neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  refine (Micro.summable_sob h).congr fun j ↦ ?_
  change brk (freq j) ^ _ = _
  rw [Real.rpow_neg (Micro.brk_pos _).le, Real.rpow_natCast]

section

variable {f : Hy (V n → ℂ)}

lemma expand (ok : Scale.Ok) (sq : Std YY q) (hq : Ev (0 ≤ q)) (sb : Std YY b)
    (hf : ∀ z : Hy (V n), Typed q b f z)
    (hsupp : Ev (Function.support f ⊆ closedBall x (1 / 4)))
    {s : Hy (Finset (Micro.Λ n))}
    (hs : ∀ j : Hy (Micro.Λ n), ‖freq j‖ ≲[sub] hh ^ (-q) → Ev (j ∈ s))
    {y : Hy (V n)} (hy : Ev (‖y - x‖ ≤ 1 / 3)) :
    ‖f y - ∑ j ∈ s, ft f (freq j) * osc j y‖ ≺[powb] 1 := by
  have off (j : Hy (Micro.Λ n)) (hj : Ev (j ∉ s)) :
      ‖ft f (freq j) * osc j y‖ * brk (freq j) ^ (n+1) ≺[powb] 1 := by
    simp only [norm_mul, Micro.norm_osc, mul_one]
    refine rapid ok sb sq (fun i si => ?_) (fun e ↦ ev_not.mp hj (hs j ?_)) (.const _)
    · simpa only [mul_zero, add_zero] using
        ft_cost (p := 0) (r := 1/4) ok hq si (fun z ↦ hf z i si)
          (.of_forall (by norm_num)) (by simp; exact .const _)
          (hsupp.mono fun v ↦ closure_minimal v isClosed_closedBall) (freq j)
    · exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall (Micro.norm_le_brk _))).trans e
  obtain ⟨hsum, tiny⟩ := tail_tiny (f := fun j ↦ ft f (freq j) * osc j y) ok
    (fun _ ↦ pow_pos (Micro.brk_pos _) _) weight_sum off
  refine fun h ↦ tiny (h.trans ?_)
  refine .of_ev_eq ?_
  filter_upwards [jet_cd (fun z ↦ hf z 0 (.const _)), hsupp, hy, hsum] with _ cf hs hy h
  exact congrArg (fun z ↦ ‖z - _‖) (invert cf.continuous hs hy h)

lemma synth (h : WFMask p x χ)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (hf : MicTyped p q f x)
    {s : Hy (Finset (Micro.Λ n))}
    (hs : ∀ j : Hy (Micro.Λ n), ‖freq j‖ ≲[sub] hh ^ (-(max p q)) → Ev (j ∈ s))
    {y : Hy (V n)} (hy : Ev (‖y - x‖ ≤ 1 / 3)) :
    ‖χ y * f y - ∑ j ∈ s, probe χ (freq j) f * osc j y‖ ≺[powb] 1 := by
  have := ok.fact
  let g : Hy (V n → ℂ) := fun z ↦ χ z * f z
  have e : Ev (∀ k, probe χ k f = ft g k) :=
    ev_forall.mpr fun k ↦ h.probe_eq_ft hf.cont k
  obtain ⟨b, sb, hf⟩ := hf
  have jg (z : Hy (V n)) : Typed (max p q) b g z :=
    fun _ sj ↦ mul_jet h sj (.of_forall (le_max_left ..))
      (fun w hw ↦ (hf w hw _ sj).mono_p (.of_forall (le_max_right ..))) z
  have supp : Ev (Function.support g ⊆ closedBall x (1/4)) :=
    ((mul_supp h f).support.ball (show (0 : ℝ) < 1/4 by norm_num)).mono fun v ↦
      v.trans ball_subset_closedBall
  have t := expand ok (by ustd [sp, sq]) (hp.mono (le_max_of_le_left ·)) sb jg supp hs hy
  refine fun v ↦ t (v.trans (.of_ev_eq (e.mono fun e ↦ ?_)))
  simp only [e]
  rfl

end

lemma kit : Kit where
  synthesis_sharp {n p q x χ f} h ok sp hp sq hf := by
    obtain ⟨r, hr, cr, v⟩ := sharp_radius (fun y => ‖y - x‖ ≤ 1/3)
      (fun r y => ‖χ y * f y - ∑ j ∈ Micro.freqBall n r, probe χ (freq j) f * osc j y‖)
      (a := -max p q) ok (by ustd [sp, sq]) (by
        intro r hr cr y hy
        apply synth h ok sp hp sq hf _ hy
        intro j hj
        simp only [Micro.mem_freqBall]
        ugrow [cr, hr, hj])
    refine ⟨Micro.freqBall n r, ?_, ?_, v⟩
    · have hr' : Ev (1 ≤ r) := by
        filter_upwards [hr, ok.pos, ok.lt_one, hp] with _ hr h₀ h₁ hp
        refine le_trans ?_ hr
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge h₀ h₁.le
          (neg_nonpos.mpr (le_max_of_le_left (c := q) hp))
      simp only [← mul_neg]
      exact (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
        (hr'.mono Micro.card_freqBall_le')).trans
          (pow_cost ((Budget.Bound.const _).mul_left cr) ok (.const _))
    · intro j hj
      exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (hj.mono Micro.mem_freqBall.mp)).trans cr

/-! ## Replacing the probing mask by a smooth one -/

lemma smooth_mask (h : WFMask p x χ)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) :
    ∃ ψ : Hy (V n → ℂ), WFMask p x ψ ∧ Ev (ContDiff ℝ ∞ ψ) ∧
      ∀ y : Hy (V n), ‖ψ y - χ y‖ ≺[powb] 1 := by
  have := ok.fact
  obtain ⟨s, cs, band, err⟩ := kit.synthesis_sharp h ok sp hp sp (sym_one ok p p x)
  simp only [max_self] at cs band
  simp only [mul_one] at err
  let g : Hy (Micro.Λ n → V n → ℂ) :=
    fun j y ↦ probe χ (freq j) (fun _ ↦ 1) * osc j y
  let f : Hy (V n → ℂ) := fun y ↦ ∑ j ∈ s, g j y
  have tf (y : Hy (V n)) : Typed p 0 f y := by
    have each (j : Hy (Micro.Λ n)) (hj : Ev (j ∈ s)) :
        Typed p (n * p) (g j) y := by
      have c : ‖probe χ (freq j) (fun _ ↦ 1)‖ ≲[sub] hh ^ ((n : ℝ) * p) := by
        simpa only [zero_add] using h.probe_bound ok (sym_one ok p p x).cont
          (a := 0) (fun _ _ ↦ by simp; exact .rfl) (freq j)
      exact ((Typed.const c).mul (typed_wave (band j hj) y)).congr_cost (.of_forall (add_zero _))
    simpa only [add_neg_cancel] using Typed.sum (f := @g) each cs
  obtain ⟨φ, hφ, cφ, v⟩ := plateau h.micSupp.support ok sp hp
  refine ⟨_, mul_mask hφ (fun y _ ↦ tf y), ?_, ?_⟩
  · exact cφ.mono fun e ↦ e.mul (ContDiff.sum (fun _ _ ↦
      contDiff_const.mul (Micro.contDiff_osc _)))
  · intro y
    have eq : Ev (‖φ y * f y - χ y‖ = ‖φ y‖ * ‖χ y - f y‖) := by
      filter_upwards [v] with _ v
      have e : φ y * χ y = χ y := by
        by_cases hy : χ y = 0
        · rw [hy, mul_zero]
        · rw [(v y hy).self_of_nhds, one_mul]
      rw [← norm_mul, mul_sub, e, norm_sub_rev]
    by_cases hy : Ev (φ y ≠ 0)
    · have t : ‖χ y - f y‖ ≺[powb] 1 := err y (mic_near (hφ.2 y hy))
      ugrow [eq, (hφ.bound y).mono sub_le_powb, t]
    · have z : Ev (‖φ y‖ = 0) := by
        simpa using ev_not.mpr hy
      ugrow [eq, z]

lemma mask_error {ψ f : Hy (V n → ℂ)}
    (h : WFMask p x χ) (hψ : WFMask p x ψ) (hf : MicMod p f x)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (e : ∀ y : Hy (V n), ‖ψ y - χ y‖ ≺[powb] 1) :
    ‖probe χ k f - probe ψ k f‖ ≺[powb] 1 := by
  have s : MicSet p x (Function.support χ ∪ Function.support ψ) := by
    intro y hy
    exact (ev_or.mp hy).elim (h.2 y) (hψ.2 y)
  obtain ⟨φ, hφ, _, v⟩ := plateau s ok sp hp
  let g : Hy (V n → ℂ) := fun y ↦ ψ y * f y - χ y * f y
  have cg : MicCont p g x :=
    fun _ _ ↦ ((hψ.continuous_mul hf.1).and (h.continuous_mul hf.1)).mono
      fun c ↦ (c.1.sub c.2).continuousAt
  have eq : Ev (‖probe χ k f - probe ψ k f‖ = ‖probe φ k g‖) := by
    filter_upwards [v] with _ v
    have m (u : V n → ℂ) (hu : Function.support u ⊆ Function.support χ ∪ Function.support ψ) :
        (fun y ↦ φ y * u y) = u := by
      funext y
      by_cases hy : u y = 0
      · rw [hy, mul_zero]
      · rw [(v y (hu hy)).self_of_nhds, one_mul]
    change _ = ‖probe φ k ((fun y ↦ ψ y * f y) - (fun y ↦ χ y * f y))‖
    rw [map_sub, probe_mul φ, probe_mul φ, m ψ Set.subset_union_right,
      m χ Set.subset_union_left, norm_sub_rev]
  obtain ⟨y, hy, w⟩ := hφ.probe_witness ok cg k
  have tiny : ‖g y‖ ≺[powb] 1 := by
    simp only [g, ← sub_mul, norm_mul]
    ugrow [e y, hf.2 y hy]
  ugrow [eq, tiny, w.mono sub_le_powb,
    (ok.powb_rpow (show Std YY ((n : ℝ) * p) from by ustd [sp])).1]

lemma witness [NormedSpace 𝕜 E] {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hf : MicMod p f x) :
    ∃ m : Hy (E →L[𝕜] ℂ), ‖m‖ ≲[sub] 1 ∧
      ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ Ev (ContDiff ℝ ∞ χ) ∧
        hh ^ a ≲[sub] ‖probe χ k (fun y ↦ m (f y))‖ := by
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  obtain ⟨ψ, hψ, c, e⟩ := smooth_mask hχ ok sp hp
  exact ⟨m, hm, ψ, hψ, c, lower_tiny ok sa v (mask_error hχ hψ (hf.project hm) ok sp hp e)⟩

/-! ## Passing through differentiation

Move the derivative to frequency and the probing mask.
This argument, and the subsequent induction, work up to any
standard order and with only correspondingly many derivatives:
there is no implicit assumption of full internal smoothness.
-/

open MeasureTheory

section

omit [Scale]

lemma bare (χ f : V n → ℂ) (k : V n) :
    probe χ k f = probe (fun _ ↦ 1) k (χ * f) := by
  simpa only [one_mul] using! (probe_mul (fun _ ↦ 1) k χ f).symm

lemma bare_eq {f : V n → ℂ} (hf : Integrable f) (k : V n) :
    probe (fun _ ↦ 1) k f = ft f k := by
  rw [probe_def]
  simp only [one_mul]
  exact Micro.hintegral_eq volume (Micro.integrable_ft_integrand hf k)

lemma bare_pd {f : V n → ℂ}
    (cf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (k : V n) (i : Fin n) :
    probe (fun _ ↦ 1) k (pd i f) = (Complex.I * k i) • probe (fun _ ↦ 1) k f := by
  have hf : Integrable f := cf.continuous.integrable_of_hasCompactSupport hs
  have hd : Integrable (pd i f) :=
    Micro.integrable_pds (k := 1) (by simpa) hs [i] le_rfl
  rw [bare_eq hd, bare_eq hf, Micro.ft_pd (cf.differentiable one_ne_zero) hf hd]

def move (χ : V n → ℂ) (k : V n) (i : Fin n) (c : ℝ) : V n → ℂ :=
  fun y ↦ c • (Complex.I * k i * χ y - pd i χ y)

lemma move_support (χ : V n → ℂ) (k : V n) (i : Fin n) (c : ℝ) :
    Function.support (move χ k i c) ⊆ tsupport χ := by
  intro y hy
  by_contra e
  have z := notMem_tsupport_iff_eventuallyEq.mp e
  apply hy
  rw [move, z.pd_eq, z.self_of_nhds, pd_zero, Pi.zero_apply, mul_zero, sub_zero, smul_zero]

lemma move_eq {χ f : V n → ℂ} (h : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ)
    (hf : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 f y)
    (k : V n) (i : Fin n) (c : ℝ) :
    probe (move χ k i c) k f = c • probe χ k (pd i f) := by
  have e (y : V n) : ContDiffAt ℝ 1 (χ * f) y ∧
      pd i (χ * f) y = pd i χ y * f y + χ y * pd i f y := by
    by_cases hy : y ∈ tsupport χ
    · exact ⟨h.contDiffAt.mul (hf y hy),
        pd_mul (h.differentiable one_ne_zero y) ((hf y hy).differentiableAt one_ne_zero)⟩
    · have z := notMem_tsupport_iff_eventuallyEq.mp hy
      have z' : χ * f =ᶠ[nhds y] 0 := by
        simpa only [zero_mul] using z.mul (Filter.EventuallyEq.refl _ f)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq z', ?_⟩
      rw [z'.pd_eq, z.pd_eq, z.self_of_nhds]
      simp [pd_zero]
  have cd : ContDiff ℝ 1 (χ * f) := contDiff_iff_contDiffAt.mpr fun y ↦ (e y).1
  have m : move χ k i c * f =
      (c : ℂ) • ((Complex.I * k i) • (χ * f) - pd i (χ * f) + χ * pd i f) := by
    funext y
    simp only [move, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, (e y).2,
      Complex.real_smul, smul_eq_mul]
    rw [sub_add, add_sub_cancel_right, mul_assoc, sub_mul, mul_assoc (Complex.I * _)]
  rw [bare, bare χ, m, map_smul, map_add, map_sub, map_smul,
    bare_pd cd hs.mul_right, sub_self, zero_add]
  rfl

end

section
open scoped Ultra.LocalTactic

variable {w : Hy ℝ} {i : Hy (Fin n)}

lemma move_mask (h : WFMask p x χ)
    (ok : Scale.Ok) (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w)) (i : Hy (Fin n)) :
    WFMask p x (move χ k i (hh ^ w)) := by
  have := ok.fact
  constructor
  · intro y
    have c : ‖Complex.I * k i‖ ≲[sub] hh ^ (-w) := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm ..))).trans hk
    have a := ((Typed.const c).mul (h.1 y)).congr_cost (.of_forall (add_zero _))
    have b : Typed p (-w) (pd i χ) y :=
      ((h.1 y).pd i).mono_cost (by simpa only [zero_sub, neg_le_neg_iff])
    exact ((a.sub b).const_smul_cost .rfl).congr_cost (.of_forall (add_neg_cancel _))
  · intro y hy
    exact h.micSupp.tsupport y (hy.mono (fun e ↦ move_support _ _ _ _ e))

lemma scalar_pd {f : Hy (V n → ℂ)} (h : Found p (pd i f) x k a)
    (ok : Scale.Ok) (hf : ∀ y : Hy (V n), Mic p x y → Ev (ContDiffAt ℝ 1 f y))
    (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w)) :
    Found p f x k (a + w) := by
  obtain ⟨χ, hχ, v⟩ := found_iff.mp h
  refine found_iff.mpr ⟨_, move_mask hχ ok hw hk i, ?_⟩
  have c : Ev (ContDiff ℝ 1 χ) := by
    simpa using jet_cd (fun y ↦ hχ.1 y 1 (.const _))
  have cf : Ev (∀ y ∈ tsupport χ, ContDiffAt ℝ 1 f y) :=
    ev_forall.mpr fun y ↦ ev_imp.mpr fun hy ↦ hf y (hχ.micSupp.tsupport y hy)
  have e : Ev (‖probe (move χ k i (hh ^ w)) k f‖ = hh ^ w * ‖probe χ k (pd i f)‖) := by
    filter_upwards [c, cf, hχ.hasCompactSupport, ok.rpow_pos w] with _ c cf s t
    rw [move_eq c s cf, norm_smul, Real.norm_of_nonneg t.le]
  ugrow [v, e, ok.pos]

variable [NormedSpace 𝕜 E] [NormedSpace ℝ E] {f : Hy (V n → E)}

lemma pass_pd (h : FoundK 𝕜 p (pd i f) x k a)
    (ok : Scale.Ok) (hf : ∀ y : Hy (V n), Mic p x y → Ev (ContDiffAt ℝ 1 f y))
    (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w)) :
    FoundK 𝕜 p f x k (a + w) := by
  obtain ⟨m, hm, h⟩ := foundK_iff.mp h
  refine foundK_iff.mpr ⟨m, hm, scalar_pd (i := @i) ?_ ok ?_ hw hk⟩
  · exact h.congr fun y hy ↦ (hf y hy).mono fun e ↦
      (pd_clm_comp (m.restrictScalars ℝ) (e.differentiableAt one_ne_zero)).symm
  · exact fun y hy ↦ (hf y hy).mono fun e ↦
      (m.restrictScalars ℝ).contDiff.contDiffAt.comp _ e

lemma pass_many {l : Hy (List (Fin n))} (h : FoundK 𝕜 p (pds l f) x k a)
    (ok : Scale.Ok) (sl : Std YY l.length)
    (hf : ∀ y : Hy (V n), Mic p x y → Ev (ContDiffAt ℝ l.length f y))
    (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w)) :
    FoundK 𝕜 p f x k (a + l.length * w) := by
  let P (j : Hy ℕ) := ∀ (l : Hy (List (Fin n))), Ev (l.length = j) →
    (∀ y : Hy (V n), Mic p x y → Ev (ContDiffAt ℝ j f y)) →
    ∀ a : Hy ℝ, FoundK 𝕜 p (pds l f) x k a → FoundK 𝕜 p f x k (a + j * w)
  have hp : Local YY P := by unfold P; show_local
  refine hp.induction ?_ ?_ l.length sl l (.of_forall rfl) hf a h
  · intro l e _ a h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact h.congr_ev (e.mono fun e ↦ by rw [List.length_eq_zero_iff.mp e]; rfl)
  · intro j _ ih l e hf a h
    obtain ⟨i, v⟩ := ev_exists.mp (e.mono fun e ↦ List.exists_cons_of_ne_nil
      (show ¬l = [] by rw [← List.length_eq_zero_iff, e]; exact Nat.succ_ne_zero _))
    obtain ⟨r, el⟩ := ev_exists.mp v
    have er : Ev (r.length = j) := by
      filter_upwards [e, el] with _ e el
      simpa only [el, List.length_cons, Nat.add_right_cancel_iff] using e
    have hp : FoundK 𝕜 p (pd i (pds r f)) x k a :=
      h.congr_ev (el.mono fun el ↦ by rw [el]; rfl)
    refine (ih r er ?_ _ (pass_pd hp ok ?_ hw hk)).mono ok ?_
    · exact fun y hy ↦ (hf y hy).mono fun c ↦ c.of_le (by simp)
    · intro y hy
      filter_upwards [hf y hy, er] with _ c er
      exact c.pds r (by rw [er, add_comm]; simp)
    · apply Ev.of_forall
      intro
      simp only [Nat.cast_add, Nat.cast_one]
      rarith

end

/-! ## Recovering symbol estimates

With an a priori (potentially worse) symbol bound, a derivative
seen at a point would be detected by a packet, by synthesis.
Then passing differentiation through the packet twice, once with
a rough loss to get frequency control and then with a sharp loss,
gives estimates with the desired frequency exponent.
Fixed price losses (including the dimension losses) then
disappear by interpolation (`typed_sharpen`).
-/

lemma recover (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {r : Hy ℝ} {f : Hy (V n → E)}
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (sb : Std YY b) (sr : Std YY r) (hr : Ev (p ≤ r))
    (hf : MicTyped p q f x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y‖ ≲[sub] hh ^ b)
    (h : ∀ (k : Hy (V n)) (a : Hy ℝ), Std YY a → FoundK 𝕜 p f x k a →
      ‖k‖ ≲[sub] hh ^ (-r)) :
    Typed r b f x := by
  have := ok.fact
  have sa : Std YY (b + n*p - n*max p q - 1) := by ustd [sb, sp, sq]
  have cf := hf.cont
  obtain ⟨c, sc, hf⟩ := hf
  refine typed_sharpen sa sb ((hp.and hr).mono fun e ↦ e.1.trans e.2) ?_
    (fun y hy ↦ v y (hy.mono hr))
  intro y hy j sj
  have hy' := hy.mono hr
  refine Jet.of_pds sj (hf y hy' j sj).cd ?_
  intro l hl
  have sl := sj.of_le hl
  have ml : MicTyped p q (pds l f) y :=
    ⟨c - l.length*q, by ustd [sc, sl, sq], fun z hz ↦ (hf z (hy'.trans hz)).pds sl⟩
  by_contra high
  obtain ⟨k, d⟩ := kit.exists_foundK 𝕜 ok sp hp (by ustd [sa, sl, sr]) sq ml
    (Budget.StrictBound.bound high)
  have sd : Std YY (b + n*p - n*max p q - 1 - l.length*r + n*max p q) := by
    ustd [sa, sl, sr, sp, sq]
  have rough := freq_bound d ok sp hp sd sq ml
  have d' : FoundK 𝕜 p (pds l f) x k (b + n*p - n*max p q - 1 - l.length*r + n*max p q) :=
    let ⟨m, hm, χ, hχ, e⟩ := d
    ⟨m, hm, χ, center hχ hy'.symm, e⟩
  have cd (z : Hy (V n)) (hz : Mic p x z) : Ev (ContDiffAt ℝ l.length f z) :=
    (hf z hz _ sl).cd
  have sharp := h k _ (by ustd [sd, sl, sp, sq])
    (pass_many d' ok sl cd (.of_forall (le_max_left ..)) rough)
  have price := (pass_many d' ok sl cd hr sharp).price ok sp (by ustd [sd, sl, sr]) sb cf v
  exact (ev_not.mp (.of_forall (by intro; rarith))) price

end FocusEst

/-! ## Assembly -/

open FocusEst

public theorem makeFocusTheory : FocusTheory where
  mul_typed h ok _ _ hf :=
    letI := ok.fact
    mul_mask h hf
  recenter := center
  plateau := plateau
  shift h ok _ _ := shift h ok
  of_pds h ok _ _ := pass_many h ok
  decay := decay
  freq := freq_bound
  typed_of_foundK 𝕜 := recover 𝕜
  exists_foundK 𝕜 := kit.exists_foundK 𝕜
  of_bilinear := kit.of_bilinear
  finer h ok _ hp _ hq hf :=
    letI := ok.fact
    finer h ok hp hq hf (fun _ _ _ hφ hχ ↦
      mul_mask hφ (fun y _ ↦ (hχ.1 y).mono_p hq))
  coarser := kit.coarser
  of_comp := kit.of_comp
  synthesis_global := expand
  synthesis := synth
  synthesis_sharp := kit.synthesis_sharp
  exists_smooth := smooth_mask
  smooth_witness := witness

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.makeFocusTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
