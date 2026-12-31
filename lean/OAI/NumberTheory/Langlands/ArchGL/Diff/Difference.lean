module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Finite differences of homogeneous functions

We use this to regularize Fourier integrals by differences. Two applications:
Whittaker functional, and ordinary interchange operator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Diff

open MeasureTheory Filter Set
open scoped ContDiff

section

variable {X Y V : Type*} [AddGroup X] [AddGroup Y] [AddCommGroup V]

/-- Iterated forward difference of order n in direction v. -/
def δ (v : X) (f : X → V) : ℕ → X → V
  | 0 => f
  | n+1 => fun x => δ v f n (x+v) - δ v f n x

lemma δ_map {W : Type*} [AddCommGroup W] {v : X} {f : X → V} {w : Y} {g : Y → W}
    (a : X → Y) (ha : ∀ x, a (x+v) = a x + w)
    (b : V → W) (hb : ∀ s t, b (s-t) = b s - b t) (h : ∀ x, b (f x) = g (a x)) (n : ℕ) (x) :
    b (δ v f n x) = δ w g n (a x) := by
  induction n generalizing x with
  | zero => exact h _
  | succ n ih => rw [δ, hb, ih, ih, ha, δ]

end

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma derivδ {S : Set X} {f f' : X → ℂ} {v : X}
    (h : ∀ x (s : ℝ), x + s • v ∈ S →
      HasDerivAt (fun t : ℝ => f (x + t • v)) (f' (x + s • v)) s)
    {t : ℝ} (ht : 0 ≤ t) {n : ℕ} {x : X} {s : ℝ}
    (hs : ∀ r : ℝ, 0 ≤ r → r ≤ n*t → x + r • v + s • v ∈ S) :
    HasDerivAt (fun r : ℝ => δ (t • v) f n (x + r • v)) (δ (t • v) f' n (x + s • v)) s := by
  induction n generalizing x with
  | zero => exact h _ _ (by simpa using hs 0 le_rfl (by simp))
  | succ n ih =>
    have h₀ := ih (x := x) fun r hr h' => hs r hr (h'.trans (by gcongr; omega))
    have h₁ := ih (x := x + t • v) fun r hr h' => by
      rw [add_assoc x, ← add_smul]
      exact hs _ (add_nonneg ht hr) (by push_cast; linarith)
    simp only [δ]
    simp_rw [show ∀ r : ℝ, x + r • v + t • v = x + t • v + r • v from fun _ => add_right_comm ..]
    exact h₁.sub h₀

private lemma compact_bound {S : Set X} (hS : IsCompact S) {f : X → ℂ}
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (v : X) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (t : ℝ), 0 ≤ t →
      (∀ r : ℝ, 0 ≤ r → r ≤ n*t → x + r • v ∈ S) →
      ‖δ (t • v) f n x‖ ≤ C * t^n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
      (show ContinuousOn f S from
        fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    refine ⟨_, abs_nonneg C, fun x t _ hx => ?_⟩
    rw [pow_zero, mul_one]
    exact (hC x (by simpa using hx 0 le_rfl (by simp))).trans (le_abs_self C)
  | succ n ih =>
    let f' := fun x => fderiv ℝ f x v
    have hd (x) (s : ℝ) (hx : x + s • v ∈ S) :
        HasDerivAt (fun t : ℝ => f (x + t • v)) (f' (x + s • v)) s := by
      apply ((hf _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      simpa using ((hasDerivAt_id' s).smul_const v).const_add x
    obtain ⟨C,hC,h⟩ := ih (f := f') (fun x hx =>
      ((hf x hx).fderiv_right (by simp)).clm_apply contDiffAt_const)
    refine ⟨C,hC,fun x t ht hx => ?_⟩
    let F := fun s : ℝ => δ (t • v) f n (x + s • v)
    let F' := fun s : ℝ => δ (t • v) f' n (x + s • v)
    have hh (s : ℝ) (hs : s ∈ Icc 0 t) (r : ℝ) (hr : 0 ≤ r) (h' : r ≤ n*t) :
        x + s • v + r • v ∈ S := by
      rw [add_assoc, ← add_smul]
      exact hx _ (add_nonneg hs.1 hr) (by push_cast; linarith [hs.2])
    have hderiv (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (F' s) s :=
      derivδ hd ht fun r hr h' => by rw [add_right_comm]; exact hh s hs r hr h'
    have he := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hderiv s hs).hasDerivWithinAt)
      (fun s hs => h _ _ ht (hh s hs)) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    rw [δ, pow_succ, ← mul_assoc]
    simpa [F, abs_of_nonneg ht] using he

/-- Smooth homogeneous in the punctured space (we take zero extension). -/
structure Homogeneous (f : X → ℂ) (p : ℝ) : Prop where
  smooth (x : X) : x ≠ 0 → ContDiffAt ℝ ∞ f x
  scale (r : ℝ) : 0 < r → ∃ c : ℂ, ‖c‖ = r^p ∧ ∀ x, f (r • x) = c * f x

variable [FiniteDimensional ℝ X] {p : ℝ} {f : X → ℂ}

theorem Homogeneous.estimate (hf : Homogeneous f p) (v : X) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, x ≠ 0 → n * ‖v‖ ≤ ‖x‖/2 →
      ‖δ v f n x‖ ≤ C * ‖x‖^(p-n) := by
  let S := Metric.closedBall (0 : X) 2 ∩ {y : X | 1/2 ≤ ‖y‖}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_norm))
  obtain ⟨C,hC,h⟩ := compact_bound hS
    (fun y hy => hf.smooth y (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy.2))) v n
  refine ⟨C,hC,fun x hx hv => ?_⟩
  have hr := norm_pos_iff.mpr hx
  let t := ‖x‖⁻¹
  let y := t • x
  have ht : 0 < t := inv_pos.mpr hr
  have hy : ‖y‖ = 1 := by simp [y, t, norm_smul, hx]
  have hseg (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ n*t) : y + r • v ∈ S := by
    have : ‖r • v‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg hr₀]
      refine (mul_le_mul_of_nonneg_right hr₁ (norm_nonneg v)).trans ?_
      rw [mul_right_comm]
      rw [show t = ‖x‖⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ hr]
      linarith
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_add_le y (r • v)]
    · change 1/2 ≤ ‖y + r • v‖
      have h' := norm_sub_le (y + r • v) (r • v)
      rw [add_sub_cancel_right] at h'
      linarith
  obtain ⟨c,hc,he⟩ := hf.scale _ hr
  have ha (z : X) : ‖x‖ • (z + t • v) = ‖x‖ • z + v := by simp [smul_add,t,hx]
  have hd := δ_map (f := f) (g := f) _ ha (c * ·) (mul_sub c) (fun x => (he x).symm) n y
  rw [show ‖x‖ • y = x by simp [y,t,hx]] at hd
  rw [← hd, norm_mul]
  refine (mul_le_mul_of_nonneg_left (h y t ht.le hseg) (norm_nonneg c)).trans ?_
  rw [hc, Real.rpow_sub hr, Real.rpow_natCast]
  dsimp only [t]
  rw [inv_pow]
  exact le_of_eq (by ring)

lemma Homogeneous.bound (hf : Homogeneous f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, x ≠ 0 → ‖f x‖ ≤ C * ‖x‖^p := by
  obtain ⟨C,hC,h⟩ := hf.estimate 0 0
  exact ⟨_, hC, fun x hx => by simpa [δ] using h x hx (by simp; positivity)⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

private lemma by_decay (hf : LocallyIntegrable f μ) (hp : p < -(Module.finrank ℝ X : ℝ))
    {C R : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : X, R < ‖x‖ → ‖f x‖ ≤ C * ‖x‖^p) : Integrable f μ := by
  let K := Metric.closedBall (0:X) (max R 1)
  suffices h' : IntegrableOn f Kᶜ μ by
    have hi : IntegrableOn f K μ := hf.integrableOn_isCompact (isCompact_closedBall ..)
    simpa using hi.union h'
  have h₁ := integrable_one_add_norm (μ := μ) (r := -p) (by linarith)
  rw [neg_neg] at h₁
  refine (h₁.const_mul (C * (1/2:ℝ)^p)).restrict.mono'
    hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := (0:X))).compl] with x hx
  have ⟨hR,hx'⟩ : R < ‖x‖ ∧ 1 < ‖x‖ := by simpa [K] using hx
  refine (h x hR).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)]
  have : p ≤ 0 := by linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) this) hC

private lemma Homogeneous.loc [Nontrivial X] (hf : Homogeneous f p)
    (hp : -(Module.finrank ℝ X : ℝ) < p) : LocallyIntegrable f μ := by
  obtain ⟨C, -, h⟩ := hf.bound
  refine locallyIntegrable_of_norm_le_rpow Module.finrank_pos (α := -p) (C := C) (by linarith) ?_ ?_
  · simpa using (show ∀ᵐ x : X ∂μ, x ≠ 0 by simp [ae_iff]).mono h
  · exact (measurable_of_continuousOn_compl_singleton 0
      (fun x hx => (hf.smooth x hx).continuousAt.continuousWithinAt)).aestronglyMeasurable

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private lemma δ_loc (hf : LocallyIntegrable f μ) (v : X) (n : ℕ) :
    LocallyIntegrable (δ v f n) μ := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    suffices h : LocallyIntegrable (fun x => δ v f n (x+v)) μ by
      convert h.sub ih using 1
      ext x; rw [δ]; rfl
    intro x
    obtain ⟨S,hS,hi⟩ := ih (x+v)
    obtain ⟨U,hUS,hU,hx⟩ := mem_nhds_iff.mp hS
    refine ⟨_, (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hx), ?_⟩
    exact MeasurePreserving.integrable_comp_of_integrable
      ((measurePreserving_add_right μ v).restrict_preimage hU.measurableSet) (hi.mono_set hUS)

/-- Regularity after high differences for a locally integrable homogeneous function. -/
theorem Homogeneous.integrable_δ [Nontrivial X] (hf : Homogeneous f p)
    (hp : -(Module.finrank ℝ X : ℝ) < p)
    {n : ℕ} (hn : p + Module.finrank ℝ X < n) (v : X) : Integrable (δ v f n) μ := by
  obtain ⟨C,hC,h⟩ := hf.estimate v n
  refine by_decay (R := 2*(n*‖v‖)) (p := p-n) (δ_loc (hf.loc hp) v n) (by linarith) hC
    (fun x hx => h x (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hx)) (by linarith))

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma δ_slice (v : X) (g : X × X → ℂ) (a : X) (n : ℕ) (x : X) :
    δ v (fun x => g (a,x)) n x = δ (0,v) g n (a,x) :=
  δ_map (g := g) (f := fun x => g (a,x)) (v := v) (w := (0,v)) (Prod.mk a)
    (by simp) id (fun _ _ => rfl) (fun _ => rfl) n x

/-- On slices away from zero no lower bound on the exponent is needed. -/
theorem Homogeneous.integrable_δ_slice {g : X × X → ℂ} (hg : Homogeneous g p)
    {n : ℕ} (hn : p + Module.finrank ℝ X < n) (v : X) {a : X} (ha : a ≠ 0) :
    Integrable (δ v (fun x => g (a,x)) n) μ := by
  have hz (x) : (a,x) ≠ (0 : X × X) := by simp [ha, Prod.ext_iff]
  have hc : Continuous fun x => g (a,x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hg.smooth _ (hz x)).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨C,hC,h⟩ := hg.estimate (0,v) n
  refine by_decay (R := max ‖a‖ (2*(n*‖((0:X),v)‖))) (p := p-n)
    (δ_loc (hc.locallyIntegrable) v n) (by linarith) hC (fun x hx => ?_)
  have he : ‖(a,x)‖ = ‖x‖ := max_eq_right (max_lt_iff.mp hx).1.le
  rw [δ_slice, ← he]
  apply h _ (hz x)
  rw [he]
  linarith [(max_lt_iff.mp hx).2]

end OAI.NumberTheory.Langlands.ArchGL.Diff
