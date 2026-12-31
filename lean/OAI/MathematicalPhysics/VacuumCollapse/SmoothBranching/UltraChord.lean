module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.Analysis.Convex.Segment
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard secant with estimates

`chord f (x,y)` is the mean derivative across the segment from x to y.
Its jet norm costs no extra factor, just one derivative, since the convex
combinations have operator norm ≤ 1. This includes pointwise bounds in
ultrafilter form; see `JetAt.chord`, `AllJetAt.comp_sub`.

Use this to estimate differences involving compositions (and even mixed
differences or Taylor errors). There is no need to invoke a segment-wise estimate
if just factoring differences on a compact subset; see `PDE.Secant` for that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section
section

open Set Filter MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Normed

universe u

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mean derivative on a line segment. Its application to the difference
of the endpoints is the corresponding function difference. -/
def chord (f : E → F) (p : E × E) : E →L[ℝ] F :=
  ∫ t in Icc (0 : ℝ) 1, fderiv ℝ f (AffineMap.lineMap p.1 p.2 t)

variable {x y : E} {f : E → F}

theorem chord_diag [CompleteSpace F] (f : E → F) (x : E) :
    chord f (x, x) = fderiv ℝ f x := by
  simp [chord]

theorem chord_apply_sub [CompleteSpace F]
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 f z) :
    chord f (x, y) (x - y) = f x - f y := by
  let g (t : ℝ) := fderiv ℝ f (AffineMap.lineMap x y t)
  have hc : ContinuousOn g (Icc 0 1) := by
    intro t ht
    have hz := h _ (lineMap_mem_segment ℝ x y ht)
    exact ((hz.fderiv_right (show (0 : ℕ∞ω) + 1 ≤ 1 by simp)).continuousAt.comp
      AffineMap.hasDerivAt_lineMap.continuousAt).continuousWithinAt
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => f (AffineMap.lineMap x y s)) (g t (y - x)) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hf := (h _ (lineMap_mem_segment ℝ x y ht)).differentiableAt one_ne_zero
    exact hf.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hi : IntervalIntegrable (fun t => g t (y - x)) volume 0 1 :=
    (hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  change (∫ t in Icc (0 : ℝ) 1, g t) (x - y) = _
  rw [← neg_sub, map_neg, ContinuousLinearMap.integral_apply
    (hc.integrableOn_compact isCompact_Icc), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

private theorem cd_lineMap {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (E × E) × ℝ => AffineMap.lineMap p.1.1 p.1.2 p.2) := by
  simp only [AffineMap.lineMap_apply_module]
  exact ((contDiff_const.sub contDiff_snd).smul contDiff_fst.fst).add
    (contDiff_snd.smul contDiff_fst.snd)

theorem eventually_chord_apply_sub [CompleteSpace F]
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 f z) :
    ∀ᶠ p : E × E in 𝓝 (x, y), chord f p (p.1 - p.2) = f p.1 - f p.2 := by
  have : ∀ᶠ p : E × E in 𝓝 (x, y), ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 f (AffineMap.lineMap p.1 p.2 t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun _ ht =>
      (cd_lineMap (n := 0)).continuous.continuousAt.eventually
        ((h _ (lineMap_mem_segment ℝ x y ht)).eventually (by simp))
  filter_upwards [this] with p hp
  apply chord_apply_sub
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  exact hp t ht

private theorem cd_integrand {n : ℕ∞ω}
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ n (fderiv ℝ f) z) :
    ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n
      (fun p : (E × E) × ℝ => fderiv ℝ f (AffineMap.lineMap p.1.1 p.1.2 p.2))
      ((x, y), t) :=
  fun t ht => (h _ (lineMap_mem_segment ℝ x y ht)).comp ((x, y), t)
    (f := fun p : (E × E) × ℝ => AffineMap.lineMap p.1.1 p.1.2 p.2)
    cd_lineMap.contDiffAt

theorem contDiffAt_chord' {n : ℕ∞ω}
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ n (fderiv ℝ f) z) (hn : n ≠ ω) :
    ContDiffAt ℝ n (chord f) (x, y) :=
  contDiffAt_setIntegral_compact isCompact_Icc (cd_integrand h) hn

theorem contDiffAt_chord {n : ℕ∞ω}
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ (n + 1) f z) (hn : n ≠ ω) :
    ContDiffAt ℝ n (chord f) (x, y) :=
  contDiffAt_chord' (fun _ hz => (h _ hz).fderiv_right le_rfl) hn

theorem jnorm_chord_le {k : ℕ} {c : ℝ}
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ k (fderiv ℝ f) z)
    (hc : ∀ z ∈ segment ℝ x y, jnorm k (fderiv ℝ f) z ≤ c) :
    jnorm k (chord f) (x, y) ≤ c := by
  apply jnorm_le_iff.mpr
  intro j hj
  unfold chord
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun t ht => (cd_integrand h t ht).of_le (by exact_mod_cast hj))]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (C := c) ?_).trans (by simp)
  intro t ht
  let L : E × E →L[ℝ] E :=
    (1 - t) • ContinuousLinearMap.fst ℝ E E + t • ContinuousLinearMap.snd ℝ E E
  have hl (p : E × E) : AffineMap.lineMap p.1 p.2 t = L p := AffineMap.lineMap_apply_module ..
  have hn : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun p => ?_
    change ‖(1 - t) • p.1 + t • p.2‖ ≤ _
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (norm_snd_le p) ht.1)).trans_eq (by ring)
  have hz : L (x, y) ∈ segment ℝ x y := hl (x, y) ▸ lineMap_mem_segment ℝ x y ht
  simp only [hl]
  refine (iteratedFDeriv_le_jnorm hj).trans ((jnorm_comp_clm L (h _ hz)).trans ?_)
  rw [max_eq_left hn, one_pow, one_mul]
  exact hc _ hz

end

namespace Ultra

open Set Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

universe u

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {A B : Hy ℝ} {k : Hy ℕ}

section
variable {x y : Hy E} {f : Hy (E → F)}

theorem JetAt.chord'
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b k A (fderiv ℝ f) z) :
    JetAt b k A (chord f) (x, y) := by
  obtain ⟨C, hC, hp, h⟩ := jetAt_uniform b (· ∈ segment ℝ x y) (fun _ => k)
    (fun _ => A) (fun _ => fderiv ℝ f) id h
  refine ⟨h.mono (fun h => contDiffAt_chord' (fun _ hz => (h _ hz).1) (by simp)),
    C, b.bound_one.mp hC, hp, ?_⟩
  filter_upwards [h] with _ h
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_chord_le (fun _ hz => (h _ hz).1) (fun _ hz => (h _ hz).2)

theorem JetAt.chord
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b (k + 1) A f z) :
    JetAt b k A (chord f) (x, y) :=
  .chord' fun _ hz => (h _ hz).fderiv

theorem AllJetAt.chord'
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → AllJetAt b A (fderiv ℝ f) z) :
    AllJetAt b A (chord f) (x, y) :=
  fun _ => .chord' fun _ hz => h _ hz _

theorem AllJetAt.chord
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → AllJetAt b A f z) :
    AllJetAt b A (chord f) (x, y) :=
  .chord' fun _ hz => (h _ hz).fderiv

end

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {f g : Hy (D → E)} {x : Hy D}

/-- The oscillation `f - f x`. -/
private theorem JetAt.center (h : JetAt b k A f x) : JetAt b k A (fun y => f y - f x) x :=
  h.sub (.const h.val)

private theorem AllJetAt.center (h : AllJetAt b A f x) : AllJetAt b A (fun y => f y - f x) x :=
  h.sub (.const h.val)

variable [CompleteSpace F] {h : Hy (E → F)}

private theorem JetAt.center_continuous
    (hf : JetAt b k A (fun y => f y - f x) x) : Ev (ContinuousAt f x) := by
  filter_upwards [hf.cd] with _ hf
  have : ContinuousAt (fun y => (f y - f x) + f x) x :=
    hf.continuousAt.add continuousAt_const
  simpa only [sub_add_cancel] using this

theorem JetAt.comp_sub_centered
    (hfg : JetAt b k A (fun y => f y - g y) x)
    (hf : JetAt b k 1 (fun y => f y - f x) x)
    (hg : JetAt b k 1 (fun y => g y - g x) x)
    (hh : ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → JetAt b (k + 1) B h z)
    (hk : b.PowClosed k) :
    JetAt b k (B * A) (fun y => h (f y) - h (g y)) x := by
  have hc : JetAt b k B (fun y => SmoothBranching.chord h (f y, g y)) x :=
    JetAt.comp_centered (f := fun y => (f y, g y))
      (.chord hh) (hf.prodMk hg) hk
  apply (hc.clm_apply hfg hk).congr
  have hc1 : Ev (∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ 1 h z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      (hh _ hz).cd.mono fun hz => hz.of_le (by rw [Nat.cast_add, Nat.cast_one]; exact le_add_self)
  filter_upwards [hc1, hf.center_continuous, hg.center_continuous] with _ hh hf hg
  exact ((hf.prodMk_nhds hg).eventually (eventually_chord_apply_sub hh)).mono fun _ => Eq.symm

/-- Estimate a difference in compositions. -/
theorem JetAt.comp_sub
    (hfg : JetAt b k A (fun y => f y - g y) x)
    (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g x)
    (hh : ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → JetAt b (k + 1) B h z)
    (hk : b.PowClosed k) :
    JetAt b k (B * A) (fun y => h (f y) - h (g y)) x :=
  hfg.comp_sub_centered hf.center hg.center hh hk

theorem AllJetAt.comp_sub_centered
    (hfg : AllJetAt b A (fun y => f y - g y) x)
    (hf : AllJetAt b 1 (fun y => f y - f x) x)
    (hg : AllJetAt b 1 (fun y => g y - g x) x)
    (hh : ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → AllJetAt b B h z) :
    AllJetAt b (B * A) (fun y => h (f y) - h (g y)) x :=
  fun k => (hfg k).comp_sub_centered (hf k) (hg k) (fun _ hz => hh _ hz (k + 1)) (.const _)

theorem AllJetAt.comp_sub
    (hfg : AllJetAt b A (fun y => f y - g y) x)
    (hf : AllJetAt b 1 f x) (hg : AllJetAt b 1 g x)
    (hh : ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → AllJetAt b B h z) :
    AllJetAt b (B * A) (fun y => h (f y) - h (g y)) x :=
  hfg.comp_sub_centered hf.center hg.center hh

theorem Near.of_segment {p q z : Hy E} {y : E}
    (hp : Near (𝓝 y) p) (hq : Near (𝓝 y) q)
    (hz : Ev (z ∈ segment ℝ p q)) : Near (𝓝 y) z := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hp ε he, Metric.tendsto_nhds.mp hq ε he,
    hz] with _ hp hq hz
  exact (convex_ball y ε).segment_subset hp hq hz

/-- Estimate differences after applying a standard function. -/
theorem JetAt.comp_sub_of_near {h : E → F} {k : ℕ} {y : E}
    (hfg : JetAt b k A (fun z => f z - g z) x)
    (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g x)
    (hh : ContDiffAt ℝ (k + 1 : ℕ) h y)
    (hf' : Near (𝓝 y) (f x)) (hg' : Near (𝓝 y) (g x)) :
    JetAt b k A (fun z => h (f z) - h (g z)) x := by
  simpa only [one_mul] using hfg.comp_sub hf hg
    (fun _ hz => JetAt.of_near hh (hf'.of_segment hg' hz)) (.const _)

theorem AllJetAt.comp_sub_of_near {h : E → F} {y : E}
    (hfg : AllJetAt b A (fun z => f z - g z) x)
    (hf : AllJetAt b 1 f x) (hg : AllJetAt b 1 g x)
    (hh : ContDiffAt ℝ ∞ h y)
    (hf' : Near (𝓝 y) (f x)) (hg' : Near (𝓝 y) (g x)) :
    AllJetAt b A (fun z => h (f z) - h (g z)) x :=
  fun k => (hfg k).comp_sub_of_near (hf k) (hg k)
    (contDiffAt_infty.mp hh (k + 1)) hf' hg'

end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
