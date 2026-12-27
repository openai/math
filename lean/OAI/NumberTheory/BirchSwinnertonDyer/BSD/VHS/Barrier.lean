module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Bochner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Plot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Normal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Analytic.Constructions

/-!
Ahlfors–Schwarz style disk maximum principle.
If u² ≤ C Δu, compare u on a disk with a multiple of the inverse-square
of its boundary defining function.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate



private lemma second_test {f d : ℝ → ℝ} {b : ℝ} (hm : IsLocalMax f 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) (hb : HasDerivAt d b 0) :
    d 0 = 0 ∧ b ≤ 0 := by
  have e := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨e,?_⟩
  by_contra! h
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ f 0 ∧ HasDerivAt f (d t) t ∧ 0 < d t := by
    filter_upwards [nhdsWithin_le_nhds hm, nhdsWithin_le_nhds hd,
      hb.tendsto_slope_zero_right.eventually (lt_mem_nhds h),self_mem_nhdsWithin]
      with t hm hd ht (hp : 0 < t)
    refine ⟨hm,hd,?_⟩
    simpa [e,(inv_pos.mpr hp)] using ht
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have der (x) (hx : x ∈ Icc 0 r) : HasDerivAt f (d x) x := by
    rcases hx.1.eq_or_lt with e | h
    · subst x; exact hd.self_of_nhds
    exact (hsub ⟨h,hx.2⟩).2.1
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope f d hr
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => der x (Ioo_subset_Icc_self hx))
  have p := (hsub (Ioo_subset_Ioc_self hx)).2.2
  rw [ex,div_pos_iff_of_pos_right (sub_pos.mpr hr),sub_pos] at p
  exact p.not_ge (hsub ⟨hr,le_rfl⟩).1

variable {f : ℂ → ℝ} {z : ℂ}
section
variable {g : ℂ → ℝ}

lemma dd_max (hm : IsLocalMax f z) (hf : AnalyticAt ℝ f z) (v : ℂ) :
    dd v f z = 0 ∧ dd v (dd v f) z ≤ 0 := by
  let p := fun t : ℝ => z + t • v
  have e : p 0 = z := by simp [p]
  have dp (t) : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  rw [← e] at hm hf ⊢
  apply second_test (f := f ∘ p) (d := dd v f ∘ p)
  · exact (dp 0).continuousAt.eventually hm
  · filter_upwards [(dp 0).continuousAt.eventually hf.eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (dp t)
  · exact (an_dd hf v).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (dp 0)

private lemma first (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) (v : ℂ) :
    dd v (fun t => f t * g t ^ 2) z =
      (dd v f z * g z + 2 * (f z * dd v g z)) * g z := by
  have j := jet v hg
  simp only [sq]
  rw [((jet v hf).mul (j.mul j)).der]
  ring

private lemma contact (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z)
    (hm : IsLocalMax (fun t => f t * g t ^ 2) z) (hp : 0 < g z) (v : ℂ) :
    dd v (dd v f) z * g z ^ 2 ≤ f z * (6 * dd v g z ^ 2 - 2 * g z * dd v (dd v g) z) := by
  obtain ⟨e,h⟩ := dd_max hm (hf.mul (hg.pow 2)) v
  rw [first hf hg,mul_eq_zero] at e
  have eq := e.resolve_right hp.ne'
  have j := ((((jet v (an_dd hf v)).mul (jet v hg)).add
    ((jet_const 2).mul ((jet v hf).mul (jet v (an_dd hg v))))).mul (jet v hg)).congr
    (g := dd v (fun t => f t * g t ^ 2)) (by
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t a b
      exact (first a b v).symm)
  rw [j.der,eq] at h
  linear_combination h - (3 * dd v g z) * eq

end

namespace Disk

private def g (c : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  r ^ 2 - ((z-c).re * (z-c).re + (z-c).im * (z-c).im)

private lemma g_eq (c : ℂ) (r : ℝ) (z : ℂ) :
    g c r z = r ^ 2 - dist z c ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,g]

private lemma g1 (c : ℂ) (r : ℝ) (z v : ℂ) :
    Jet z v (g c r) (-2 * (v.re * (z-c).re + v.im * (z-c).im)) := by
  have j : Jet z v (fun t => t - c) v :=
    (jet_id.sub (jet_const c)).adjust (sub_zero _)
  exact ((jet_const _).sub ((j.re.mul j.re).add (j.im.mul j.im))).adjust (by ring)

private lemma g2 (c : ℂ) (r : ℝ) (z v : ℂ) :
    dd v (dd v (g c r)) z = -2 * (v.re * v.re + v.im * v.im) := by
  have j : Jet z v (fun t => t - c) v :=
    (jet_id.sub (jet_const c)).adjust (sub_zero _)
  have e := ((jet_const (-2)).mul
    (((jet_const v.re).mul j.re).add ((jet_const v.im).mul j.im))).congr
      (g := dd v (g c r)) (Eventually.of_forall fun t => (g1 c r t v).der.symm)
  rw [e.der]
  ring

private lemma barrier (hf : AnalyticAt ℝ f z) (c : ℂ) (r : ℝ)
    (hm : IsLocalMax (fun t => f t * g c r t ^ 2) z)
    (hp : 0 < g c r z) (hu : 0 < f z) {C : ℝ} (hC : 0 < C)
    (hl : f z ^ 2 ≤ C * lap f z) :
    f z * g c r z ^ 2 ≤ 24 * C * r ^ 2 := by
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = f z ^ 2 * g c r z ^ 2 := by ring
    _ ≤ C * lap f z * g c r z ^ 2 := by gcongr
    _ ≤ C * (f z * (24 * r ^ 2 - 16 * g c r z)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [lap,add_mul]
      have h := contact hf (g1 c r z 0).an hm hp
      refine (add_le_add (h 1) (h Complex.I)).trans (le_of_eq ?_)
      rw [(g1 _ _ _ 1).der,(g1 _ _ _ Complex.I).der,g2,g2]
      simp [g]
      ring
    _ ≤ _ := by linear_combination C * (f z) * 16 * hp.le

open Metric

lemma bound {c : ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (h : ∀ z ∈ ball c r, AnalyticAt ℝ f z ∧ f z ^ 2 ≤ C * lap f z) :
    f c * r ^ 2 ≤ 96 * C := by
  let s := r / 2
  have hs : 0 < s := by unfold s; positivity
  have sub : closedBall c s ⊆ ball c r :=
    closedBall_subset_ball (half_lt_self hr)
  let F := fun t => f t * g c s t ^ 2
  have cont : ContinuousOn F (closedBall c s) := fun t ht =>
    ((h t (sub ht)).1.continuousAt.mul
      ((g1 c s t 0).an.continuousAt.pow _)).continuousWithinAt
  have hc := mem_closedBall_self (x := c) hs.le
  obtain ⟨z,hz,max⟩ := (isCompact_closedBall c s).exists_isMaxOn ⟨_,hc⟩ cont
  suffices e : F z ≤ 24 * C * s ^ 2 by
    have u : f c * (s^2)^2 ≤ 24 * C * s ^ 2 := by
      simpa [F,g_eq] using (max hc).trans e
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    unfold s at u ⊢
    linear_combination 4 * u
  by_cases pos : 0 < F z
  swap
  · exact (not_lt.mp pos).trans (by positivity)
  have hu : 0 < f z := pos_of_mul_pos_left pos (sq_nonneg _)
  have mem : dist z c < s := by
    apply lt_of_le_of_ne hz
    intro e
    simp [F,g_eq,e] at pos
  have hp : 0 < g c s z := by
    rw [g_eq,sub_pos]
    gcongr
  exact barrier (h z (sub hz)).1 c s
    (max.isLocalMax (closedBall_mem_nhds_of_mem mem)) hp hu hC (h z (sub hz)).2

end Disk

open Metric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schwarz_disk (w : ι → ℤ) : ∃ C : ℝ, 0 < C ∧
    ∀ {B : Matrix ι ι ℂ} {F : ℂ → Fil ι} {z : ℂ} {r : ℝ}, 0 < r →
      (∀ t ∈ Metric.ball z r, GoodAt w B F t) →
      ∀ {g₀}, Ortho w B (F z) g₀ →
        ∃ g R, NormalAt w B F z g R ∧ g z = g₀ ∧ ‖R‖ ≤ C / r := by
  obtain ⟨C,hC,en⟩ := Plot.energy_estimate w
  obtain ⟨D,hD,hR⟩ := Plot.R_estimate w
  refine ⟨Real.sqrt (D * (96 * C)), by positivity, ?_⟩
  intro B F z r hr h g₀ hg
  let P : Plot ι := ⟨w,B,F⟩
  have e : energy P.h z * r ^ 2 ≤ 96 * C := by
    apply Disk.bound hr hC
    intro t ht
    have good : ∀ᶠ s in 𝓝 t, P.Good s :=
      (isOpen_ball.eventually_mem ht).mono h
    exact ⟨(good.self_of_nhds.regular.jet_energy 0).an, en P rfl good⟩
  obtain ⟨g,R,n,hg₀⟩ := (h z (mem_ball_self hr)).normal hg
  refine ⟨g,R,n,hg₀,(le_div_iff₀ hr).mpr (Real.le_sqrt_of_sq_le ?_)⟩
  have b : ‖R‖ ^ 2 ≤ D * energy P.h z := hR P rfl ⟨g,R,n⟩
  rw [mul_pow]
  linear_combination D * e + r ^ 2 * b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
