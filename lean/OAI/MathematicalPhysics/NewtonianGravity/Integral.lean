module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Analytic bounds for interval integrals and secants
-/

public section
noncomputable section
open Set Filter Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b : ℝ}

section Bound
variable {r s M : ℝ} {x : E}

open Cplx

private theorem aBound_integral [CompleteSpace G] {f : F → G} {p : E → ℝ → F}
    (hf : ∀ t ∈ uIcc a b, ABound r f (p x t) M)
    (P : Cplx E → ℝ → Cplx F)
    (hc : Continuous (Function.uncurry P))
    (hd : ∀ t, Differentiable ℂ (fun z => P z t))
    (hp : ∀ y t, P (ofReal y) t = ofReal (p y t))
    (hm : ∀ t ∈ uIcc a b, ∀ z ∈ ball (ofReal x) r, P z t ∈ ball (ofReal (p x t)) r) :
    ABound r (fun y => ∫ t in a..b, f (p y t)) x (|b - a| * M) := by
  let g z t := extend f (P z t)
  have hd' t ht z hz := ((hf t ht).extend.analytic _ (hm _ ht z hz)).differentiableAt
  have hc' : ContinuousOn (Function.uncurry g) (ball (ofReal x) r ×ˢ uIcc a b) :=
    fun w hw => ((hd' _ hw.2 _ hw.1).continuousAt.comp (f := Function.uncurry P) (x := w)
      hc.continuousAt).continuousWithinAt
  refine ABound.of_hol ⟨AnalyticOnNhd.intervalIntegral isOpen_ball hc'
    (fun t ht z hz => ((hd' t ht z hz).comp z (hd t z)).differentiableWithinAt), ?_⟩ ?_
  · intro z hz
    rw [mul_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' := uIoc_subset_uIcc ht
    exact (hf _ ht').extend.bound _ (hm _ ht' z hz)
  · intro y hy
    have hy' : ofReal y ∈ ball (ofReal x) r := by
      simpa [mem_ball, dist_eq_norm, ← ofReal_sub] using hy
    have eq : g (ofReal y) = fun t => ofRealL (f (p y t)) := by
      funext; simp only [g, hp, extend_ofReal, ofRealL_apply]
    have hc'' : ContinuousOn (g (ofReal y)) (uIcc a b) :=
      hc'.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hy', ht⟩
    rw [eq] at *
    have h : ContinuousOn (fun t => f (p y t)) (uIcc a b) :=
      ofRealLI.isometry.isEmbedding.isInducing.continuousOn_iff.mpr hc''
    exact ofRealL.intervalIntegral_comp_comm h.intervalIntegrable

theorem aBound_intervalIntegral_joint [CompleteSpace F] {f : E × ℝ → F}
    (hf : ∀ t ∈ uIcc a b, ABound r f (x, t) M) :
    ABound r (fun y => ∫ t in a..b, f (y, t)) x (|b - a| * M) := by
  refine aBound_integral hf (fun z t => prodEquiv.symm (z, ofReal t))
    (prodEquiv.symm.continuous.comp
      (continuous_fst.prodMk (ofRealL.continuous.comp continuous_snd)))
    (fun t => (prodEquiv (E := E) (F := ℝ)).symm.differentiable.comp
      (differentiable_id.prodMk (differentiable_const (ofReal t))))
    (fun _ _ => rfl) ?_
  intro t _ z hz
  change dist _ (prodEquiv.symm (ofReal x, ofReal t)) < r
  simpa using hz

open AffineMap in
protected theorem ABound.secantL [CompleteSpace F] {f : E → F}
    (h : ABound r f x M) (hs : s < r) :
    ABound s (fun p : E × E => secantL f p.1 p.2) (x, x) (M / (r - s)) := by
  let p (z : E × E) (t : ℝ) := lineMap z.1 z.2 t
  have hp (t) : p (x, x) t = x := lineMap_same_apply x t
  have hd (t) (_ : t ∈ uIcc 0 1) : ABound s (fderiv ℝ f) (p (x, x) t) (M / (r - s)) := by
    rw [hp]; exact h.fderiv hs
  let e := prodEquiv (E := E) (F := E)
  let P z (t : ℝ) := (1 - t) • (e z).1 + t • (e z).2
  have hc : Continuous (Function.uncurry P) :=
    ((continuous_const.sub continuous_snd).smul (e.continuous.comp continuous_fst).fst).add
      (continuous_snd.smul (e.continuous.comp continuous_fst).snd)
  rw [← one_mul (M / _), ← abs_of_pos (show 0 < (1 : ℝ) by simp), ← sub_zero (1 : ℝ)]
  refine aBound_integral (p := p) hd P hc
    (fun t => (e.differentiable.fst.const_smul _).add (e.differentiable.snd.const_smul _)) ?_ ?_
  · intro y t
    simp only [p, lineMap_apply_module, ofReal_add, ofReal_smul]
    rfl
  · intro t ht z hz
    rw [hp]
    have hz' : e z ∈ ball (ofReal x, ofReal x) s := by
      change dist _ (e (ofReal (x, x))) < s
      simpa using hz
    rw [← ball_prod_same] at hz'
    rw [uIcc_of_le zero_le_one] at ht
    exact convex_ball _ _ hz'.1 hz'.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

private theorem emptyAB {f : E → F} (hr : s ≤ 0) : ABound s f x M :=
  ⟨by rw [ball_eq_empty.mpr hr]; simp [AnalyticOnNhd], by rw [ball_eq_empty.mpr hr]; simp⟩

private theorem postAB {f : E → F} (h : ABound s f x M)
    (L : F →L[ℝ] G) (hL : ∀ y, ‖L y‖ ≤ ‖y‖) :
    ABound s (fun y => L (f y)) x M := by
  rcases le_or_gt s 0 with hs | hs
  · exact emptyAB hs
  exact (h.clm L).mono (mul_le_of_le_one_left (h.nonneg hs) (L.opNorm_le_bound zero_le_one
    fun y => (hL y).trans_eq (one_mul _).symm))

protected theorem ABound.hdmd [CompleteSpace G] {f : E × F → G}
    (h : ABound r f (x, 0) M) (hs : s < r) :
    ABound s (hdmd f) (x, 0) (M / (r - s)) := by
  rcases le_or_gt s 0 with hs' | hs'
  · exact emptyAB hs'
  let A : E × F →L[ℝ] (E × F) × E × F :=
    ((ContinuousLinearMap.fst ..).prod 0).prod (.id _ _)
  have ha : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]
    change ‖((y.1, (0 : F)), y)‖ ≤ _
    rw [Prod.norm_mk, Prod.norm_mk, norm_zero]
    exact max_le (max_le (le_max_left _ _) (norm_nonneg _)) le_rfl
  let J := ContinuousLinearMap.inr ℝ E F
  have hj : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun y => by simp [J]
  exact postAB (ABound.comp_clm (A := A) (z := (x, 0)) (h.secantL hs)
    hs' (mul_le_of_le_one_left hs'.le ha)) ((ContinuousLinearMap.compL ℝ F (E × F) G).flip J)
    fun y => (y.opNorm_comp_le J).trans (mul_le_of_le_one_right (norm_nonneg _) hj)

protected theorem ABound.divLast [CompleteSpace F] {f : E × ℝ → F}
    (h : ABound r f (x, 0) M) (hs : s < r) :
    ABound s (divLast f) (x, 0) (M / (r - s)) := by
  exact postAB (h.hdmd hs) (ContinuousLinearMap.apply ℝ F (1 : ℝ)) fun L =>
    (L.le_opNorm 1).trans (by rw [norm_one, mul_one])

end Bound

variable {l : Filter ι} {x : ι → E} {r w : ι → ℝ}

/-- Integral estimate, given joint bounds uniform over the fixed interval. -/
theorem aEst_intervalIntegral_uniform [CompleteSpace F] {f : ι → E × ℝ → F}
    (hf : AEst (l ×ˢ 𝓟 (uIcc a b)) (fun z => (x z.1, z.2))
      (fun z => r z.1) (fun z => f z.1) (fun z => w z.1)) :
    AEst l x r (fun i y => ∫ t in a..b, f i (y, t)) w := by
  obtain ⟨d, hd, C, hC, h⟩ := hf.bound
  refine ⟨(eventually_prod_principal_iff.mp hf.pos).mono (fun _ hp => hp _ left_mem_uIcc),
    d, hd, |b-a| * C + 1, by est [hC], ?_⟩
  filter_upwards [eventually_prod_principal_iff.mp h] with i hi
  exact (aBound_intervalIntegral_joint hi).mono (by est)

private theorem slide {f : ι → E × F → G} {y z : ι → F}
    (h : AEst l (fun i => (x i, y i)) (fun _ => 1) f w)
    (hz : Tendsto (fun i => z i - y i) l (𝓝 0)) :
    AEst l (fun i => (x i, z i)) (fun _ => 1) f w :=
  h.move ((Asymptotics.isLittleO_one_iff _).mpr (by
    simp only [Prod.mk_sub_mk, sub_self]
    exact tendsto_const_nhds.prodMk_nhds hz))

/-- At fixed scale, enough to have a joint estimate at each point. -/
theorem aEst_intervalIntegral [CompleteSpace F] {f : ι → E × ℝ → F}
    (hf : ∀ t ∈ uIcc a b, AEst l (fun i => (x i, t)) (fun _ => 1) f w) :
    AEst l x (fun _ => 1) (fun i y => ∫ t in a..b, f i (y, t)) w := by
  apply aEst_intervalIntegral_uniform
  refine AEst.compact isCompact_uIcc (tendsto_snd.mono_right principal_le_nhdsSet)
    fun t ht => slide ((hf t ht).reindex (tendsto_fst.mono_left inf_le_left)) ?_
  rw [← sub_self t]
  exact (tendsto_comap.mono_left inf_le_right).sub tendsto_const_nhds

private theorem transfer {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {y : ι → G} {f : ι → E → F} {g : ι → G → H}
    (h : AEst l x r f w)
    (gain : ∀ i {R S M}, ABound R (f i) (x i) M →
      S < R → ABound S (g i) (y i) (M / (R - S))) :
    AEst l y r g (fun i => w i / r i) := by
  obtain ⟨d, hd, C, hC, hc⟩ := h.bound
  refine ⟨h.pos, d / 2, half_pos hd, 2 * C / d, by est [hC, hd], ?_⟩
  filter_upwards [hc, h.pos] with i hi hr
  refine (gain i hi (by est [hr, hd])).mono (le_of_eq ?_)
  rw [abs_div, abs_of_pos hr, show d * r i - d / 2 * r i = d / 2 * r i by ring]
  field_simp

protected theorem AEst.secantL [CompleteSpace F] {f : ι → E → F}
    (h : AEst l x r f w) :
    AEst l (fun i => (x i, x i)) r (fun i z => secantL (f i) z.1 z.2)
      (fun i => w i / r i) := by
  exact transfer h fun _ _ _ _ h => h.secantL

protected theorem AEst.hdmd [CompleteSpace G] {f : ι → E × F → G}
    (h : AEst l (fun i => (x i, 0)) r f w) :
    AEst l (fun i => (x i, 0)) r (fun i => hdmd (f i)) (fun i => w i / r i) := by
  exact transfer h fun _ _ _ _ h => h.hdmd

protected theorem AEst.divLast [CompleteSpace F] {f : ι → E × ℝ → F}
    (h : AEst l (fun i => (x i, 0)) r f w) :
    AEst l (fun i => (x i, 0)) r (fun i => divLast (f i)) (fun i => w i / r i) := by
  exact transfer h fun _ _ _ _ h => h.divLast

theorem AEst.eventually_secantL_apply [CompleteSpace F] {f : ι → E → F}
    (h : AEst l x r f w) :
    ∀ᶠ z in near l (fun i => (x i, x i)) r,
      secantL (f z.1) z.2.1 z.2.2 (z.2.2 - z.2.1) = f z.1 z.2.2 - f z.1 z.2.1 := by
  obtain ⟨d, hd, C, _, hc⟩ := h.bound
  refine eventually_near.mpr ⟨d, hd, hc.mono fun i hi z hz => secantL_apply ?_ one_ne_zero⟩
  rw [← ball_prod_same] at hz
  exact fun p hp => (hi.analytic p ((convex_ball ..).segment_subset hz.1 hz.2 hp)).contDiffAt

theorem AEst.eventually_hdmd_apply [CompleteSpace G] {f : ι → E × F → G}
    (h : AEst l (fun i => (x i, 0)) r f w) :
    ∀ᶠ z in near l (fun i => (x i, 0)) r,
      hdmd (f z.1) z.2 z.2.2 = f z.1 z.2 - f z.1 (z.2.1, 0) := by
  obtain ⟨d, hd, C, _, hc⟩ := h.bound
  refine eventually_near.mpr ⟨d, hd, ?_⟩
  filter_upwards [hc, h.pos] with i hi hr z hz
  have hp : (z.1, (0 : F)) ∈ ball (x i, (0 : F)) (d * r i) := by
    rw [← ball_prod_same] at hz ⊢
    exact ⟨hz.1, mem_ball_self (mul_pos hd hr)⟩
  exact hdmd_apply (fun p h => (hi.analytic p
    ((convex_ball ..).segment_subset hp hz h)).contDiffAt) one_ne_zero

theorem AEst.eventually_smul_divLast [CompleteSpace F] {f : ι → E × ℝ → F}
    (h : AEst l (fun i => (x i, 0)) r f w) :
    ∀ᶠ z in near l (fun i => (x i, (0 : ℝ))) r,
      z.2.2 • divLast (f z.1) z.2 = f z.1 z.2 - f z.1 (z.2.1, 0) := by
  filter_upwards [h.eventually_hdmd_apply] with z hz
  rw [divLast, ← map_smul, smul_eq_mul, mul_one, hz]

open scoped ContDiff

theorem iteratedDeriv_id_smul_zero {g : ℝ → F} (n : ℕ)
    (hg : ContDiffAt ℝ ↑(n+1) g 0) :
    iteratedDeriv (n+1) (fun t => t • g t) 0 = (n+1) • iteratedDeriv n g 0 := by
  have := iteratedDerivWithin_smul (n := n+1) (mem_univ _) uniqueDiffOn_univ
    (f := fun t => t) contDiffWithinAt_id hg.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at this
  rw [Finset.sum_eq_single_of_mem 1 (by simp)] at this
  · simp at this
    exact this
  · intro j _ h
    simp only [iteratedDeriv_fun_id_zero, ite_eq_right h, zero_smul, smul_zero]

private theorem divLess [CompleteSpace F] {f : E × ℝ → F} {y : E} {m : ℕ}
    (hf : ContDiffAt ℝ ω f (y, 0))
    (hz : ∀ j < m+1, iteratedDeriv j (fun t => f (y, t)) 0 = 0) :
    ∀ j < m, iteratedDeriv j (fun t => divLast f (y, t)) 0 = 0 := by
  intro j hj
  have hz0 : f (y,0) = 0 := by simpa using hz 0 (Nat.zero_lt_succ _)
  have he : (fun t => f (y, t)) =ᶠ[𝓝 0] (fun t => t • divLast f (y, t)) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (ContDiffAt.eventually_smul_divLast hf (by simp))] with t ht
    exact (ht.trans (by rw [hz0, sub_zero]; rfl)).symm
  have h := hz (j+1) (Nat.succ_lt_succ hj)
  rw [he.iteratedDeriv_eq, iteratedDeriv_id_smul_zero] at h
  · rw [← Nat.cast_smul_eq_nsmul ℝ] at h
    exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  · exact (ContDiffAt.divLast hf le_top).comp 0 (contDiffAt_const.prodMk contDiffAt_id)

theorem AEst.radial [CompleteSpace F] {f : ι → E × ℝ → F}
    (h : AEst l (fun i => (x i, 0)) (fun _ => 1) f w) {m : ℕ} {s : ι → ℝ}
    (hz : ∀ᶠ z in near l x (fun _ => 1), ∀ j < m,
      iteratedDeriv j (fun t => f z.1 (z.2, t)) 0 = 0)
    (hs : Tendsto s l (𝓝 0)) :
    AEst l x (fun _ => 1) (fun i y => f i (y, s i))
      (fun i => w i * s i ^ m) := by
  have pull {s : ι → ℝ} (hs : Tendsto s l (𝓝 0)) :
      Tendsto (fun z => (z.1, z.2, s z.1)) (near l x (fun _ => 1))
        (near l (fun i => (x i, (0 : ℝ))) (fun _ => 1)) := by
    rintro A ⟨d, hd, ha⟩
    refine ⟨d, hd, ?_⟩
    filter_upwards [ha, hs.eventually (ball_mem_nhds _ (mul_pos hd one_pos))]
      with i hi hs y hy
    apply hi (y, s i)
    rw [← ball_prod_same]; exact ⟨hy, hs⟩
  induction m generalizing f with
  | zero =>
    simp only [pow_zero, mul_one]
    exact AEst.comp_mov (f := fun i y => (y, s i))
      (slide (z := s) h (by simpa)) ((AMov.id h.pos).prodMk (AMov.const h.pos s))
  | succ m ih =>
    have hstep : AEst l x (fun _ => 1) (fun i y => divLast (f i) (y, s i))
        (fun i => w i * s i ^ m) := by
      refine ih (by simpa only [div_one] using h.divLast) ?_
      filter_upwards [hz, (pull tendsto_const_nhds).eventually h.analyticAt] with z hz hf
      exact divLess hf.contDiffAt hz
    rw [show (fun i => w i * s i ^ (m + 1)) = (fun i => s i * (w i * s i ^ m)) by
      funext; rw [pow_succ]; ring]
    refine ((AEst.const h.pos (Asymptotics.isBigO_refl s l)).smul hstep).congr ?_
    filter_upwards [hz, (pull hs).eventually h.eventually_smul_divLast] with z hz he
    have hz0 : f z.1 (z.2, 0) = 0 := by simpa using hz 0 (Nat.zero_lt_succ _)
    exact (he.trans (by rw [hz0, sub_zero])).symm

end OAI.MathematicalPhysics.NewtonianGravity
