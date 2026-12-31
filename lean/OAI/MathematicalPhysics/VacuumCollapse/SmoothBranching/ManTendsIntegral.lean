module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local convergence under interval integration

`TendsCAt.integral`, `ContDiffAt.integral` allow varying endpoints. The integrand is
uncurried for the regularity assumption; writing `(r := ...)`, `(r₀ := ...)` explicitly
may be useful for elaboration with `refine`.

As a corollary, `TendsCAt.smul_sub_post`: propagation of convergence of scaled
differences under postcomposition, via integration on a segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {n m : ℕ∞ω}
  {f : ι → E → F} {f₀ : E → F} {x : E}

open Set MeasureTheory
noncomputable section
open Extensions

section Unit

local notation "I" => Icc (0 : ℝ) 1

private def pathIntegral : C(I, F) →L[ℝ] F := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hi (γ : C(I, F)) : IntervalIntegrable (fun t => γ (p t)) volume 0 1 :=
    (γ.continuous.comp continuous_projIcc).intervalIntegrable 0 1
  let L : C(I, F) →ₗ[ℝ] F :=
    { toFun := fun γ => ∫ t in (0 : ℝ)..1, γ (p t)
      map_add' := fun γ η => intervalIntegral.integral_add (hi γ) (hi η)
      map_smul' := fun c γ => intervalIntegral.integral_smul c (fun t => γ (p t)) }
  refine L.mkContinuous 1 fun γ => ?_
  have h : ‖L γ‖ ≤ ‖γ‖ * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => γ.norm_coe_le_norm _
  simpa only [sub_zero, abs_one, mul_one, one_mul] using h

private lemma pathIntegral_mkD {r : ℝ → F} (h : ContinuousOn r I) :
    pathIntegral (ContinuousMap.mkD (fun t : I => r t) 0) =
      ∫ t in (0 : ℝ)..1, r t := by
  rw [ContinuousMap.mkD_of_continuous (show Continuous (fun t : I => r t) from h.domRestrict)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change r (projIcc _ _ _ t) = r t
  rw [projIcc_of_mem _ ht]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma unit_slice_continuous {r : E × ℝ → F}
    (h : ∀ t ∈ I, ContinuousAt r (x, t)) :
    ContinuousOn (fun t => r (x, t)) I :=
  fun t ht => ((h t ht).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

lemma TendsCAt.integral_unit {r : ι → E × ℝ → F} {r₀ : E × ℝ → F}
    (h : ∀ t ∈ I, TendsCAt n l r r₀ (x, t)) (hn : n ≠ ω) :
    TendsCAt n l (fun i y => ∫ t in (0 : ℝ)..1, r i (y, t))
      (fun y => ∫ t in (0 : ℝ)..1, r₀ (y, t)) x := by
  let γ : C(I, ℝ) := ⟨_, continuous_subtype_val⟩
  refine ((TendsCAt.mkD (γ := γ) (fun t => h t t.property) hn).clm pathIntegral).congr ?_ ?_
  · have he : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ t ∈ I, ContinuousAt (r z.1) (z.2, t) := by
      refine isCompact_Icc.eventually_all fun t ht => ?_
      have := (h t ht).eventually_continuousAt
      rw [nhds_prod_eq] at this
      exact tendsto_prodAssoc.eventually this
    exact he.mono fun _ hz => pathIntegral_mkD (unit_slice_continuous hz)
  · have he : ∀ᶠ y in 𝓝 x, ∀ t ∈ I, ContinuousAt r₀ (y, t) :=
      isCompact_Icc.eventually_forall_of_forall_eventually
        fun t ht => (h t ht).eventually_continuousAt₀
    exact he.mono fun _ hy => pathIntegral_mkD (unit_slice_continuous hy)

end Unit

section Interval

variable {a b : ι → E → ℝ} {a₀ b₀ : E → ℝ}
  {r : ι → E × ℝ → F} {r₀ : E × ℝ → F}

private lemma interp_mem (u v : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (v - u) * t + u ∈ uIcc u v := by
  rw [← segment_eq_uIcc, show (v - u) * t + u = AffineMap.lineMap u v t by
    rw [AffineMap.lineMap_apply_ring]; ring]
  exact lineMap_mem_segment ℝ u v ht

/-- Convergence of parameter-dependent interval integrals, allowing varying endpoints.
Only assumes local convergence at points on the limit integration interval. -/
lemma TendsCAt.integral (ha : TendsCAt n l a a₀ x) (hb : TendsCAt n l b b₀ x)
    (h : ∀ t ∈ uIcc (a₀ x) (b₀ x), TendsCAt n l r r₀ (x, t))
    (hn : n ≠ ω) :
    TendsCAt n l (fun i y => ∫ t in a i y..b i y, r i (y, t))
      (fun y => ∫ t in a₀ y..b₀ y, r₀ (y, t)) x := by
  have reparam (u v : ℝ) (p : ℝ → F) :
      ∫ t in u..v, p t = (v - u) • ∫ t in (0 : ℝ)..1, p ((v - u) * t + u) := by
    rw [intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add, mul_one, sub_add_cancel]
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (tendsCAt_fst.prodMk ((((hb.sub ha).fst' (y := t)).mul tendsCAt_snd).add ha.fst')).andThen
      (h _ (interp_mem _ _ ht))
  refine ((hb.sub ha).smul (TendsCAt.integral_unit hp hn)).congr ?_ ?_
  · exact .of_forall fun z => (reparam _ _ (fun t => r z.1 (z.2, t))).symm
  · exact .of_forall fun y => (reparam _ _ (fun t => r₀ (y, t))).symm

lemma Extensions.ContDiffAt.integral (ha : ContDiffAt ℝ n a₀ x) (hb : ContDiffAt ℝ n b₀ x)
    (h : ∀ t ∈ uIcc (a₀ x) (b₀ x), ContDiffAt ℝ n r₀ (x, t))
    (hn : n ≠ ω) :
    ContDiffAt ℝ n (fun y => ∫ t in a₀ y..b₀ y, r₀ (y, t)) x :=
  (TendsCAt.integral (l := pure ()) ha.tendsCAt hb.tendsCAt
    (fun t ht => (h t ht).tendsCAt) hn).contDiffAt

end Interval

section Secant

/-- Average derivative on a line segment. -/
def segDeriv (Φ : F → G) (u v : F) : F →L[ℝ] G :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ Φ (AffineMap.lineMap u v t)

lemma segDeriv_self [CompleteSpace G] (Φ : F → G) (u : F) :
    segDeriv Φ u u = fderiv ℝ Φ u := by
  simp [segDeriv]

lemma segDeriv_apply_sub [CompleteSpace G] {Φ : F → G} {u v : F}
    (h : ∀ z ∈ segment ℝ u v, ContDiffAt ℝ 1 Φ z) :
    segDeriv Φ u v (v - u) = Φ v - Φ u := by
  let q : ℝ → F := AffineMap.lineMap u v
  have hq (t : ℝ) : HasDerivAt q (v - u) t := AffineMap.hasDerivAt_lineMap
  have hp (t) (ht : t ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ 1 Φ (q t) := by
    rw [uIcc_of_le zero_le_one] at ht
    exact h _ (lineMap_mem_segment ℝ u v ht)
  have hc : ContinuousOn (fun t => fderiv ℝ Φ (q t)) (uIcc (0 : ℝ) 1) :=
    fun t ht => (((hp t ht).continuousAt_fderiv one_ne_zero).comp
      (hq t).continuousAt).continuousWithinAt
  unfold SmoothBranching.segDeriv
  rw [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ ∘ q)]
  · simp [q]
  · exact fun t ht => (hp t ht).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (hq t)
  · exact (hc.clm_apply continuousOn_const).intervalIntegrable

variable {g : ι → E → F} {g₀ : E → F}
  {Φ : ι → F → G} {Φ₀ : F → G}

lemma TendsCAt.segDeriv (hf : TendsCAt m l f f₀ x) (hg : TendsCAt m l g g₀ x)
    (hΦ : TendsCOn n l Φ Φ₀ (segment ℝ (f₀ x) (g₀ x)))
    (hm : m + 1 ≤ n) (hfin : m ≠ ω) :
    TendsCAt m l (fun i y => segDeriv (Φ i) (f i y) (g i y))
      (fun y => segDeriv Φ₀ (f₀ y) (g₀ y)) x := by
  unfold SmoothBranching.segDeriv
  refine .integral_unit (r := fun i p => fderiv ℝ (Φ i)
    (AffineMap.lineMap (f i p.1) (g i p.1) p.2))
    (r₀ := fun p => fderiv ℝ Φ₀ (AffineMap.lineMap (f₀ p.1) (g₀ p.1) p.2))
    (fun t ht => ?_) hfin
  have h := hΦ _ (lineMap_mem_segment ℝ _ _ ht)
  simp only [AffineMap.lineMap_apply_module'] at h ⊢
  exact ((tendsCAt_snd.smul ((hg.sub hf).fst' (y := t))).add hf.fst').andThen
    (h.fderiv_right hm)

lemma TendsCAt.eventually_segDeriv [CompleteSpace G] {u : F}
    (h : TendsCAt 1 l Φ Φ₀ u) :
    ∀ᶠ z in l ×ˢ 𝓝 (u, u),
      SmoothBranching.segDeriv (Φ z.1) z.2.1 z.2.2 (z.2.2 - z.2.1) =
        Φ z.1 z.2.2 - Φ z.1 z.2.1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp
    (h.eventually_contDiffAt le_rfl (by simp))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hb
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually ha,
    (tendsto_fst.comp tendsto_snd).eventually (Metric.ball_mem_nhds u hr),
    (tendsto_snd.comp tendsto_snd).eventually (Metric.ball_mem_nhds u hr)]
    with z ha h₁ h₂
  exact segDeriv_apply_sub fun _ hy => hab ha (hb ((convex_ball u r).segment_subset h₁ h₂ hy))

/-- Propagate convergence of normalized differences through a varying postcomposition.
The normalizer need not converge, and no lower bound is needed. -/
lemma TendsCAt.smul_sub_post [CompleteSpace G] {c : ι → ℝ} {d : E → F}
    (hf : TendsCAt m l f f₀ x) (hg : TendsCAt m l g f₀ x)
    (hd : TendsCAt m l (fun i y => c i • (g i y - f i y)) d x)
    (hΦ : TendsCAt n l Φ Φ₀ (f₀ x)) (hm : m + 1 ≤ n) (hfin : m ≠ ω) :
    TendsCAt m l (fun i y => c i • (Φ i (g i y) - Φ i (f i y)))
      (fun y => fderiv ℝ Φ₀ (f₀ y) (d y)) x := by
  have hs : TendsCOn n l Φ Φ₀ (segment ℝ (f₀ x) (f₀ x)) := by
    rw [segment_same]
    rintro _ rfl
    exact hΦ
  refine ((hf.segDeriv hg hs hm hfin).clm_apply hd).congr ?_ ?_
  · have hn : 1 ≤ n := le_add_self.trans hm
    filter_upwards [(tendsto_fst.prodMk (hf.prodMk hg).tendsto).eventually
      (hΦ.of_le hn).eventually_segDeriv] with ⟨i, y⟩ he
    rw [map_smul, he]
  · exact .of_forall fun y => by simp only [segDeriv_self]

end Secant
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
