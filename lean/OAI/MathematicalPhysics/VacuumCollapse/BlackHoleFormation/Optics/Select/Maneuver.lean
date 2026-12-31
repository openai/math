module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.OpticsSelectContact
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectScenario
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Steering on slices

The map from steering parameters to (threshold, address) is arranged to have
a particularly simple derivative at the center, a positive dilation in suitable
address chart. Consequently we steer addresses bi-Lipschitzly on horizontal slices.
We can also steer with threshold fixed, via the implicit function theorem. All
this persists under C¹ perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching SmoothBranching.Extensions

open scoped NNReal

lemma map_param (s : Bool) (q : V 2) :
    map (sph.param s) (𝓝 q) = 𝓝[shell] (sph.param s q) := by
  apply le_antisymm
  · exact tendsto_nhdsWithin_iff.mpr ⟨(sph.contDiff_param s 0).continuous.tendsto _,
      .of_forall fun _ => Peak.param_unit ..⟩
  · intro U hU
    obtain ⟨tp, sec⟩ := Peak.proj_near s q
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨_, sec.and (tp.eventually (mem_map.mp hU)), fun x ⟨⟨eq, hx⟩, hx'⟩ =>
      (eq hx') ▸ (show sph.param s (sph.proj s x) ∈ U from hx)⟩

private lemma via_chart (s : Bool) (q : V 2) (L : V 2 ≃L[ℝ] V 2) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ U ∈ 𝓝 (sph.param s q), ∀ D : Set (V 2), IsOpen D →
    ∀ a : V 2 → V 3, (∀ y ∈ D, a y ∈ U ∧ rad (a y) = 1) →
    ApproximatesLinearOn (sph.proj s ∘ a) L.toContinuousLinearMap D ε → Steering D a := by
  have pos := L.subsingleton_or_nnnorm_symm_pos.resolve_left (not_subsingleton _)
  obtain ⟨ε, hε, small⟩ := exists_between (inv_pos.mpr pos)
  have hd : sph.denom s (sph.param s q) ≠ 0 := by
    rw [sph.denom_param]; exact (sph.factor_pos _).ne'
  obtain ⟨P, S, hS, lipP⟩ := (sph.contDiffAt_proj s 1 hd).exists_lipschitzOnWith
  obtain ⟨Q, T, hT, lipQ⟩ := ((sph.contDiff_param s 1).contDiffAt (x := q)).exists_lipschitzOnWith
  obtain ⟨tp, sec⟩ := Peak.proj_near s q
  refine ⟨ε, hε, _, sec.and (inter_mem hS (tp hT)), ?_⟩
  intro D op a ha ap
  let f := sph.proj s ∘ a
  have e y (hy : y ∈ D) : sph.param s (f y) = a y := (ha y hy).1.1 (ha y hy).2
  refine ⟨fun y hy => (ha y hy).2, ?_, ?_⟩
  · obtain ⟨A, lipA⟩ : ∃ A, LipschitzWith A (D.domRestrict f) := ⟨_, ap.lipschitz⟩
    obtain ⟨B, lipB⟩ : ∃ B, AntilipschitzWith B (D.domRestrict f) :=
      ⟨_, ap.antilipschitz (.inr small)⟩
    obtain ⟨R, hR⟩ := exists_gt (max ((Q : ℝ) * A) ((B : ℝ) * P))
    obtain ⟨ra, rb⟩ := max_lt_iff.mp hR
    refine ⟨R, lt_of_le_of_lt (mul_nonneg Q.coe_nonneg A.coe_nonneg) ra, ?_⟩
    intro y hy z hz
    have p : dist (f y) (f z) ≤ P * dist (a y) (a z) :=
      lipP.dist_le_mul _ (ha y hy).1.2.1 _ (ha z hz).1.2.1
    have r := lipQ.dist_le_mul (f y) (ha y hy).1.2.2 (f z) (ha z hz).1.2.2
    rw [e y hy, e z hz] at r
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ra.le dist_nonneg)
      rw [mul_assoc]
      exact r.trans (mul_le_mul_of_nonneg_left
        (lipA.dist_le_mul ⟨y, hy⟩ ⟨z, hz⟩) Q.coe_nonneg)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right rb.le dist_nonneg)
      rw [mul_assoc]
      exact (lipB.le_mul_dist ⟨y, hy⟩ ⟨z, hz⟩).trans (mul_le_mul_of_nonneg_left p B.coe_nonneg)
  · intro y hy
    have mapf : map f (𝓝 y) = 𝓝 (f y) :=
      (ap.toOpenPartialHomeomorph _ _ (.inr small) op).map_nhds_eq hy
    have eq : sph.param s ∘ f =ᶠ[𝓝 y] a := Eventually.mono (op.mem_nhds hy) e
    rw [← map_congr eq, ← map_map, mapf, map_param, e y hy]

/-! ### Steering on a horizontal disk or a level set -/

private lemma vertical {d ε : ℝ} (lt : ε < d) (he : 0 ≤ ε)
    (u : V 2) (v : ℝ) (bound : ‖0 - d * v‖ ≤ ε * ‖(u, v)‖) :
    ‖(u, v)‖ = ‖u‖ := by
  change max ‖u‖ ‖v‖ = ‖u‖
  apply max_eq_left
  by_contra! hv
  have vv : ‖(u, v)‖ = ‖v‖ := max_eq_right hv.le
  rw [zero_sub, norm_neg, norm_mul, Real.norm_eq_abs d,
    abs_of_pos (he.trans_lt lt), vv] at bound
  exact bound.not_gt (mul_lt_mul_of_pos_right lt ((norm_nonneg u).trans_lt hv))

private lemma level_graph {d : ℝ} {ε : ℝ≥0} {f : V 2 × ℝ → ℝ} {D : Set (V 2 × ℝ)}
    (lt : ↑ε < d) (cd : ContDiffAt ℝ 1 f 0) (nb : D ∈ 𝓝 0)
    (ap : ApproximatesLinearOn f (d • ContinuousLinearMap.snd ℝ _ _) D ε) :
    ∃ r > 0, ∃ g : V 2 → ℝ, g 0 = 0 ∧ ContDiffOn ℝ 1 g (Metric.ball 0 r) ∧
      ∀ u ∈ Metric.ball 0 r, (u, g u) ∈ D ∧ f (u, g u) = f 0 := by
  let P := d • ContinuousLinearMap.snd ℝ (V 2) ℝ
  have inv : ((fderiv ℝ f 0).comp (ContinuousLinearMap.inr ..)).IsInvertible := by
    refine Peak.invertible ((injective_iff_map_eq_zero _).mpr ?_) rfl
    intro v hv
    change fderiv ℝ f 0 (0, v) = 0 at hv
    have hd := (cd.differentiableAt one_ne_zero).hasFDerivAt.sub P.hasFDerivAt
    have le := hd.le_of_lipschitzOn nb ap.lipschitzOnWith
    have z := vertical lt ε.coe_nonneg 0 v
      (hv ▸ (fderiv ℝ f 0 - P).le_of_opNorm_le le (0, v))
    rw [norm_zero, norm_eq_zero] at z
    exact congrArg Prod.snd z
  let g := cd.implicitFunction one_ne_zero inv
  have zero : g 0 = 0 := cd.implicitFunction_apply_self one_ne_zero inv
  have cg : ContDiffAt ℝ 1 g 0 := cd.contDiffAt_implicitFunction one_ne_zero inv
  have t := cg.continuousAt.tendsto
  rw [zero] at t
  obtain ⟨r, hr, b⟩ := Metric.eventually_nhds_iff.mp ((cg.eventually (by decide)).and
    (((tendsto_id.prodMk_nhds t).eventually (eventually_mem_set.mpr nb)).and
      (cd.eventually_apply_implicitFunction one_ne_zero inv)))
  exact ⟨r, hr, g, zero, fun u hu => (b hu).1.contDiffWithinAt, fun u hu => (b hu).2⟩

def dilation (d : ℝ) := d • (txCLE 2).symm.toContinuousLinearMap

lemma helm {ι : Type} {l : Filter ι}
    {C : ι → V 3 → ℝ} {A : ι → V 3 → V 3} {C₀ : V 3 → ℝ} {A₀ : V 3 → V 3}
    (hc : TendsCAt 1 l C C₀ 0) (ha : TendsCAt 1 l A A₀ 0)
    (hu : ∀ᶠ z in l ×ˢ 𝓝 0, rad (A z.1 z.2) = 1)
    {s : Bool} {q : V 2} (chart : A₀ 0 = sph.param s q)
    {d : ℝ} (pos : 0 < d)
    (response : fderiv ℝ (fun y => (C₀ y, sph.proj s (A₀ y))) 0 = dilation d) :
    ∃ S ∈ 𝓝 0, ∀ᶠ i in l, ∀ E ⊆ S, IsOpen E → 0 ∈ E → Helmed E (C i) (A i) := by
  let L := (Units.mk0 d pos.ne') • ContinuousLinearEquiv.refl ℝ (V 2)
  obtain ⟨δ, hδ, U, hU, via⟩ := via_chart s q L
  obtain ⟨ε, hε, small⟩ := exists_between (lt_min hδ (show 0 < (⟨_, pos.le⟩ : ℝ≥0) from pos))
  have le : (ε : ℝ) ≤ δ := (lt_min_iff.mp small).1.le
  have lt : (ε : ℝ) < d := (lt_min_iff.mp small).2
  have den : sph.denom s (A₀ 0) ≠ 0 := by
    rw [chart, sph.denom_param]
    exact (sph.factor_pos _).ne'
  have ap := (hc.prodMk (ha.post (sph.contDiffAt_proj s 1 den))).approximatesLinear
    (NNReal.coe_pos.mpr hε)
  rw [response] at ap
  obtain ⟨R, hR, ap⟩ := ap
  obtain ⟨I, hI, D, hD, ok⟩ := mem_prod_iff.mp
    ((ha.tendsto.eventually (chart ▸ hU)).and hu)
  have cd : ∀ᶠ i in l, ContDiffAt ℝ 1 (C i) 0 :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually (hc.eventually_contDiffAt le_rfl (by decide))
  refine ⟨_, inter_mem hD (Metric.closedBall_mem_nhds _ hR), ?_⟩
  filter_upwards [ap, hI, cd] with i approx mem cd E sub op zero
  let f := C i
  let a := A i
  let T (p : V 2 × ℝ) := tx p.2 p.1
  let S := T ⁻¹' E
  have tz : T 0 = 0 := tx_zero_zero
  have cT : ContDiff ℝ 1 T := contDiff_snd.tx contDiff_fst
  let Q := sph.proj s ∘ a ∘ T
  have bound {x y : V 2 × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
      ‖f (T x) - f (T y) - d * (x - y).2‖ ≤ ε * ‖x - y‖ ∧
      ‖Q x - Q y - L (x.1 - y.1)‖ ≤ ε * ‖x - y‖ := by
    have v := approx _ (sub hy).2 _ (sub hx).2
    have e : dilation d (T x - T y) = d • ((x - y).2, (x - y).1) := by
      rw [← tx_sub]
      exact congrArg (d • ·) ((txCLE 2).symm_apply_apply ((x - y).2, (x - y).1))
    have eq : ‖T x - T y‖ = ‖x - y‖ := by rw [← tx_sub, norm_tx]; exact max_comm _ _
    rw [e, eq, Prod.norm_def, max_le_iff] at v
    exact v
  have slice (I : Set (V 2)) (openI : IsOpen I) (g : V 2 → ℝ)
      (map : ∀ u ∈ I, (u, g u) ∈ S)
      (lip : ∀ u ∈ I, ∀ v ∈ I, ‖(u, g u) - (v, g v)‖ = ‖u - v‖) :
      Steering I (fun u => a (T (u, g u))) := by
    refine via _ openI _ (fun u hu => ok (a := (i, T (u, g u))) ⟨mem, (sub (map u hu)).1⟩) ?_
    intro u hu v hv
    have h := (bound (map u hu) (map v hv)).2
    rw [lip u hu v hv] at h
    exact h.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  constructor
  · refine slice _ (op.preimage (continuous_const.tx continuous_id')) _ (fun _ hu => hu) ?_
    simp [Prod.norm_def]
  · have sm : ContDiffAt ℝ 1 (f ∘ T) 0 :=
      (tz ▸ cd).comp _ cT.contDiffAt
    have nb : S ∈ 𝓝 0 := (cT.continuous.tendsto 0) (op.mem_nhds (by rwa [tz]))
    obtain ⟨r, hr, g, zg, cg, val⟩ :=
      level_graph lt sm nb (fun _ hx _ hy => (bound hx hy).1)
    simp only [Function.comp_apply, tz] at val
    refine ⟨r, hr, g, zg, cg, val, slice _ Metric.isOpen_ball g (fun u hu => (val u hu).1) ?_⟩
    intro u hu v hv
    have h := (bound (val u hu).1 (val v hv).1).1
    rw [(val u hu).2, (val v hv).2, sub_self] at h
    exact vertical lt ε.coe_nonneg (u - v) (g u - g v) h

/-- Preparing the three steering dimensions at a center where an observable on
the full parameter space has surjective derivative. -/
lemma tilt_response {N : ℕ} {f : V N → ℝ × V 2} {p : V N}
    (hs : Function.Surjective (fderiv ℝ f p)) :
    ∃ d > 0, ∃ B : V 3 →L[ℝ] V N, ‖B‖ ≤ 0.1 ∧
      fderiv ℝ (fun y => f (p + B y)) 0 = dilation d := by
  have hf : DifferentiableAt ℝ f p := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hs
    obtain ⟨x, he⟩ := hs (1,0)
    exact zero_ne_one (congrArg Prod.fst he)
  let S := (fderiv ℝ f p).toLinearMap
  obtain ⟨R, hR⟩ := S.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let L := (txCLE 2).symm.toContinuousLinearMap
  let B₀ := (LinearMap.toContinuousLinearMap R).comp L
  have t : Continuous (fun c : ℝ => ‖c • B₀‖) := (continuous_id.smul continuous_const).norm
  have ev : ∀ᶠ c : ℝ in 𝓝[>] 0, ‖c • B₀‖ ≤ 0.1 :=
    ((t.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (by norm_num))
  obtain ⟨c, hc : 0 < c, small⟩ := (eventually_mem_nhdsWithin.and ev).exists
  let B := c • B₀
  refine ⟨_, hc, B, small, ?_⟩
  have hb := B.hasFDerivAt (x := 0) |>.const_add p
  have hd : HasFDerivAt f (fderiv ℝ f p) (p + B 0) := by simpa using hf.hasFDerivAt
  calc
    _ = (fderiv ℝ f p).comp B := (hd.comp (f := fun y => p + B y) 0 hb).fderiv
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro y
      change S (c • R (L y)) = c • L y
      rw [map_smul]
      exact congrArg (c • ·) (LinearMap.congr_fun hR _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select
