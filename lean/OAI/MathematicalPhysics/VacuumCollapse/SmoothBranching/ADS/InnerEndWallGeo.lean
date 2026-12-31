module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.InnerEndMeetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Geodesics ending at the wall (ADm1.2)

Like the energy argument in the text; we use a convexified defining function
to construct the multiplier directly. Thus despite “timelike multiplier argument”
in `WallGeoAPI` (referring to ADm1.2), the multiplier here is spacelike.
Along a causal geodesic ending at wall
point `x`, take

* `z` = conformal factor;
* `b(y) = a z(y) + |y - x|²/2` in any chart, `a` small positive;
* momentum `E = z⁻² b'`.

Then `E'` is the Hessian of `b` (in the compactification) over `z²`, minus
the conserved signed squared norm times `db(grad z) / z`. So `E` is increasing,
with derivative even bounded away from zero for timelike geodesics. Hence
`b' ≥ -C b²`: reaching zero requires infinite affine time. Consequently the
geodesic is null (otherwise `E` becomes positive).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section
section
namespace WallGeo

open Set Filter Topology Coord
open scoped ContDiff Matrix

/-! ### End inequalities -/

lemma slope {I : Set ℝ} (hi : I.OrdConnected) (hn : I.Nonempty) {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ᶠ t in upperEnd I, ∃ d, HasDerivAt f d t ∧ c ≤ d) :
    ∃ A : ℝ, ∀ᶠ t in upperEnd I, c * t - A ≤ f t := by
  obtain ⟨s, hs, h⟩ := (eventually_upperEnd hn).mp hf
  have hd (t) (ht : t ∈ I ∩ Ici s) : DifferentiableAt ℝ f t ∧ c ≤ deriv f t := by
    obtain ⟨_, hd, hle⟩ := h t ht.1 ht.2
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ hle⟩
  refine ⟨c * s - f s, ?_⟩
  filter_upwards [upperEnd_mem I, upperEnd_ge hs] with t ht hst
  have hci : Convex ℝ (I ∩ Ici s) := hi.convex.inter (convex_Ici _)
  have hle := hci.mul_sub_le_image_sub_of_le_deriv
    (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).1.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).2) s ⟨hs, self_mem_Ici⟩ t ⟨ht, hst⟩ hst
  linarith only [hle]

lemma end_ineq {I : Set ℝ} (hi : I.OrdConnected) (h0 : 0 ∈ I)
    {b z E : ℝ → ℝ} {a n : ℝ} (ha : 0 < a) (hn : n ≤ 0)
    (lim : Tendsto b (upperEnd I) (𝓝 0))
    (h : ∀ᶠ t in upperEnd I,
      0 < z t ∧ a * z t ≤ b t ∧
      HasDerivAt b (z t ^ 2 * E t) t ∧
      ∃ d, HasDerivAt E d t ∧ -n ≤ d) :
    n = 0 ∧ Ici 0 ⊆ I := by
  have hn' : I.Nonempty := ⟨_, h0⟩
  have := upperEnd_neBot hn'
  have hinv : Tendsto (fun t => a^2 * (b t)⁻¹) (upperEnd I) atTop :=
    (tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨lim, h.mono fun _ ht => (mul_pos ha ht.1).trans_le ht.2.1⟩).const_mul_atTop
        (sq_pos_of_pos ha)
  -- With E bounded below by -C, the reciprocal has derivative bounded above by C/a².
  have step {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᶠ t in upperEnd I, -C ≤ E t) (r : ℝ) :
      ∃ t ∈ I, r < C * t := by
    obtain ⟨A, hA⟩ := slope hi hn' (c := -C) (f := fun t => -(a^2 * (b t)⁻¹)) (by
      filter_upwards [h, hc] with t ht he
      obtain ⟨hz, hb, hd, _⟩ := ht
      have bp := (mul_pos ha hz).trans_le hb
      refine ⟨_, ((hd.inv bp.ne').const_mul _).neg, ?_⟩
      rw [← mul_div_assoc, ← neg_div]
      apply (le_div_iff₀ (sq_pos_of_pos bp)).mpr
      calc
        _ ≤ -C * (a * z t)^2 :=
          mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (mul_pos ha hz).le hb _) (neg_nonpos.mpr hC)
        _ ≤ E t * (a * z t)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
        _ = _ := by ring)
    obtain ⟨t, h1, h2, h3⟩ := ((upperEnd_mem I).and
      (hA.and (hinv.eventually (eventually_gt_atTop (r + A))))).exists
    exact ⟨t, h1, by linarith only [h2, h3]⟩
  obtain ⟨A, hA⟩ := slope hi hn' (h.mono fun _ ht => ht.2.2.2)
  have late (r : ℝ) : ∃ t ∈ I, r < t := by
    obtain ⟨t, ht, hrt⟩ := step (le_max_left 0 A) (by
      filter_upwards [hA, upperEnd_ge h0] with t ht ht0
      linarith only [ht, mul_nonneg (neg_nonneg.mpr hn) ht0, le_max_right 0 A]) (max 0 A * r)
    exact ⟨t, ht, lt_of_mul_lt_mul_left hrt (le_max_left _ _)⟩
  refine ⟨?_, fun r hr => ?_⟩
  · by_contra hne
    have hp := neg_pos.mpr (hn.lt_of_ne hne)
    obtain ⟨s, hs, hsA⟩ := late (A / -n)
    obtain ⟨t, _, ht⟩ := step (C := 0) le_rfl (by
      filter_upwards [hA, upperEnd_ge hs] with u hu hsu
      have hle := (div_le_iff₀ hp).mp (hsA.le.trans hsu)
      linarith only [hu, hle]) 0
    exact lt_irrefl _ (by simpa only [zero_mul] using ht : (0 : ℝ) < 0)
  · obtain ⟨t, ht, hrt⟩ := late r
    exact hi.out h0 ht ⟨hr, hrt.le⟩

/-! ### A convex barrier -/

section Barrier

variable (h : V 4 → Mat 4 4) (z : V 4 → ℝ) (x : V 4) (a : ℝ)

def b (y : V 4) : ℝ :=
  a * z y + (y - x) ⬝ᵥ (y - x) / 2

def L (y : V 4) : V 4 →L[ℝ] ℝ :=
  a • fderiv ℝ z y + dotProductB (y - x)

def DL (y : V 4) : V 4 →L[ℝ] V 4 →L[ℝ] ℝ :=
  a • fderiv ℝ (fderiv ℝ z) y + dotProductB

/-- Hessian in compact metric. -/
def H (y v : V 4) : ℝ :=
  DL z a y v v - L z x a y (christApply h y v v)

lemma H_smul (y v : V 4) (c : ℝ) :
    H h z x a y (c • v) = c ^ 2 * H h z x a y v := by
  simp only [H, christApply_smul_left, christApply_smul_right, map_smul,
    smul_apply, smul_eq_mul]
  ring

lemma dot_nonneg (v : V 4) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma b_ge (y : V 4) : a * z y ≤ b z x a y :=
  le_add_of_nonneg_right (div_nonneg (dot_nonneg _) zero_le_two)

variable {h z x}
variable {y : ℝ → V 4} {t : ℝ} {v : V 4}

lemma deriv_b (hy : HasDerivAt y v t) (hz : DifferentiableAt ℝ z (y t)) :
    HasDerivAt (b z x a ∘ y) (L z x a (y t) v) t := by
  have hd := hy.sub_const x
  have hq := ((dotProductB.hasFDerivAt.comp_hasDerivAt t hd).clm_apply (F := V 4) (G := ℝ) hd).div_const 2
  simp only [Function.comp_apply, dotProductB_apply] at hq
  refine (((hz.hasFDerivAt.comp_hasDerivAt t hy).const_mul a).add hq).congr_deriv ?_
  simp only [L, add_apply, smul_apply, dotProductB_apply, dotProduct_comm v, smul_eq_mul]
  ring

lemma deriv_L (hy : HasDerivAt y v t) (hz : ContDiffAt ℝ 2 z (y t)) :
    HasDerivAt (fun s => L z x a (y s)) (DL z a (y t) v) t := by
  have hf := ((hz.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t hy
  exact (hf.const_smul a).add (dotProductB.hasFDerivAt.comp_hasDerivAt t (hy.sub_const x))

lemma cont_L {p : ℝ × V 4} (hz : ContDiffAt ℝ 2 z p.2) :
    ContinuousAt (fun q => L z x q.1 q.2) p :=
  (continuousAt_fst.smul ((hz.continuousAt_fderiv (by decide)).comp continuousAt_snd)).add
    (dotProductB.continuous.continuousAt.comp (continuousAt_snd.sub continuousAt_const))

lemma cont_DL {p : ℝ × V 4} (hz : ContDiffAt ℝ 2 z p.2) :
    ContinuousAt (fun q => DL z q.1 q.2) p :=
  (continuousAt_fst.smul (((hz.fderiv_right (m := 1)
    le_rfl).continuousAt_fderiv one_ne_zero).comp continuousAt_snd)).add continuousAt_const

lemma cont_H {p : (ℝ × V 4) × V 4}
    (hh : IsMetricAt 1 h p.1.2) (hz : ContDiffAt ℝ 2 z p.1.2) :
    ContinuousAt (fun q => H h z x q.1.1 q.1.2 q.2) p := by
  have hc : ContinuousAt (fun q => christApply h q.1.2 q.2 q.2) p :=
    (hh.christApply_contDiffAt (f := fun q : (ℝ × V 4) × V 4 => q.1.2) (x := p)
      (s := 0) (by simp) contDiffAt_fst.snd contDiffAt_snd contDiffAt_snd).continuousAt
  exact ((((cont_DL (p := p.1) hz).comp continuousAt_fst).clm_apply
    continuousAt_snd).clm_apply continuousAt_snd).sub
    (((cont_L (x := x) (p := p.1) hz).comp continuousAt_fst).clm_apply hc)

lemma convex_barrier (hh : IsMetricAt 1 h x) (hz : ContDiffAt ℝ 2 z x) :
    ∃ a, 0 < a ∧ ∀ᶠ y in 𝓝 x, ∀ v, 0 ≤ H h z x a y v := by
  have hs : ∀ᶠ p in 𝓝 ((0 : ℝ), x), ∀ v ∈ Metric.sphere 0 1, 0 < H h z x p.1 p.2 v := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun v hv => ?_
    have vn : v ≠ 0 := by rintro rfl; simp at hv
    apply (cont_H hh hz).eventually
    apply eventually_gt_nhds
    simpa [H, L, DL, dotProductB_apply] using
      (dot_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp vn)
  rw [nhds_prod_eq] at hs
  obtain ⟨a, ha, he⟩ :=
    ((eventually_mem_nhdsWithin).and (hs.curry.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  refine ⟨a, ha, he.mono fun y hy v => ?_⟩
  by_cases hv : v = 0
  · simpa [hv] using (H_smul h z x a y v 0).symm.le
  have hsph : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_contra! hneg
  have hpos : 0 < H h z x a y (‖v‖⁻¹ • v) := hy _ hsph
  rw [H_smul] at hpos
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le).not_gt hpos

end Barrier

/-! ### Energy along a chart geodesic -/

section Energy
open SmoothBranching.Extensions

variable {h g : V 4 → Mat 4 4} {z : V 4 → ℝ} {x : V 4} {a n : ℝ}

lemma good_sign (hh : IsMetricAt 1 h x) (hz : ContDiffAt ℝ 2 z x)
    (ha : 0 < a) (hx : z x = 0) (hp : 0 < fderiv ℝ z x (gradUp h z x)) :
    ∀ᶠ y in 𝓝 x, z y < L z x a y (gradUp h z y) := by
  have hg : ContDiffAt ℝ 1 (gradUp h z) x :=
    (hh.contDiffAt.matrix_inv hh.det_ne).matrix_mulVec
      (contDiffAt_pi.mpr fun i => hz.pd i le_rfl)
  have hc : ContinuousAt (L z x a) x :=
    (cont_L (x := x) (p := (a, x)) hz).comp (continuousAt_const.prodMk continuousAt_id)
  apply hz.continuousAt.eventually_lt (hc.clm_apply hg.continuousAt)
  simpa [L, smul_eq_mul, hx] using mul_pos ha hp

variable [ConformalAPI]
variable {y v : ℝ → V 4} {t : ℝ}

def energy (z : V 4 → ℝ) (x : V 4) (a : ℝ) (y v : ℝ → V 4) (t : ℝ) : ℝ :=
  L z x a (y t) (v t) / z (y t) ^ 2

lemma deriv_energy (hh : IsMetricAt 1 h (y t)) (hg : IsMetricAt 1 g (y t))
    (hz : ContDiffAt ℝ 2 z (y t)) (hp : 0 < z (y t))
    (he : ∀ᶠ u in 𝓝 (y t), h u = z u ^ 2 • g u)
    (hy : HasDerivAt y (v t) t)
    (hv : HasDerivAt v (- christApply g (y t) (v t) (v t)) t)
    (hn : bil (g (y t)) (v t) (v t) = n) :
    HasDerivAt (energy z x a y v)
      (H h z x a (y t) (v t) / z (y t) ^ 2 +
        -n * (L z x a (y t) (gradUp h z (y t)) / z (y t))) t := by
  have hd := (hz.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hy
  refine (((deriv_L (x := x) a hy hz).clm_apply (F := V 4) (G := ℝ) hv).div
    (hd.pow 2) (pow_ne_zero _ hp.ne')).congr_deriv ?_
  have hc := hh.conformal_christApply hg (hz.of_le (by decide)) hp.ne' he (v t) (v t)
  have hc' := congrArg (L z x a (y t)) hc
  rw [he.self_of_nhds, smul_bil, hn] at hc'
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hc'
  simp only [Function.comp_apply, map_neg, H, Pi.pow_apply]
  norm_num
  field_simp
  linear_combination hc'

lemma end_geo {I : Set ℝ} (hi : I.OrdConnected) (h0 : 0 ∈ I)
    (hh : IsMetricAt 1 h x) (hz : ContDiffAt ℝ 2 z x)
    (hx : z x = 0) (hp : 0 < fderiv ℝ z x (gradUp h z x))
    (hn : n ≤ 0) (lim : Tendsto y (upperEnd I) (𝓝 x))
    (path : ∀ᶠ t in upperEnd I,
      IsMetricAt 1 g (y t) ∧ 0 < z (y t) ∧
      (∀ᶠ u in 𝓝 (y t), h u = z u ^ 2 • g u) ∧
      HasDerivAt y (v t) t ∧ HasDerivAt v (- christApply g (y t) (v t) (v t)) t ∧
      bil (g (y t)) (v t) (v t) = n) :
    n = 0 ∧ Ici 0 ⊆ I := by
  obtain ⟨a, ha, hH⟩ := convex_barrier hh hz
  have hb : ContinuousAt (b z x a) x := by
    have hd := (continuousAt_id (x := x)).sub (continuousAt_const (y := x))
    exact (continuousAt_const.mul hz.continuousAt).add
      (((dotProductB.continuous.continuousAt.comp hd).clm_apply hd).div_const _)
  refine end_ineq (z := z ∘ y) (E := energy z x a y v) (b := b z x a ∘ y)
    hi h0 ha hn ?_ ?_
  · have hb0 : b z x a x = 0 := by simp [b, hx]
    rw [← hb0]
    exact hb.tendsto.comp lim
  filter_upwards [path, lim.eventually (hh.eventually (by decide)),
    lim.eventually (hz.eventually (by decide)), lim.eventually hH,
    lim.eventually (good_sign hh hz ha hx hp)] with t ht hht hzt hHt hpt
  obtain ⟨hg, ht, he, hy, hv, hnt⟩ := ht
  refine ⟨ht, b_ge z x a (y t), ?_, _, deriv_energy hht hg hzt ht he hy hv hnt, ?_⟩
  · rw [Function.comp_apply, energy, mul_div_cancel₀ _ (pow_ne_zero _ ht.ne')]
    exact deriv_b a hy (hzt.differentiableAt (by decide))
  exact le_add_of_nonneg_of_le (div_nonneg (hHt _) (sq_nonneg _))
    (le_mul_of_one_le_right (neg_nonneg.mpr hn) ((one_le_div ht).mpr hpt.le))

end Energy

/-! ### Express in a chart at the endpoint -/

variable {M : Mfd 4} {g h : Lor M} {U : Set M} {x : M}

section Limits

variable [ConformalAPI] [ConnectAPI] [Lor.GeoAPI]

/-- Hypotheses for chart argument. -/
structure Data (g h : Lor M) (U : Set M) (x : M) (z : M → ℝ) : Prop where
  phys : g.Regular 2 U
  ext : M.IsMetricAt 1 h.mat x
  cd : CdAt M line 2 z x
  zero : z x = 0
  normal : 0 < fderiv ℝ (z ∘ (M.chart x).symm) (M.chart x x) (M.gradUp h.mat z x)
  pos : ∀ y ∈ U, 0 < z y
  conf : ∀ y ∈ U, h.mat y = z y ^ 2 • g.mat y

variable {p : Tangent M} {z : M → ℝ}

lemma upper (d : Data g h U x z) (pc : g.normSq p ≤ 0) (hp : p.base ∈ U)
    (lim : Tendsto (g.pos U p) (upperEnd (g.life U p)) (𝓝 x)) :
    g.normSq p = 0 ∧ Ici 0 ⊆ g.life U p := by
  let e := M.chart x
  have ex := M.mem x
  have hz0 : (z ∘ e.symm) (e x) = 0 :=
    (congrArg z (e.left_inv ex)).trans d.zero
  let v := fun t => jac M (flat 4) e (g.pos U p t) *ᵥ (g.flow U p t).vec
  refine end_geo (g := M.inChart g.mat e) (v := v) (y := e ∘ g.pos U p)
    (g.life_ordConnected U p) (d.phys.lives_zero hp)
    (d.ext.chart ex) (d.cd.linear_target x ex) hz0 d.normal pc
    ((e.continuousAt ex).tendsto.comp lim) ?_
  filter_upwards [upperEnd_mem _, lim.eventually (e.open_source.eventually_mem ex)]
    with t ht et
  change g.Lives U p t at ht
  have hu := ht.pos_mem
  have hm := (d.phys.isMetricAt hu).of_le (show 1 ≤ (2 : ℕ∞ω) from by decide)
  have hd := ((ConnectAPI.hasCov_chart_iff hm (d.phys.reg₂.isChart x) et).mp
    (d.phys.geoOn_flow p t ht)).2
  rw [Matrix.mulVec_zero, ConnectAPI.hasCov_flat_iff, zero_sub] at hd
  have ho := (d.phys.isOpen_life p).mem_nhds ht
  refine ⟨hm.chart et, ?_, ?_, hd.1.hasDerivAt ho, hd.2.hasDerivAt ho, ?_⟩
  · exact (d.pos _ hu).trans_eq (congrArg z (e.left_inv et)).symm
  · filter_upwards [(e.tendsto_symm et).eventually (d.phys.isOpen.eventually_mem hu)] with y hy
    unfold Mfd.inChart Mfd.pullback
    rw [d.conf _ hy, smul_pull]
    rfl
  · exact (Mfd.bil_inChart (M.isChart x) et _ _ _).trans (ht.normSq_flow d.phys)

omit [ConformalAPI] [ConnectAPI] in
lemma limit_neg (hg : g.Regular 2 U)
    (lim : Tendsto (g.pos U p) (lowerEnd (g.life U p)) (𝓝 x)) :
    Tendsto (g.pos U (-p)) (upperEnd (g.life U (-p))) (𝓝 x) := by
  have hi : (fun t => -t) '' g.life U (-p) = g.life U p := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hg.lives_neg.mp hs
    · intro ht
      exact ⟨_, hg.lives_neg.mpr (by rw [neg_neg]; exact ht), neg_neg t⟩
  have hneg : Tendsto (fun t => -t) (upperEnd (g.life U (-p))) (lowerEnd (g.life U p)) := by
    rw [← hi, lowerEnd_image_anti (fun _ _ _ _ => neg_le_neg)]
    exact le_rfl
  refine (lim.comp hneg).congr' ?_
  filter_upwards [upperEnd_mem _] with t ht
  exact (congrArg Tangent.base ((hg.lives_neg.mp ht).flow_neg hg)).symm

lemma lower (d : Data g h U x z) (pc : g.normSq p ≤ 0) (hp : p.base ∈ U)
    (lim : Tendsto (g.pos U p) (lowerEnd (g.life U p)) (𝓝 x)) :
    g.normSq p = 0 ∧ Iic 0 ⊆ g.life U p := by
  have l := limit_neg d.phys lim
  have he : g.normSq (-p) = g.normSq p := by
    simp [Lor.normSq, bil, Matrix.mulVec_neg]
  obtain ⟨hn, hs⟩ := upper d (he.trans_le pc) hp l
  refine ⟨he.symm.trans hn, fun t ht => ?_⟩
  have hl : -t ∈ g.life U (-p) := hs (show 0 ≤ -t from neg_nonneg.mpr ht)
  simpa only [Lor.mem_life, neg_neg] using d.phys.lives_neg.mp hl

end Limits

variable {W : Wall M} {D : Set M} {k : ℕ∞ω}

lemma data (hd : W.Dirichlet k D) (hu : IsOpen U) (hs : U ⊆ interior D) (hx : x ∈ W.face D) :
    Data W.g W.h U x W.Ω where
  phys := (hd.phys.of_le hd.low).mono hu hs
  ext := (hd.isMetricAt hx.1).of_le hd.one_le
  cd := (hd.cdNear.cdAt hx.1).of_le hd.low
  zero := hx.2
  normal := by
    have d (v) :
        (jac M line W.Ω x *ᵥ v) 0 = fderiv ℝ (W.Ω ∘ (M.chart x).symm) (M.chart x x) v := by
      rw [jac_eq_fderiv_chart, linCL_symm_mulVec]
      rfl
    have e : (fun i => pd i (W.Ω ∘ (M.chart x).symm) (M.chart x x)) = jac M line W.Ω x 0 := by
      ext i
      rw [pd, ← d, Matrix.mulVec_single]
      simp
    rw [← d, Mfd.gradUp, Coord.gradUp, Mfd.inChart_center, e]
    exact hd.normal_pos hx
  pos _ hy := hd.pos (hs hy)
  conf y hy := by
    have hpos := hd.pos (hs hy)
    change W.h.mat y = _ • (W.g.cone y).g
    rw [W.g_cone hpos]
    exact (smul_inv_smul₀ (pow_ne_zero 2 hpos.ne') _).symm

public theorem wallGeo [ConformalAPI] [ConnectAPI] [Lor.GeoAPI] : WallGeoAPI where
  upper hd _ pc hp hu hs hx := upper (data hd hu hs hx) pc hp
  lower hd _ pc hp hu hs hx := lower (data hd hu hs hx) pc hp

/-! ## Meeting a Cauchy slice through physical points -/

section Meet

open Lor

variable [GeoAPI] [WallGeoAPI]

public lemma no_end (hd : W.Dirichlet k U)
    {p : Tangent M} (hp : p.base ∈ interior U) (ht : W.g.Time p)
    {l : Filter ℝ} (hl : l = upperEnd (W.g.life (interior U) p) ∨
                     l = lowerEnd (W.g.life (interior U) p)) :
    ∀ y ∈ U, ¬ Tendsto (W.g.pos (interior U) p) l (𝓝 y) := by
  intro y hy
  have hg := hd.phys.of_le hd.low
  have good := hg.good _ hp
  have hn : p.vec ≠ 0 := good.ne_zero ht
  rcases hd.dichotomy hy with hy | hy
  · exact hg.no_endpoint hp hn hl hy
  have neg : W.g.normSq p < 0 := good.neg ht
  intro lim
  apply neg.ne
  rcases hl with rfl | rfl
  · exact (WallGeoAPI.upper hd hn neg.le hp isOpen_interior Subset.rfl hy lim).1
  · exact (WallGeoAPI.lower hd hn neg.le hp isOpen_interior Subset.rfl hy lim).1

variable [PathTheory] [LimitAPI]

variable {σ : V 3 → M}

/-- Every timelike geodesic in a reflecting Cauchy development intersects
the physical initial slice. -/
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Whole.geodesic_meets
    (h : W.Whole U σ) {p : Tangent M} (hx : p.base ∈ interior U) (hp : W.g.Time p) :
    ∃ t ∈ W.g.life (interior U) p, W.g.pos (interior U) p t ∈ σ '' interior disk := by
  have hd := h.toDirichlet
  have hg := hd.phys.of_le hd.low
  have same : W.g.SameCones W.h := ⟨rfl, W.g_causal⟩
  have hc := h.cauchy
  rw [← same.cauchy] at hc
  have hp' : W.g.IsCausal p := (hg.good _ hx).causal_of_time hp
  obtain ⟨f, line, -, ran, -⟩ := LimitAPI.reparam_line
    (hg.causalOn_pos hp') (W.g.life_ordConnected ..) (mapsTo_pos.mono_right interior_subset)
    (hg.lives_zero hx)
    (no_end hd hx hp (.inl rfl))
    (no_end hd hx hp (.inr rfl))
  obtain ⟨t, z, hz, he⟩ := hc.meets line
  have hl : W.g.Lives (interior U) p (f t) := ran.subset (mem_range_self t)
  refine ⟨f t, hl, z, mem_interior_disk.mpr ?_, he⟩
  apply lt_of_le_of_ne (mem_disk.mp hz)
  intro e
  have pos : 0 < W.Ω (σ z) := by rw [he]; exact hd.pos hl.pos_mem
  exact pos.ne' (h.span.toFace ⟨z, rad_eq_one.mp e⟩)

lemma meet (h : W.Whole U σ) (hx : x ∈ interior U) :
    let S := σ '' disk
    ∃ z ∈ interior disk,
      (x ∈ W.h.past U S → x = σ z ∨ W.g.Chron (interior U ∩ W.h.past U S) x (σ z)) ∧
      (x ∈ W.h.future U S → x = σ z ∨ W.g.Chron (interior U ∩ W.h.future U S) (σ z) x) := by
  intro S
  have same : W.g.SameCones W.h := ⟨rfl, W.g_causal⟩
  rw [← same.past, ← same.future]
  have hc : W.g.Cauchy U S := by rw [same.cauchy]; exact h.cauchy
  have hg := h.phys.of_le h.low
  obtain ⟨v, hv⟩ := (hg.good _ hx).exists_time
  let p : Tangent M := ⟨x, v⟩
  have hp : W.g.Time p := hv
  have hp' : W.g.IsCausal p := (hg.good _ hx).causal_of_time hv
  obtain ⟨t, hl, z, hz, e⟩ := h.geodesic_meets hx hp
  change W.g.Lives _ _ _ at hl
  have hy : W.g.pos (interior U) p t ∈ S := ⟨z, interior_subset hz, e⟩
  refine ⟨z, hz, ?_⟩
  rw [e]
  constructor
  · rintro ⟨w, hw, hxw⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (hc.acausal hy hw ((hl.causal_past hg hp' ht).mono interior_subset) hxw).symm
    · exact .inr ((hl.chron hg hp ht).restrict hg.toGoodOn fun _ _ h =>
        ⟨h.left_mem, _, hy, h.mono interior_subset⟩)
  · rintro ⟨w, hw, hwx⟩
    rcases le_or_gt 0 t with ht | ht
    · have h := (hl.causal hg hp' ht).mono interior_subset
      exact .inl (((hc.acausal hw hy hwx h).symm).trans (hc.acausal.eq hw hy (hwx.trans h)))
    · exact .inr ((hl.chron_past hg hp ht).restrict hg.toGoodOn fun _ h _ =>
        ⟨h.right_mem, _, hy, h.mono interior_subset⟩)

end Meet

public theorem meetAPI [Lor.GeoAPI] [WallGeoAPI] [Lor.PathTheory] [Lor.LimitAPI] :
    Wall.MeetAPI where
  meet_past h hx := by
    obtain ⟨z, hz, e, -⟩ := meet h hx.1
    exact ⟨z, hz, e hx.2⟩
  meet_future h hx := by
    obtain ⟨z, hz, -, e⟩ := meet h hx.1
    exact ⟨z, hz, e hx.2⟩

end WallGeo
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WallGeo.wallGeo SmoothBranching.ADS.WallGeo.meetAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
