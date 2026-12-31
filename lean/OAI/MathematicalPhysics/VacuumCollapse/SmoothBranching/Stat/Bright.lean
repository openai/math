module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.KernelBright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Enforcing brightness

Short-segment tests are available ubiquitously in all rescaled charts.
An application of the local criterion, on the vacuum side, gives the
desired witnesses uniformly over compact effective data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bright

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Render Cyl Coord Geometry
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open scoped Topology _root_.ContDiff

def scaled (g : Tensor) (j : ℤ) := met g ∘ dy j

def sh := {x : V 4 | rad x ∈ Icc (1 / 2) 3}

theorem shell : IsCompact sh :=
  (isCompact_rad_le 3).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ h => h.2

variable {x : V 4}

theorem shell_ne (hx : x ∈ sh) : x ≠ 0 := rad_pos_iff.mp ((by norm_num : (0:ℝ)<1 / 2).trans_le hx.1)

variable {g : Tensor} {j : ℤ}

theorem scaled_sliced (hg : Good g) (hx : x ≠ 0) : Sliced (scaled g j x) :=
  hg _ (mt (dy_eq_zero _).mp hx)

theorem scaled_metric (hg : Good g) (hc : IsCd 4 g) (hx : x ≠ 0) :
    IsMetricAt 4 (scaled g j) x := by
  refine ⟨?_, (eventually_ne_nhds hx).mono (fun _ hy => (scaled_sliced hg hy).isSymm),
    (scaled_sliced hg hx).det_ne⟩
  exact EAlg.mat.contDiff.contDiffAt.comp x
    ((hc.contDiffAt (mt (dy_eq_zero j).mp hx)).comp x (contDiff_dy j).contDiffAt)

theorem wrap {p : ℕ} (he : Echo p g) : scaled g j = scaled g (j%p) := by
  funext x
  refine congrArg EAlg.mat ?_
  have e := he.int_mul (j / p) (dy (j%p) x)
  rwa [←dy_add, mul_comm, Int.mul_ediv_add_emod] at e

def price (g : V 4 → Mat 4 4) (x : V 4) := max (jnorm 4 g x) ‖(g x)⁻¹‖

variable {μ : Album}

theorem joint (hm : μ.Good 4) (j : ℤ) :
    ContinuousOn (fun p : Par × V 4 =>
      (price (scaled (μ.g p.1) j) p.2, ‖ricci (scaled (μ.g p.1) j) p.2‖)) (μ.K ×ˢ sh) := by
  rintro ⟨a, x⟩ ⟨ha, hx⟩
  have cd {a} (ha : a ∈ μ.K) : IsCd 4 (μ.g a) := hm.cd ha
  have nz := shell_ne hx
  have conv : TendsCAt 4 (𝓝[μ.K] a) (fun p => scaled (μ.g p) j) (scaled (μ.g a) j) x :=
    ((contDiff_dy j).contDiffAt.tendsCAt.andThen
      (of_cdGauge_tendsto (hm.cd ha) (hm.g_cont ha) _ (mt (dy_eq_zero j).mp nz))).clm EAlg.mat
  have met {a y} (ha : a ∈ μ.K) (hy : y ≠ 0) : IsMetricAt 2 (scaled (μ.g a) j) y :=
    (scaled_metric (hm.good ha) (cd ha) hy).of_le (by decide)
  have r := Kernel.tendsto_ricci (conv.of_le (by decide)) (met ha nz)
    (eventually_prod_iff.mpr ⟨(· ∈ μ.K), self_mem_nhdsWithin, _, eventually_ne_nhds nz, fun {_} ha {_} hy => met ha hy⟩)
  rw [ContinuousWithinAt, nhdsWithin_prod_eq]
  exact (((conv.tendsto_jnorm le_rfl).max (conv.tendsto.matrix_inv (met ha nz).det_ne).norm).prodMk_nhds
    r.norm).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

variable {M : ℝ}

def zone (α : ℝ) := {x ∈ region α | rad x ∈ Icc 1 2}

theorem sub {α} : zone α ⊆ sh :=
  fun _ h => ⟨(by norm_num : (1:ℝ) / 2≤1).trans h.2.1, h.2.2.trans (by norm_num)⟩

structure Supply (α M D : ℝ) (f : V 4 → Mat 4 4) : Prop where
  cost : ∀ x ∈ sh, price f x ≤ D
  spot : ∀ x ∈ zone α, M⁻¹ ≤ ‖ricci f x‖ →
    ∃ y, D⁻¹ ≤ ‖ricci f y‖ ∧ Metric.ball y D⁻¹ ⊆ sh ∩ region α ∩ Metric.ball x M⁻¹

theorem margin {α} {y} (hy : y ∈ zone α) :
    ∀ᶠ D : ℝ in atTop, Metric.ball y D⁻¹ ⊆ sh ∩ region α := by
  have s : sh ∈ 𝓝 y := continuous_rad.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds ((by norm_num : (1:ℝ) / 2<1).trans_le hy.2.1) (hy.2.2.trans_lt (by norm_num)))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem s (isOpen_region.mem_nhds hy.1))
  exact (tendsto_inv_atTop_zero.eventually (ge_mem_nhds hr)).mono fun _ e =>
    (Metric.ball_subset_ball e).trans h

theorem fixed (hm : μ.Good 4) (hM : 0<M) (j : ℤ) :
    ∀ᶠ D : ℝ in atTop, ∀ a ∈ μ.K, Supply μ.α M D (scaled (μ.g a) j) := by
  have t := joint hm j
  have c := hm.compact.prod shell
  obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn t.fst
  have he : 0 < M⁻¹ / 2 := by positivity
  obtain ⟨d, hd, e⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous t.snd) _ he
  obtain ⟨u, hu, hf, hcov⟩ := totallyBounded_iff_subset.mp
    (shell.totallyBounded.subset (sub (α:=μ.α))) _ (Metric.dist_mem_uniformity (lt_min hd he))
  have interior : ∀ᶠ D : ℝ in atTop, ∀ y ∈ u, Metric.ball y D⁻¹ ⊆ sh ∩ region μ.α :=
    hf.eventually_all.mpr fun _ hy => margin (hu hy)
  filter_upwards [eventually_ge_atTop C, tendsto_inv_atTop_zero.eventually (ge_mem_nhds he), interior]
    with D hD hD' hi a ha
  constructor
  · intro x hx
    exact (le_abs_self _).trans ((hC (a, x) ⟨ha, hx⟩).trans hD)
  · intro x hx hb
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨hd', he'⟩ := lt_min_iff.mp (show dist x y < _ from hxy)
    refine ⟨y, hD'.trans ?_, fun w hw => ⟨hi y hy hw, ?_⟩⟩
    · have dif := e (a, x) ⟨ha, sub hx⟩ (a, y) ⟨ha, sub (hu hy)⟩
        (by rw [Prod.dist_eq, max_lt_iff, dist_self]; exact ⟨hd, hd'⟩)
      rw [Real.dist_eq, abs_lt] at dif
      dsimp only at dif
      linarith only [dif.2, hb]
    · exact (dist_triangle w y x).trans_lt (by
        rw [dist_comm y]
        simpa only [add_halves] using add_lt_add ((Metric.mem_ball.mp hw).trans_le hD') he')

theorem uniform (hm : μ.Good 4) (hM : 0<M) :
    ∀ᶠ D : ℝ in atTop, ∀ (j:ℤ), ∀ a ∈ μ.K, Supply μ.α M D (scaled (μ.g a) j) := by
  have e : ∀ᶠ D : ℝ in atTop, ∀ j ∈ Ico (0:ℤ) μ.p, ∀ a ∈ μ.K,
      Supply μ.α M D (scaled (μ.g a) j) :=
    (finite_Ico ..).eventually_all.mpr fun j _ => fixed hm hM j
  have hp : (0:ℤ)<μ.p := by exact_mod_cast hm.hp
  filter_upwards [e] with D h j a ha
  rw [wrap (hm.echo ha)]
  exact h _ ⟨Int.emod_nonneg j hp.ne', Int.emod_lt_of_pos j hp⟩ a ha

theorem vac_scaled [EAlg.GeometryAPI] {α} (hg : Good g) (hc : IsCd 4 g) (hv : Vac α g)
    (hx : x ∈ region α) : ricci (scaled g j) x = 0 := by
  change ricci (fun y => met g ((2 ^ j:ℝ) • y)) x = 0
  rw [ricci_comp_smul, ←dy,
    hv.ricci hg (hc.of_le (by decide)) ((dy_mem_region j).mpr hx), smul_zero]

theorem center_far (hm : 2 ≤ M) (h : 1 ≤ rad x) {w} (hw : w ∈ Metric.ball x M⁻¹) : w ≠ 0 := by
  rintro rfl
  rw [Metric.mem_ball, dist_zero_left] at hw
  have q := rad_le x
  norm_num at q
  have e := hw.trans_le (inv_anti₀ (by norm_num) hm)
  rw [show (4:ℝ)=2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at q
  linarith

public theorem provider [EAlg.GeometryAPI] [KillingAPI] [Kernel.LocalBrightAPI] : BrightAPI where
  upgrade := by
    obtain ⟨i, crit⟩ := Kernel.LocalBrightAPI.finite
    refine ⟨i, ?_⟩
    intro n hn μ hm M hM
    have m0 : 0<M := by positivity
    have four := hm.of_le hn
    obtain ⟨D, hD, h3, hM', hi⟩ := ((uniform four m0).and ((eventually_ge_atTop 3).and
      ((eventually_ge_atTop M).and (eventually_ge_atTop (i:ℝ))))).exists
    refine ⟨D, hM', ?_⟩
    intro k m hk hm' v h
    refine ⟨h.mono m0 hM', ?_⟩
    intro a ha j z hz hrad hb
    have pack := hD j a ha
    obtain ⟨y, hy, q⟩ := pack.spot z ⟨hz, hrad⟩ hb
    have lo := inv_anti₀ (by positivity) h.large.le
    have sub := (Metric.ball_subset_ball lo).trans q
    have cd : IsCd 4 (v.h a) := (h.of_le hk le_rfl).cd ha
    have metric {w} (hw : w ≠ 0) : IsMetricAt 4 (scaled (v.h a) j) w :=
      scaled_metric (h.good ha) cd hw
    have small : NoHomothety (scaled (v.h a) j) (Metric.ball y v.s.K⁻¹) := by
      refine crit (h.scale.mono hm') (hi.trans h.large.le) (lo.trans hy) ?_
      intro w hw
      obtain ⟨⟨he, hr⟩, _⟩ := sub hw
      have nz := shell_ne he
      have cost := max_le_iff.mp (show max _ _ ≤ _ from (pack.cost w he).trans h.large.le)
      refine ⟨scaled_sliced (hm.good ha) nz, scaled_sliced (h.good ha) nz,
        (scaled_metric (hm.good ha) (four.cd ha) nz).contDiffAt, (metric nz).contDiffAt,
        cost.1, cost.2, vac_scaled (h.good ha) cd (h.vac ha) hr, ?_⟩
      exact h.test ha (r:=2 ^ j) (by positivity)
        ⟨(inv_anti₀ (by norm_num) (hM.trans hM')).trans ((by norm_num : (2:ℝ)⁻¹ ≤ 1 / 2).trans he.1),
          he.2.trans h3⟩
    exact small.larger Metric.isOpen_ball ⟨y, Metric.mem_ball_self (inv_pos.mpr h.scale.K_pos)⟩
      Metric.isOpen_ball (convex_ball ..).isPreconnected
      (fun _ hw => (metric (center_far hM hrad.1 hw)).of_le (by decide))
      (fun _ hw => (sub hw).2)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Bright.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bright
