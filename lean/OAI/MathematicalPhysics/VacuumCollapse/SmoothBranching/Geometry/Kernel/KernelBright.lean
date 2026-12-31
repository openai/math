module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Local exclusion of infinitesimal homotheties

Straight-line oscillation tests, vacuum at fine scale, and nonzero limiting
Ricci imply that no local symmetry (or homothety) of the fine metric
survives, even on a small ball.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Ultra _root_.Filter _root_.Set Coord
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open scoped Topology _root_.ContDiff

local notation "X" => V 4

/-- Finite local criterion on a kernel window. -/
class LocalBrightAPI : Prop where
  finite : ∃ m : ℕ, ∀ {s : Scale} {g₀ g₁ : Met} {z : X},
    s.Good m → m ≤ s.K → s.K⁻¹ ≤ ‖ricci g₀ z‖ →
    (∀ y ∈ Metric.ball z s.K⁻¹,
      Sliced (g₀ y) ∧ Sliced (g₁ y) ∧
      ContDiffAt ℝ 4 g₀ y ∧ ContDiffAt ℝ 4 g₁ y ∧
      jnorm 4 g₀ y ≤ s.K ∧ ‖(g₀ y)⁻¹‖ ≤ s.K ∧
      ricci g₁ y = 0 ∧ Test s g₀ g₁ y) →
    NoHomothety g₁ (Metric.ball z s.K⁻¹)

theorem tendsto_ricci {I : Type*} {l : Filter I} {g : I → Met} {g' : Met} {x : X}
    (h : TendsCAt 2 l g g' x) (hm : IsMetricAt 2 g' x)
    (hv : ∀ᶠ p in l ×ˢ 𝓝 x, IsMetricAt 2 (g p.1) p.2) :
    Tendsto (fun p => ricci (g p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 (ricci g' x)) := by
  have pd1 (i) : TendsCAt 1 l (fun a => pd i (g a)) (pd i g') x :=
    (h.fderiv_right le_rfl).clm_apply (tendsCAt_const tendsto_const_nhds)
  have pd2 (i j) : TendsCAt 0 l (fun a => pd i (pd j (g a))) (pd i (pd j g')) x :=
    ((pd1 j).fderiv_right le_rfl).clm_apply (tendsCAt_const tendsto_const_nhds)
  have hj : TendsCAt 0 l (fun a => jet2 (g a)) (jet2 g') x :=
    ((h.of_le bot_le).prodMk (.pi fun i => (pd1 i).of_le bot_le)).prodMk
      (.pi fun i => .pi fun j => pd2 i j)
  rw [hm.ricci_eq_expr]
  have hd : (jet2 g' x).1.1.det ≠ 0 := hm.det_ne
  exact ((analyticAt_ricciExpr hd).continuousAt.tendsto.comp hj.tendsto).congr'
    (hv.mono fun _ h => h.ricci_eq_expr.symm)

private theorem metric {g : Met} {x : X} (hd : ContDiffAt ℝ 4 g x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y)) : IsMetricAt 2 g x :=
  ⟨hd.of_le (by decide), hs.mono fun _ h => h.isSymm, hs.self_of_nhds.det_ne⟩

private theorem finite_limit {a b : Hy ℝ} {t : ℝ} (ha : Near (𝓝 t) a) (hb : Near atTop b) :
    Ev (a ≤ b) :=
  (ha.ev (ge_mem_nhds (lt_add_one t)) |>.and (hb.ev (eventually_ge_atTop (t + 1)))).mono
    fun h => h.1.trans h.2

private def Valid (s : Scale) (g₀ g₁ : Met) (y : X) :=
  Sliced (g₀ y) ∧ Sliced (g₁ y) ∧
  ContDiffAt ℝ 4 g₀ y ∧ ContDiffAt ℝ 4 g₁ y ∧
  jnorm 4 g₀ y ≤ s.K ∧ ‖(g₀ y)⁻¹‖ ≤ s.K ∧
  ricci g₁ y = 0 ∧ Test s g₀ g₁ y

private theorem along {E : Type} {z : X} {y : Hy X} (hy : Near (𝓝 z) y)
    {f : UIdx × X → E} {l : Filter E} (h : Tendsto f (uf ×ˢ 𝓝 z) l) :
    Near l (fun [i : UIdx] => f (i, y)) :=
  h.comp (tendsto_id.prodMk hy.tendsto)

private theorem valid_uniform {m : ℕ} {U g} {g₀ g₁ : Hy Met} {s : Hy Scale} {D : Hy (X → ℝ)}
    (h : Stat m U g g₀ g₁ s D)
    (hv : ∀ y : Hy X, Halo U y → Ev (ricci g₁ y = 0))
    {C : Set X} (hc : IsCompact C) (hu : C ⊆ U) :
    Ev (∀ y ∈ C, Valid s g₀ g₁ y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨z, hz, he⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc
    (ultra.map (@y)) (le_principal_iff.mpr hy)
  have ht : Tendsto (fun i => (i, @y i)) uf (uf ×ˢ 𝓝 z) :=
    tendsto_id.prodMk he
  have hτ := h.tends z (hu hz)
  have ha : Ev (ContDiffAt ℝ 4 g₀ y) :=
    ht.eventually (hτ.eventually_contDiffAt (by decide) (by decide))
  have hb : Near (𝓝 (jnorm 4 g z)) (jnorm 4 g₀ y) :=
    along (y := y) he (hτ.tendsto_jnorm (k := 4) (by decide))
  have hd : Near (𝓝 ‖(g z)⁻¹‖) ‖(g₀ y)⁻¹‖ :=
    ((hτ.tendsto.comp ht).matrix_inv (h.sliced z (hu hz)).det_ne).norm
  have hw : Halo U y := ⟨z, hu hz, he⟩
  filter_upwards [h.inputs y hw, ha, finite_limit hb h.large, finite_limit hd h.large,
    hv y hw, h.test y hw] with _ hs ha hb hd hv he
    using ⟨hs.1, hs.2.1, ha, hs.2.2.of_le (by decide), hb, hd, hv, he⟩

/-- Local version at the level of `Kernel.Stat`. -/
theorem localBright [LocalBrightAPI] [KillingAPI] :
    ∃ m : ℕ, ∀ {U g} {g₀ g₁ : Hy Met} {s : Hy Scale} {D : Hy (X → ℝ)},
      Stat m U g g₀ g₁ s D →
      (∀ y : Hy X, Halo U y → Ev (ricci g₁ y = 0)) →
      ∀ {x r}, 0 < r → Metric.closedBall x r ⊆ U → ricci g x ≠ 0 →
      Ev (NoHomothety g₁ (Metric.ball x r)) := by
  obtain ⟨m, hm⟩ := LocalBrightAPI.finite
  refine ⟨m, ?_⟩
  intro U g g₀ g₁ s D h hv x r hr hc hrx
  have hx := hc (Metric.mem_closedBall_self hr.le)
  have hv' : Ev (∀ y ∈ Metric.ball x r, Valid s g₀ g₁ y) :=
    (valid_uniform h hv (isCompact_closedBall x r) hc).mono
      fun h y hy => h y (Metric.ball_subset_closedBall hy)
  have hm₀ : Ev (∀ y ∈ Metric.ball x r, IsMetricAt 2 g₀ y) :=
    hv'.mono fun h y hy => metric (h y hy).2.2.1
      ((Metric.isOpen_ball.eventually_mem hy).mono fun z hz => (h z hz).1)
  have hm₁ : Ev (∀ y ∈ Metric.ball x r, IsMetricAt 2 g₁ y) :=
    hv'.mono fun h y hy => metric (h y hy).2.2.2.1
      ((Metric.isOpen_ball.eventually_mem hy).mono fun z hz => (h z hz).2.1)
  have ht := tendsto_ricci ((h.tends x hx).of_le (by decide)) (metric
    ((h.tends x hx).contDiffAt.of_le (by decide)) ((h.op.eventually_mem hx).mono h.sliced))
  have hl : Near (𝓝 ‖ricci g x‖) ‖ricci g₀ x‖ :=
    along (y := x) tendsto_const_nhds (ht (by
      rw [eventually_prod_iff]
      exact ⟨_, hm₀, (· ∈ Metric.ball x r), Metric.ball_mem_nhds x hr,
        fun {_} h {y} hy => h y hy⟩)).norm
  have hi : Near (𝓝 0) s.K⁻¹ := h.large.tendsto.inv_tendsto_atTop
  filter_upwards [hv', hm₁, h.good, h.large.ev (eventually_ge_atTop (m : ℝ)),
    hi.ev (ge_mem_nhds hr),
    hi.tendsto.eventually_lt hl.tendsto (norm_pos_iff.mpr hrx)] with _ hw hm₁ hs hK hr' hbright
  have sub := Metric.ball_subset_ball (x := x) hr'
  have w := hm hs hK hbright.le (fun y hy => hw y (sub hy))
  exact w.larger Metric.isOpen_ball ⟨x, Metric.mem_ball_self (inv_pos.mpr hs.K_pos)⟩
    Metric.isOpen_ball (convex_ball x r).isPreconnected hm₁ sub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
