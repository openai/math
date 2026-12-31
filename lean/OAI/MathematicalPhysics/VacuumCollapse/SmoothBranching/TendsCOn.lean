module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Lipschitz control on compact sets from C¹ convergence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn

set_option autoImplicit false

open Extensions

open Set _root_.Filter Topology
open scoped NNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F} {K : Set E} {k : ℕ∞ω}

/-- Small Lipschitz constant on compacta when converging to a constant. -/
public lemma eventually_lipschitzOnWith_const {b : F} (h : TendsCOn k l f (fun _ => b) K)
    (hK : IsCompact K) (hk : 1 ≤ k) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, LipschitzOnWith ε (f i) K := by
  suffices ∀ᶠ i in l, ∀ z ∈ K ×ˢ K, dist (f i z.1) (f i z.2) ≤ ε * dist z.1 z.2 from
    this.mono fun _ hi =>
      lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => hi (x, y) ⟨hx, hy⟩
  apply (hK.prod hK).eventually_all
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hv : Tendsto (fun z => z.2.1) (l ×ˢ 𝓝 (x, y)) (𝓝 x) := tendsto_snd.fst_nhds
  have hw : Tendsto (fun z => z.2.2) (l ×ˢ 𝓝 (x, y)) (𝓝 y) := tendsto_snd.snd_nhds
  have he : 0 < (ε : ℝ) := hε
  obtain rfl | hne := eq_or_ne x y
  · -- Near diagonal: differentiable approximation.
    obtain ⟨R, hR, happrox⟩ := ((h x hx).of_le hk).approximatesLinear he
    have hn := Metric.closedBall_mem_nhds x hR
    filter_upwards [tendsto_fst.eventually happrox, hv.eventually hn, hw.eventually hn]
      with z hz hz₁ hz₂
    simpa only [dist_eq_norm, fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
      using hz _ hz₂ _ hz₁
  · -- Off diagonal: strict inequality for the limit.
    have hv' := (h x hx).tendsto.comp (tendsto_fst.prodMk hv)
    have hw' := (h y hy).tendsto.comp (tendsto_fst.prodMk hw)
    have hlt : dist b b < (ε : ℝ) * dist x y := by
      rw [dist_self]
      exact mul_pos he (dist_pos.mpr hne)
    have hevent := (hv'.dist hw').eventually_lt
      ((tendsto_const_nhds (x := (ε : ℝ))).mul (hv.dist hw)) hlt
    exact hevent.mono fun _ hlt => hlt.le

/-- C¹ convergence implies small Lipschitz constant of the difference
on compacta. -/
public lemma eventually_lipschitzOnWith_sub (h : TendsCOn k l f g K)
    (hK : IsCompact K) (hk : 1 ≤ k) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, LipschitzOnWith ε (f i - g) K := by
  have hsub : TendsCOn k l (fun i x => f i x - g x) (fun _ => (0 : F)) K := by
    intro x hx
    simpa only [sub_self] using (h x hx).sub (h x hx).contDiffAt.tendsCAt
  exact hsub.eventually_lipschitzOnWith_const hK hk hε

/-- Two-point growth estimate. -/
public lemma eventually_dist_le (h : TendsCOn k l f g K)
    (hK : IsCompact K) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ y ∈ K, dist (f i x) (f i y) ≤ dist (g x) (g y) + ε * dist x y := by
  filter_upwards [h.eventually_lipschitzOnWith_sub hK hk (ε := ⟨ε, hε.le⟩) hε] with i hi x hx y hy
  have hdist : dist (f i x - g x) (f i y - g y) ≤ ε * dist x y := hi.dist_le_mul x hx y hy
  simpa only [add_sub_cancel] using dist_add_add_le_of_le (le_refl (dist (g x) (g y))) hdist

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn
