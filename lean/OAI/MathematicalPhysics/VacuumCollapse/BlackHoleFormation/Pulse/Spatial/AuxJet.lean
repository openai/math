module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# A few jet helpers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet

set_option autoImplicit false

public section
open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {x : Hy E} {x₀ : E}

theorem near_real {y : Hy ℝ} {y₀ : ℝ} (hy : Near (𝓝 y₀) y) : y ≲ 1 := by
  obtain ⟨C, -, h⟩ := hy.bounded
  exact bound_one_iff.mpr ⟨C, h.mono fun h => h.le⟩

theorem near_fin (hx : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 :=
  near_real hx.norm

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {k : ℕ} {A d : Hy ℝ}

theorem near_param {p : Hy F} {p₀ : F} {f : F × E → G}
    (hp : Near (𝓝 p₀) p) (hx : Near (𝓝 x₀) x) (hf : ContDiffAt ℝ k f (p₀, x₀)) :
    JetAt .base k 1 (fun z => f (p, z)) x :=
  ((JetAt.const (Budget.bound_base.mpr (near_fin hp))).prodMk
    (.id (Budget.bound_base.mpr (near_fin hx)))).comp_left
    (.of_near hf (hp.prodMk hx)) (.const k)

theorem centered {f : Hy (E → F)} (h : JetAt .base k A f x) :
    JetAt .base k A (fun z => f z - f x) x :=
  h.sub (.const h.val)

theorem precomp {f : Hy (Bool → F → G)} {y : Hy F} {g : Hy (E → F)}
    (hf : Twin d k A f y) (h : Ev (g x = y))
    (hg : JetAt .base k 1 (fun z => g z - g x) x) :
    Twin d k A (fun i z => f i (g z)) x :=
  (hf.congr_point (h.mono Eq.symm)).comp_right hg

open _root_.Filter

theorem transfer {f g : Hy (E → F)} (h : JetAt .base k A f x)
    (hc : Ev (ContDiffAt ℝ k g x)) (he : Ev (∃ᶠ z in 𝓝 x, g =ᶠ[𝓝 z] f)) :
    JetAt .base k A g x := by
  refine .of_bound h.bound ?_
  filter_upwards [hc, h.cd, he] with _ hc hf he
  exact ⟨hc, (tendsto_nhds_unique_of_frequently_eq hc.continuousAt_jnorm hf.continuousAt_jnorm
    (he.mono fun _ => jnorm_congr)).le⟩

/-- Transfer jet estimates to another function known to agree as germs frequently
near the test point. Used on the boundary with agreement on the interior. -/
theorem transfer_twin {f g : Hy (Bool → E → F)} (h : Twin d k A f x)
    (hc : Ev (∀ i, ContDiffAt ℝ k (g i) x))
    (he : Ev (∃ᶠ z in 𝓝 x, ∀ᶠ y in 𝓝 z, ∀ i, g i y = f i y)) :
    Twin d k A g x := by
  have m (i) : JetAt .base k A (g i) x :=
    transfer (h.member i) (hc.mono fun h => h _)
      (he.mono fun h => h.mono fun _ h => h.mono fun _ h => h i)
  exact ⟨m _, m _, transfer h.diff (hc.mono fun h => (h _).sub (h _))
    (he.mono fun h => h.mono fun _ h => h.mono fun _ h => congrArg₂ _ (h _) (h _))⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
