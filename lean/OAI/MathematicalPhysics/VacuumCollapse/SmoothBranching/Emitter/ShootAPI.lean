module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Input
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

open Set Filter Topology

noncomputable section

open Slope

/-!
# Shooting the emitters

Interface for the tracked slope curves of Ih1.3 and Gd1.2.
-/

/-- Curve data in slope state variables (position, coordinate velocity), over cylinder
time `t`. `param t` is physical affine parameter, increasing to 0; `speed` is its
derivative (not a coordinate speed). -/
structure Track where
  t₀ : ℝ
  η : ℝ → Z
  param : ℝ → ℝ
  speed : ℝ → ℝ

namespace Track
variable (T : Track)

/-- Cylinder time domain. -/
def dom : Set ℝ := Ici T.t₀

def pos (t : ℝ) : V 4 := Slope.pos t (T.η t)

def vel (t : ℝ) : V 4 := (T.speed t)⁻¹ • vec (T.η t)

end Track

/-- An affine emitter on a chamber tail, tracking red on fixed windows.
The tangent is unit timelike if `massive`, null otherwise. -/
structure Tracks (p : Profile) (s : Station p) (g : V 4 → Mat 4 4)
    (massive : Bool) (T : Track) : Prop where
  lives : ∀ a ∈ T.dom, ∀ t ∈ T.dom, Lives g a (T.η a) t
  flow_eq : ∀ a ∈ T.dom, ∀ t ∈ T.dom, flow g a (T.η a) t = T.η t
  mem : ∀ t ∈ T.dom, (T.η t).1 ∈ p.D
  deriv : ∀ t ∈ T.dom, HasDerivAt T.param (T.speed t) t
  speed_pos : ∀ t ∈ T.dom, 0 < T.speed t
  norm : ∀ t ∈ T.dom, b g t (T.η t) = if massive then T.speed t ^ 2 else 0
  param_neg : ∀ t ∈ T.dom, T.param t < 0
  limit : Tendsto T.param atTop (𝓝[<] 0)
  geo : ∃ x v : ℝ → V 4, Geo g x v (T.param '' T.dom) ∧
    ∀ t ∈ T.dom, x (T.param t) = T.pos t ∧ v (T.param t) = T.vel t
  /-- Window convergence: the phase on each period approaches the station red orbit. -/
  track : ∀ t ∈ uIcc 0 p.P,
    Tendsto (fun nu : ℕ × ℝ => T.η (p.a nu.1 + nu.2)) (atTop ×ˢ 𝓝 t) (𝓝 (s.red t))
  track_seam : Tendsto (fun n => T.η (p.a n)) atTop (𝓝 s.z)
  remaining_ratio : Ratio (fun n => -T.param (p.a n)) s.θ
  speed_ratio : Ratio (fun n => T.speed (p.a n)) s.θ
  speed_track : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 p.P,
    T.speed (p.a n) ≤ C * T.speed (p.a n + u)

/-- Existence of tracked geodesics (proved in `Shoot.Impl`), starting arbitrarily late. -/
class ShootAPI : Prop where
  exists_tracks {p : Profile} {s : Station p} {g : V 4 → Mat 4 4} {ρ : ℝ} (hg : GoodBasic p s g ρ)
    (massive : Bool) (t : ℝ) : ∃ T, Tracks p s g massive T ∧ t ≤ T.t₀

namespace Tracks

variable {p : Profile} {s : Station p} {g : V 4 → Mat 4 4}
  {massive : Bool} {T : Track} (h : Tracks p s g massive T)

include h

theorem continuous : ContinuousOn T.param T.dom :=
  fun t ht => (h.deriv t ht).continuousAt.continuousWithinAt

theorem strictMono : StrictMonoOn T.param T.dom := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) h.continuous
  intro t ht
  rw [(h.deriv t (interior_subset ht)).deriv]
  exact h.speed_pos _ (interior_subset ht)

theorem image_Ici {a} (ha : a ∈ T.dom) :
    T.param '' Ici a = Ico (T.param a) 0 := by
  have sub : Ici a ⊆ T.dom := Ici_subset_Ici.mpr ha
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨h.strictMono.monotoneOn ha (sub hx) hx, h.param_neg _ (sub hx)⟩
  · intro y hy
    obtain ⟨b, hab, hb⟩ :=
      ((eventually_ge_atTop a).and (h.limit.eventually (Ico_mem_nhdsLT hy.2))).exists
    exact image_mono Icc_subset_Ici_self (intermediate_value_Icc hab
      (h.continuous.mono (Icc_subset_Ici_self.trans sub)) ⟨hy.1, hb.1⟩)

theorem image : T.param '' T.dom = Ico (T.param T.t₀) 0 :=
  h.image_Ici self_mem_Ici

theorem map : Filter.map T.param atTop = 𝓝[<] 0 := by
  refine le_antisymm h.limit ?_
  intro S hS
  obtain ⟨a, ha, haS⟩ :=
    ((eventually_ge_atTop T.t₀).and
      (eventually_forall_ge_atTop.2 (mem_map.mp hS))).exists
  refine mem_of_superset (Ico_mem_nhdsLT (h.param_neg a ha)) ?_
  rw [← h.image_Ici ha]
  rintro _ ⟨x, hx, rfl⟩
  exact haS x hx

end Tracks

namespace Ratio
variable {f : ℕ → ℝ} {r : ℝ}

private theorem tendsto_cesaro_of_diff (h : Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 r)) :
    Tendsto (fun n => f n / n) atTop (𝓝 r) := by
  have H : Tendsto (fun n : ℕ => f 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Finset.sum_range_sub, ← div_eq_inv_mul, sub_div, sub_add_cancel, add_zero]
    using h.cesaro.add H

theorem log_div (hf : Ratio f r) :
    Tendsto (fun n => Real.log (f n) / n) atTop (𝓝 (Real.log r)) := by
  refine tendsto_cesaro_of_diff ((hf.tends.log hf.rate_pos.ne').congr' ?_)
  filter_upwards [hf.pos, hf.pos_succ] with n h k
  exact Real.log_div k.ne' h.ne'

end Ratio

theorem Tracks.log_div {p : Profile} {s : Station p} {g : V 4 → Mat 4 4}
    {massive : Bool} {T : Track} (h : Tracks p s g massive T) {ρ : ℝ} (hg : GoodBasic p s g ρ) :
    Tendsto (fun n => Real.log (-T.param (p.a n)) / p.a n) atTop (𝓝 (-p.d)) := by
  have ht := h.remaining_ratio.log_div.div_const p.P
  rw [hg.d_eq] at ht
  simpa only [Profile.a, div_div] using ht

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
