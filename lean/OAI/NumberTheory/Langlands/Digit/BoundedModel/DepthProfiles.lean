module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Digit.Physical
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Digit.BoundedModel

/-!
# More on real-depth profiles

Side results for matching the physical lattice domain,
P1 Specifications §H1.4 “Completion”.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.BoundedModel

set_option autoImplicit false

open Set Real MeasureTheory Filter
open scoped Topology

attribute [local instance] api

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {a b s t : ℝ}

/-- Like `window`, for a fixed **depth** window instead of temperature window.
The a.e. premise is exactly for the closed interval in quotient order:
compare against the fixed shifts of standard via `ShellFacts.gap_zero`. -/
lemma depth_window {X : DShell p D} (hX : IsShellOn X s t) (hab : a < b)
    (w : ∀ᵐ u ∂volume.restrict (Ioc s t), (fiber p _).Window a b (X u)) :
    ∃ Y : ℕ → DShell p D, (∀ n, FGOn (Y n) s t) ∧ (∀ n, BDepth a b (Y n) s t) ∧
      Tendsto (fun n => (shellOn p _ s t).rank (Y n) X) atTop (𝓝 0) := by
  let g := fiber p (DA p D)
  have app (n : ℕ) (x : Raw p (DA p D)) (hx : g.valid x) :=
    fiber_window (g.window_clip hab.le hx) hab (pow_pos (half_pos zero_lt_one) n)
  choose! F fg bd small using app
  obtain ⟨V, step, v, lim⟩ := hX.approx
  let Y (n : ℕ) : DShell p D := fun u => F n (V n u)
  have bY (n) : BDepth a b (Y n) s t := fun u hu => bd n _ (v n _ hu)
  have fY (n) : FGOn (Y n) s t :=
    ⟨(step n).map (F n), fun _ hu => (bY n hu).isLat, fun _ hu => fg n _ (v n _ hu)⟩
  refine ⟨Y, fY, bY, ShellFacts.tendsto_rank hX (fun n => (fY n).isShellOn)
    (fun n => ((bY n).mono (min_le_left ..) (le_max_left ..)).betweenOn
      (min_le_right ..) (le_max_right ..)) ?_⟩
  filter_upwards [w, lim, ae_restrict_mem measurableSet_Ioc] with u wu lu hu
  have vy (n) : g.valid (Y n u) := (bY n hu).isLat
  apply squeeze_zero (fun n => g.rank_nonneg (vy n) wu.valid)
    (g := fun n => (1 / 2) ^ n + g.rank (V n u) (X u))
  · intro n
    have vv := v n _ hu
    have cv := g.valid_clip a b vv
    have last := g.rank_triangle cv (g.valid_clip a b wu.valid) wu.valid
    rw [wu.rank_clip, add_zero] at last
    exact (g.rank_triangle (vy n) cv wu.valid).trans <|
      add_le_add (small n _ vv).le (last.trans (g.rank_clip_le vv wu.valid ..))
  · simpa only [add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (half_pos zero_lt_one).le (by norm_num)).add lu

/-!
Piecewise-continuous depth constructions on generators and rows,
within common bounds. A sufficient criterion is interleaving
continuity a.e., even if some ingredients (e.g. individual cyclic
modules) are not lattices on their own.

Indeed, near continuity of finitely many depth functions,
the depth variation is ≤ ε. Thus shifts of fixed submodules at
these depths interleave literally (at ε) by `shift_shift_le`
and `shift_anti`. This is preserved by fixed linear map and preimage,
sum and intersection (`map_shift`, `comap_shift`, `shift_sup`,
`shift_inf`); these also combine with fixed modules, which interleave
themselves by `shift_le`. Now use `interleaved`.
-/

lemma gap_bound {x y : Raw p (DA p D)} (hx : IsLat x) (hy : IsLat y)
    {d : ℝ} (hd : 0 ≤ d) (h : shift d x ≤ y) :
    (fiber p _).gap x y ≤ d * (fiber p (DA p D)).mass := by
  let g := fiber p (DA p D)
  calc
    _ ≤ g.gap x (g.delta d x) :=
      g.gap_le_right hx (g.valid_delta d hx) hy (g.gap_of_le (g.valid_delta d hx) hy h)
    _ = d * g.mass := by
      simpa only [g.delta_zero, sub_zero, max_eq_left hd] using g.gap_delta_delta_same hx 0 d

lemma interleaved {X : DShell p D} (bX : BetweenOn a b X s t)
    (near : ∀ᵐ u ∂volume.restrict (Ioc s t), ∀ d > (0 : ℝ), ∀ᶠ v in 𝓝[Ioc s t] u,
      shift d (X v) ≤ X u ∧ shift d (X u) ≤ X v) :
    IsShellOn X s t := by
  let g := fiber p (DA p D)
  apply ae_continuous bX
  filter_upwards [near, ae_restrict_mem measurableSet_Ioc] with u h hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have c : Continuous fun d : ℝ => d * g.mass + d * g.mass := by fun_prop
  have ev : ∀ᶠ d in 𝓝[>] (0 : ℝ), d * g.mass + d * g.mass < ε :=
    c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨d, hd : 0 < d, small⟩ := (eventually_mem_nhdsWithin.and ev).exists
  filter_upwards [h d hd, eventually_mem_nhdsWithin] with v ht hv
  have vu := (bX hu).isLat
  have vv := (bX hv).isLat
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (g.rank_nonneg vv vu)]
  exact lt_of_le_of_lt
    (add_le_add (gap_bound vv vu hd.le ht.1) (gap_bound vu vv hd.le ht.2)) small

end OAI.NumberTheory.Langlands.Digit.BoundedModel
