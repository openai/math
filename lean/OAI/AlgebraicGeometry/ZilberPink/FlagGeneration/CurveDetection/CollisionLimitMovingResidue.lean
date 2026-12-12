module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitEulerFrame
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A residue at a moving boundary
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open Filter _root_.Topology

lemma tip_basis : tipFilter.HasBasis (0 < ·) Puiseux.sector := by
  simpa [tipFilter,Metric.ball] using! (Metric.nhds_basis_ball (x := (0 : ℂ))).comap Puiseux.q

instance : tipFilter.NeBot := tip_basis.neBot_iff.mpr (fun h => Puiseux.sector_nonempty h)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma rise_one_bound (F D : ℂ → Y) (A : Y) (s : ℂ) (ε : ℝ)
    (h : ∀ t ∈ segment ℝ s (s+1), HasDerivAt F (D t) t ∧ ‖D t - A‖ ≤ ε) :
    ‖F (s+1) - F s - A‖ ≤ ε := by
  let f (t) := F t - t • A
  have der (t) (ht : t ∈ segment ℝ s (s+1)) : HasDerivAt f (D t - A) t := by
    simpa using! (h t ht).1.sub ((hasDerivAt_id' t).smul_const A)
  have e : f (s+1) - f s = F (s+1) - F s - A := by
    unfold f; rw [add_smul,one_smul]; abel
  simpa [e] using (convex_segment ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (der t ht).hasDerivWithinAt) (fun t ht => (h t ht).2)
    (left_mem_segment ..) (right_mem_segment ..)

lemma crosscut (F : ℂ → ℂ → Y) (D : ℂ × ℂ → Y)
    (g : ℂ → Y) (U : Set (ℂ × ℂ))
    {A B : Y} (limD : Tendsto (fun s => D (0,s)) tipFilter (𝓝 A))
    (limg : Tendsto g (𝓝 0) (𝓝 B))
    (open0 : ∀ᶠ s in tipFilter, U ∈ 𝓝 (0,s) ∧ ContinuousAt D (0,s))
    (der : ∀ τ s, (Puiseux.q τ,s) ∈ U → HasDerivAt (F τ) (D (Puiseux.q τ,s)) s)
    (step : ∀ τ s, (Puiseux.q τ,s) ∈ U → F τ (s+1) - F τ s = g (Puiseux.q τ)) :
    B = A := by
  suffices h : ∀ ε : ℝ, 0 < ε → ‖B - A‖ ≤ ε from
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add (by simpa using h)) (norm_nonneg _)))
  intro ε hε
  obtain ⟨r,rpos,H⟩ := tip_basis.eventually_iff.mp
    (open0.and (limD.eventually (Metric.ball_mem_nhds _ hε)))
  obtain ⟨s,hs⟩ := Puiseux.sector_nonempty rpos
  have seg : segment ℝ s (s+1) ⊆ Puiseux.sector r :=
    (Puiseux.sector_convex rpos).segment_subset hs
      (by change ‖Puiseux.q _‖ < _; rw [Puiseux.q_add_one]; exact hs)
  have ev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ segment ℝ s (s+1),
      (w,t) ∈ U ∧ D (w,t) ∈ Metric.ball A ε := by
    have cp : IsCompact (segment ℝ s (s+1)) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    refine cp.eventually_forall_of_forall_eventually (fun t ht => ?_)
    obtain ⟨⟨o,c⟩,b⟩ := H (seg ht)
    exact (eventually_mem_set.mpr o).and (c.eventually (Metric.isOpen_ball.mem_nhds b))
  refine le_of_tendsto ((limg.comp tip_q).sub_const A).norm ?_
  filter_upwards [tip_q.eventually ev] with τ h
  rw [Function.comp_apply, ← step τ s (h _ (left_mem_segment ..)).1]
  exact rise_one_bound _ (fun t => D (Puiseux.q τ,t)) _ _ _ fun t ht =>
    ⟨der τ t (h t ht).1,by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp (h t ht).2).le⟩
