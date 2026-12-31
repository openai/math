module

public import OAI.MathematicalPhysics.NavierStokes.Kato.Persistence
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement

/-!
# Openness of the first-singularity property in the critical velocity space

Suppose a uniform ball of bounded data has a Hölder continuous first-event map,
and the evolution of its center is strongly continuous at zero. Kato smoothing
maps a sufficiently small ball of L³ data into the uniform ball at a single
positive time. This map is Lipschitz, so restarting there preserves Hölder
continuity of the event.
-/

open OAI.Analysis HeatKernel NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Set Filter
open scoped Topology

namespace StableCascade

open Kato

open Mixed
open Volterra hiding Solves life sol
open scoped FastNormed FastVector FastLp

variable {ν C : ℝ} (hν : 0 < ν)
include hν

variable {b : X 3} {a : X ⊤} (e : b =ᵐ[volume] a)
  (lim : Tendsto (BoundedMild.solution ν a) (𝓝[>] 0) (𝓝 a))
include e lim

/-- Stability on an L³ ball at a center with:

- overlap `e` (this center is the same field as a given L∞ center),
- L∞ continuity `lim` through time zero,
- stability `h` on an L∞ ball.
-/
theorem stableInL3_of_stableInSup
    (h : StableInSup ν C a) : StableInL3 ν b := by
  obtain ⟨r, hr, E, first, α, hα, K, hK, holder⟩ := h
  obtain ⟨τ, hτ, δ, hδ, M, hM, L, hL, near, early, lip⟩ := fit hν e lim hr
  let F f := solTop ν f τ
  have sol {f} (hf : ‖f - b‖ < δ) (sf : Solenoidal f) : Solenoidal (F f) :=
    solenoidal hν sf hτ (near hf).1
  refine ⟨max (τ + C) M, lt_max_of_lt_right hM, δ, hδ,
    (fun f => (τ + (E (F f)).1, (E (F f)).2)), ?_,
    α, hα, K * L ^ α, by positivity, ?_⟩
  · -- Prepend the short evolution
    intro f sf hf
    have p := first _ (sol hf sf) (near hf).2
    let T := (E (F f)).1
    have lifeEq : life ν f = ↑(τ + T : ℝ) :=
      life_of_restart hν hτ (near hf).1 p.lifespan
    have eq : EqOn (BoundedMild.velocity ν (F f)) (fun t => vel ν f (τ + t)) (Ioo 0 T) :=
      fun _ ht => (restart_vel hν hτ ht.1 (by
        rw [lifeEq, EReal.coe_lt_coe_iff]; gcongr; exact ht.2)).1.symm
    dsimp only
    refine ⟨lifeEq, ?_, ?_⟩
    · intro x
      rw [singularSite_prepend hτ.le p.envelope.time_pos]
      exact Iff.trans ⟨(·.congr eq.symm), (·.congr eq)⟩ (p.unique x)
    · apply (p.envelope.congr eq).prepend_weighted hτ.le (le_max_left ..)
        (fun t => 1 / Real.sqrt t) (fun _ => by positivity)
      exact fun t ht x => (early hf t ht x).trans (mul_le_mul (le_max_right ..)
        (le_add_of_nonneg_left zero_le_one) (by positivity) (le_max_of_le_right hM.le))
  · -- Compose Hölder estimate with short-time Lipschitz
    intro f g sf sg hf hg
    simp only [Prod.dist_eq, dist_add_left]
    rw [mul_assoc, ← Real.mul_rpow hL.le (norm_nonneg _)]
    exact (holder _ _ (sol hf sf) (sol hg sg) (near hf).2 (near hg).2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (lip hf hg) hα.le) hK.le)

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
