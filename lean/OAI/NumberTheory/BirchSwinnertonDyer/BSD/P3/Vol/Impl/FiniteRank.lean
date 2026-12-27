module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Auto
import OAI.NumberTheory.BirchSwinnertonDyer.LC


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

variable [P.Saturated] {X : Ban 𝕜 P}

private theorem pos (hX : LC X.obj) {s : ℝ} (hs : 0 < s) : vol (X.ball s) ≠ ⊥ := by
  obtain ⟨r, hr⟩ : ∃ r, vol (X.ball r) ≠ ⊥ := by
    have h := vol_top_ne_bot (X := X.obj)
    rw [← X.gauge.exhaust, vol_iSup, Ne, iSup_eq_bot] at h
    exact not_forall.mp h
  let t := max r 1
  have ht : 0 < t := by unfold t; positivity
  have := X.gauge.real.scalar.isIso (isUnit_iff_ne_zero.mpr (div_pos hs ht).ne')
  have h := hX.vol_image_ne_bot (X.gauge.real.scalar (s/t))
    (vol_ne_bot_mono (X.gauge.real.ball_mono (le_max_left r 1)) hr)
  rw [X.gauge.real.image_ball_scalar, Real.norm_of_nonneg (div_pos hs ht).le,
    div_mul_cancel₀ _ ht.ne'] at h
  exact h

theorem finite_rank_ne_top (hf : X.Finite) : X.rank ≠ ⊤ := by
  have hX : LC X.obj := hf.1
  let B := hX.gauge
  obtain ⟨r, hr, n, hn⟩ := uniform_cost X.gauge.toGauge (fun _ => B.ball 1) Nat.cast
    (fun _ x => by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hX.isLC.positive zero_lt_one x)
      exact ⟨n, hn.le⟩)
  have hp := half_pos hr
  have h : h (X.ball r) (X.ball (r/2)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (by simp) hn, hX.isLC.h_ball_pos (pos hX hp) 1⟩) (h_triangle ..)
  have l := Real.log_pos ((one_lt_div hp).mpr (half_lt_self hr))
  intro e
  have lower := X.h_ball_lower hr hp
  rw [e, ENNReal.top_mul (by positivity)] at lower
  exact h (top_unique lower)

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
