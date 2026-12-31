module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Crown
public import OAI.Analysis.AsymptoticField.Trajectory.Definition
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Capture with tame growth for the guard (Paper II §A18.5)

Interface for the guard estimate *after averaging* (proof and
exposition here in Capture/), and choice of the slightly varying
amplitude of the cap.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField MovingLoop Set

/-!
## The radius `G` where the cap meets the guard (Paper II §A18.5)

In meridian slot units the two terms at radius G give velocity scales
`Rc * T^(.1 Ex.g) * (G/Rc)^M` and `G^voice`, respectively. We are
interested in `M` much higher than `voice`, with G strictly smaller
than Rc by a power.

At this transition the cap will win by a capture effect: its strength
decreases in program time at the very small rate `weaken` (denoted δ).
-/

section

variable [Score] [Params]

abbrev Ex.crossing (M : ℕ) : ℝ :=
  Ex.Rc + (Ex.Rc * (voice - 1 : ℝ) - 0.1 * Ex.g) / (M - voice : ℝ)

abbrev Ex.weaken (M : ℕ) : ℝ :=
  - Ex.crossing M / (100 * (voice + 2 : ℝ))

variable [Scale]

abbrev crossing (M : ℕ) : 𝓡 := cpowN (Ex.crossing M)

abbrev weaken (M : ℕ) : 𝓡 := cpowN (Ex.weaken M)

end

/-! ## The estimate -/

namespace Capture

section
variable [Scale] [Score] [p : Params]

/-- Velocity model in slot units. Multiply `beat` into
the cap; this factor is already built into `tone`. -/
def model [Tempo] [Track] {M} (S : Cap.Shape M) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Analysis.Harmonic.SolidHarmonic.VJet.ceval (Meridian.zjet (tone t)) x +
    (beat t * (1 - weaken M * play t) * Rc) • Cap.vel S.F S.spin (Rc⁻¹ • x)

abbrev error (M : ℕ) : ℝ := Real.exp (-1000 * (voice + 10 : ℝ) * Ex.crossing M)

variable [Session]

/-- Initial position requirement: a small radius and below the cone. -/
def Start (M : ℕ) (x : AsymptoticVector3) : Prop :=
  ‖x‖ ^ (voice + 2) ≤ Real.exp (Ex.crossing M) ∧
  (x 2 ≤ 0 ∨
    (x 2) ^ 2 ≤ (Session.high ^ 2 + area x / Session.cone) / 100)

end

/-- Confinement through trajectories with additive disturbance, and
growth control on arbitrary subintervals and both orientations,
even with disturbances also in the variation equation. -/
class Active [Scale] [Score] [Session] [p : Params] : Prop where
  capture [Tempo] [Track] [Playback]
    {M : ℕ} (S : Cap.Shape M)
    (high : voice < M)
    (sub : Ex.crossing M < Ex.Rc)
    (major : Ex.Rc ≤ 2 * Ex.crossing M)
    {s t} (st : s ≤ t) (len : ‖t - s‖ ≤ 1)
    (x : CCurve AsymptoticVector3) (init : Start M (x s))
    (track : x.Tracks (Icc s t) (error M) (model S)) :
    (∀ r ∈ Icc s t, cmag (x r) ≼ₐ crossing M) ∧
      x.Calm (Icc s t) (error M) (model S) (Real.exp (p.B 5))

/-- A strain tolerance depending only on the voice, then
an eventuality threshold that may also use the price. Both
before the ambient scale or actual programs are chosen. -/
class Theory : Prop where
  choose (b : ℕ) : ∃ ε > 0, ∀ [Score], voice = b → ∀ K : ℝ,
    ∀ᶠ p in separated, ∀ [Scale] [Session],
      Session.error ≤ ε → SessionPrice K → Active (p := p)

/-!
## Modulation of the cap

In average motion we want the strength of the cap to decrease very
slowly across the geo episode (Paper II §A18.5). In slot time we
therefore multiply by the rate of playing the geo program and a
slowly decreasing factor. We add a small constant floor.
-/

class Match [Scale] [Params] [Score] [Tempo] [Cap.Modulation] : Prop where
  near (s : 𝓡) :
    ‖Cap.Modulation.f s - beat s * (1 - weaken (2 * Ex.cap) * play s)‖ ≤
    Real.exp (-0.005 * Ex.g)

section
variable [p : Params] [Score] [FarApart] [Ready]

omit [Score] [Ready] in
private theorem hiAux : (p.K 1 : ℝ) < ↑(2 * Ex.cap : ℕ) := by
  simp only [Ex.cap, Nat.cast_mul, Nat.cast_ofNat]
  separate

theorem cap_high : voice < 2 * Ex.cap := by exact_mod_cast Ready.bound_real.trans_lt hiAux

private theorem dp : 0 < (↑(2 * Ex.cap : ℕ) : ℝ) - voice :=
  sub_pos.mpr (Ready.bound_real.trans_lt hiAux)

abbrev tailExp := -0.099 * Ex.g / (2 * (3 * p.K 1055))

theorem cap_margin : Ex.crossing (2 * Ex.cap) < Ex.Rc + tailExp := by
  rw [Ex.crossing, add_lt_add_iff_left, div_lt_iff₀ dp]
  apply lt_of_le_of_lt (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right Ready.bound_real _) (by separate)) _)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonpos_left
    (sub_le_sub_left (Nat.cast_nonneg _) _) (by separate))
  simp only [Ex.cap, Nat.cast_mul, Nat.cast_ofNat]
  separate

theorem cap_sub : Ex.crossing (2 * Ex.cap) < Ex.Rc := cap_margin.trans (by separate)

theorem cap_half : Ex.Rc / 2 ≤ Ex.crossing (2 * Ex.cap) := by
  rw [Ex.crossing, ← sub_le_iff_le_add', le_div_iff₀ dp]
  apply le_trans (mul_le_mul_of_nonpos_left (sub_le_sub_left Ready.bound_real _) (by separate))
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Nat.cast_nonneg _) _) (by separate)) _)
  simp only [Ex.cap, Nat.cast_mul, Nat.cast_ofNat]
  separate

theorem cap_major : Ex.Rc ≤ 2 * Ex.crossing (2 * Ex.cap) := (div_le_iff₀' zero_lt_two).mp cap_half

variable [Scale]

private theorem small : ‖weaken (2 * Ex.cap)‖ < 1 := by
  rw [weaken, norm_cpowN, Real.exp_lt_one_iff]
  have h : 0 < Ex.crossing (2 * Ex.cap) := lt_of_lt_of_le (by separate) cap_half
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (by positivity)

end

theorem modulation : WStep (FarApart Ready Tempo) (Cap.Modulation : Match) := by
  filter_upwards with p
  intros
  let w := weaken (2 * Ex.cap)
  let r := cpowN (-0.005 * Ex.g)
  have hp := cpowN_pos (-0.005 * Ex.g)
  have er : ‖r‖ = Real.exp (-0.005 * Ex.g) := norm_cpowN _
  let f s := beat s * (1 - w * play s) + r
  have reg : Regular f :=
    (regular_beat.mul ((RegularOn.const _).sub ((RegularOn.const _).mul regular_play))).add (.const _)
  have jet s : JetBound {v | ‖v‖ ≤ Real.exp (-0.01 * Ex.g)} f s 1 := by
    refine JetBound.mono_set (P := {v | ‖v‖ ≤ 1}) ?_ (fun v hv => le_trans hv
      (Real.exp_le_one_iff.mpr (by separate)))
    refine (((jet_beat s).mul ((JetBound.const _).sub ((JetBound.const w).mul (jet_play s)))).add
      (JetBound.const r)).mono ?_
    rw [mul_one, one_mul, norm_one, er]
    exact max_le (max_le le_rfl small.le) (Real.exp_le_one_iff.mpr (by separate))

  have bound s : r ≤ f s := by
    apply le_add_of_nonneg_left
    apply mul_nonneg (beat_nonneg s)
    apply sub_nonneg.mpr
    by_contra! he
    have j := norm_mono zero_le_one he.le
    rw [norm_one, norm_mul] at j
    exact small.not_ge (j.trans (mul_le_of_le_one_right (norm_nonneg _) (jet_play s).norm))
  let mod : Cap.Modulation := ⟨f, reg, jet, fun s => hp.trans_le (bound s),
    fun s => er ▸ norm_mono hp.le (bound s)⟩
  refine ⟨mod, ⟨fun s => ?_⟩⟩
  change ‖f s - _‖ ≤ _
  unfold f
  rw [add_sub_cancel_left, er]

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
