module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSSwap

/-!
# Free-mode correspondence

Normalization and exact linear algebra for the spatial basis, its cylinder
solutions, and synthesis of the medium-band amplitudes of WStable. The
spatial basis is orthonormal (area measure) in the positive-mirror TT
sector, accounting for both temporal signs. The cylinder solutions have
that normalization on each time slice.

Contract: `ModeAPI`, with its fixed-parameter part `Mode`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Micro Years Wave.WStable MeasureTheory
open scoped Real ContDiff InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

section
variable [Request] [Design] [Moment]

/-- Sobolev weight on amplitudes. -/
def tunePow (s : ℝ) : Tune.Op := Tune.diag fun i => ((i.vol : ℝ) ^ s : ℝ)

variable {I : Type} (v : Cal → Arr I)

lemma player_apply (x : Tune) : player v x = ∑ i, x i • v i := rfl

lemma pickup_apply (y : Arr I) (i : Cal) : pickup v y i = pair (v i) y := rfl

lemma player_one (i : Cal) : player v (Tune.one i) = v i := by
  simp [player_apply, Tune.one_apply]

lemma pair_player (x : Tune) (y : Arr I) :
    pair (player v x) y = ⟪x, pickup v y⟫_ℂ := by
  simp only [player_apply, pair_sum_left, pair_smul_left, PiLp.inner_apply, pickup_apply]
  simp only [RCLike.inner_apply]
  simp [mul_comm]

lemma mix_apply (x : Tune) : mix x = ∑ i, x i • note i.tone := rfl

lemma mix_one (i : Cal) : mix (Tune.one i) = note i.tone :=
  player_one ..

lemma mixAt_apply (t : ℝ) (x : Tune) : mixAt t x = ∑ i, x i • oneAt t i.tone := rfl

lemma mixAt_one (t : ℝ) (i : Cal) : mixAt t (Tune.one i) = oneAt t i.tone :=
  player_one ..

lemma hear_apply (t : ℝ) (y : SField WaveIx) (i : Cal) :
    hear t y i = pair (oneAt t i.tone) y := rfl

lemma net_apply (y : Wave) (i : Cal) : net y i = pair (note i.tone) y := rfl

lemma audible_apply (t : ℝ) (y : Wave) : audible t y = hear t (atTime y t) := rfl

lemma pair_mix (x : Tune) (y : Wave) : pair (mix x) y = ⟪x, net y⟫_ℂ :=
  pair_player ..

lemma pair_mixAt (t : ℝ) (x : Tune) (y : SField WaveIx) :
    pair (mixAt t x) y = ⟪x, hear t y⟫_ℂ :=
  pair_player ..

lemma tunePow_apply (s : ℝ) (x : Tune) (i : Cal) :
    tunePow s x i = (((i.vol : ℝ) ^ s : ℝ) : ℂ) * x i := rfl

end

class Mode [Request] [Design] [Moment] : Prop where
  tau_ringKey (i : Tone) : tau (ringKey i) = i.freq

  finite_note (i) : FinSupp (note i)
  atTime_note (i t) : atTime (note i) t = oneAt t i
  tt_note (i) : projectTT (note i) = note i
  mirror_note (i) : reflectWave .wall (note i) = note i
  inversion_note (i : Tone) : reflectWave .inversion (note i) = (i.parity : ℂ) • note i
  cbar_note (i) : cbar (note i) = note i.flip
  csp_note (f) (i : Tone) : csp f (note i) = f i.1 (ringKey i) i.vol • note i
  cone_note (i : Tone) {w : ℝ} (hw : 0 ≤ w) : InCone w (note i)
  opD_note (i) : Action.opD (note i) = 0
  bound_note (s : ℝ) (i : Tone) :
    wnorm (full s) (note i) ≤ 3 ^ |s| * (i.vol : ℝ) ^ s * √Yperiod

  finite_mix (x : Tune) : FinSupp (mix x)
  atTime_mix (x : Tune) (t : ℝ) : atTime (mix x) t = mixAt t x
  tt_mix (x : Tune) : projectTT (mix x) = mix x
  mirror_mix (x : Tune) : reflectWave .wall (mix x) = mix x
  inversion_mix (x : Tune) : reflectWave .inversion (mix x) = mix (Tune.inv x)
  cbar_mix (x : Tune) : cbar (mix x) = mix (Tune.rev x)
  cone_mix (x : Tune) {w : ℝ} (hw : 0 ≤ w) : InCone w (mix x)
  csp_mix (f) (x : Tune) :
    csp f (mix x) = mix (Tune.diag (fun i => f i.sign (ringKey i.tone) i.vol) x)
  opD_mix (x : Tune) : Action.opD (mix x) = 0
  net_mix (x : Tune) : net (mix x) = (Yperiod : ℂ) • x
  wnorm_mix (x : Tune) : wnorm 1 (mix x) = √Yperiod * ‖x‖
  net_integral (y : Wave) (hy : Fits 1 y) :
    net y = ∫ t, audible t y ∂timeVol

  finite_mixAt (t : ℝ) (x : Tune) : FinSupp (mixAt t x)
  tt_mixAt (t : ℝ) (x : Tune) : sprojectTT (mixAt t x) = mixAt t x
  mirror_mixAt (t : ℝ) (x : Tune) : sreflectWave .wall (mixAt t x) = mixAt t x
  inversion_mixAt (t : ℝ) (x : Tune) : sreflectWave .inversion (mixAt t x) = mixAt t (Tune.inv x)
  scbar_mixAt (t : ℝ) (x : Tune) : scbar (mixAt t x) = mixAt t (Tune.rev x)
  sp_mixAt (f t) (x : Tune) : RM.sp f (mixAt t x) =
    mixAt t (Tune.diag (fun i => f i.sign i.vol) x)
  hear_mixAt (t : ℝ) (x : Tune) : hear t (mixAt t x) = x
  wnorm_mixAt (t : ℝ) (x : Tune) : wnorm 1 (mixAt t x) = ‖x‖
  bound_mixAt (s t : ℝ) (x : Tune) :
    wnorm (spat s) (mixAt t x) ≤ 3 ^ |s| * ‖tunePow s x‖

  mixAt_hear (t : ℝ) (y : SField WaveIx) :
    mixAt t (hear t y) = RM.sp (fun _ n => if n ≤ mid then 1 else 0)
      (sprojectTT ((2 : ℂ)⁻¹ • (y + sreflectWave .wall y)))
  hear_sp (t f y) :
    hear t (RM.sp f y) = Tune.diag (fun i => f i.sign i.vol) (hear t y)
  continuous_hear : Continuous (fun z : ℝ × SField WaveIx => hear z.1 z.2)
  hear_wall (t y) : hear t (sreflectWave .wall y) = hear t y
  hear_inversion (t y) : hear t (sreflectWave .inversion y) = Tune.inv (hear t y)
  hear_scbar (t y) : hear t (scbar y) = Tune.rev (hear t y)
  norm_hear_le (t : ℝ) {y : SField WaveIx} (hy : Fits 1 y) :
    ‖hear t y‖ ≤ wnorm 1 y
  bound_hear (s t : ℝ) {y : SField WaveIx} (hy : Fits (spat s) y) :
    ‖tunePow s (hear t y)‖ ≤ 3 ^ |s| * wnorm (spat s) y

  eyeMix_linear : IsLinearMap ℝ eyeMix
  cm_eyeMix (x : Tune) : Cm ESU ∞ (eyeMix x)

class ModeAPI : Prop where
  mode [Request] [Design] [Moment] : Mode

  finite_basis (i) : FinSupp (basis i)
  pair_basis (i j : Tone) : pair (basis i) (basis j) = if i = j then 1 else 0
  mirror_basis (i) : sreflectWave .wall (basis i) = basis i
  inversion_basis (i : Tone) : sreflectWave .inversion (basis i) = (i.parity : ℂ) • basis i
  scbar_basis (i) : scbar (basis i) = basis i.flip
  tt_basis (i) : sprojectTT (basis i) = basis i
  sp_basis (f) (i : Tone) : RM.sp f (basis i) = f i.1 i.vol • basis i
  pair_oneAt (t) (i j : Tone) : pair (oneAt t i) (oneAt t j) = if i = j then 1 else 0
  bound_oneAt (s t : ℝ) (i : Tone) :
    wnorm (spat s) (oneAt t i) ≤ 3 ^ |s| * (i.vol : ℝ) ^ s

  energy_eyeMix : ∃ C : ℝ, 0 < C ∧
    ∀ [Request] [Design] [Moment] (t : ℝ) (x : Tune), Tune.real x →
      let a := ‖tunePow (3 / 2) x‖ ^ 2
      let b := ∫ q in {q | 0 ≤ S3.z q}, ‖eyeMix x (t, q)‖ ^ 2 ∂area3
      a ≤ C * b ∧ b ≤ C * a

attribute [instance] ModeAPI.mode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
