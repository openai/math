module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.ShortTimeLaunchEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Buffer

/-!
# Waveforms for rhythmic launches and station masks

Both `exists_motif` and the station `port` fact are built from a chirp.
The motif χ oscillates with mean one; after subtracting that mean,
a primitive costs the same, before even accounting for the inverse-frequency
gain after phasing.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField PressureFeedback Cadence Set Filter
open scoped FastCol

variable [Scale]

namespace Layer

open Metric

/-- Periodic primitive after centering. -/
def beat (f : 𝓡 → 𝓡) (x) := intervalIntegral 0 x (fun z => f z - 1)

namespace Loop

variable {f : 𝓡 → 𝓡} (h : Loop f)
include h

private lemma centered : Regular (fun z => f z - 1) := h.reg.sub (.const _)

lemma reg' : Regular (beat f) := regular_intervalIntegral_right h.centered 0

lemma primitive (x) : dirDerivWithin univ 1 (beat f) x = f x - 1 :=
  dirDerivWithin_of_hasDerivAt (hasDerivAt_intervalIntegral h.centered.ni _ _)

lemma jet' (x) : JetBound (closedBall 0 1) (beat f) x 1 :=
  cjet_intervalIntegral_unit_period h.centered (fun z => congrArg (· - 1) (h.periodic z))
    (by simp [intervalIntegral_sub (h.reg.ni.mono (subset_univ _)) (.const _), h.mean])
    (fun z => ((h.jet z).sub (.const _)).mono (by simp))
    (by simp) x

end Loop

private lemma square {f : 𝓡 → 𝓡} (reg : Regular f) (per : Function.Periodic f 1)
    (jet : ∀ x, JetBound (closedBall 0 1) f x 1)
    (mean : intervalIntegral 0 1 (fun x => f x ^ 2) = 1) :
    Loop (fun x => f x ^ 2) :=
  ⟨fun x => congrArg (· ^ 2) (per x), reg.pow _,
    fun x => ((jet x).pow _).mono (by simp), mean⟩

lemma exists_motif : Nonempty Motif := by
  obtain ⟨f, reg, per, mean, jet, arc⟩ :=
    FinalInsertion.Arcs.chirp_exists (WindingPlacement.center none)
  refine ⟨_, square reg per jet mean, fun x hx => ?_⟩
  exact WindingPlacement.Fans.fan_mono (by norm_num) (arc x (fun z => hx (by simp [z])))

variable [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day]
  [Act] [Params] [HarmonicTransfer.Material.Farm]
  [FinalInsertion.Collars] [FinalInsertion.CollarLaw]

lemma port (s : FinalInsertion.Station) : Loop (fun z => s.chirp z ^ 2) :=
  square (FinalInsertion.CollarLaw.chirp_regular s) (FinalInsertion.CollarLaw.chirp_period s)
    (FinalInsertion.CollarLaw.chirp_jet s) (FinalInsertion.CollarLaw.chirp_integral s)

end Layer

variable [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Day] [Act] [Motif]

/-- Vertical primitive of rhythm minus one. -/
def linger (y : AsymptoticVector3) := kappa⁻¹ * Layer.beat Motif.χ (WindingPlacement.cue y)

lemma linger_regular : Regular linger := (RegularOn.const _).mul
    (Motif.loop.reg'.after WindingPlacement.cue_regular)

lemma rhythm_regular : Regular rhythm := Motif.loop.reg.after WindingPlacement.cue_regular

lemma rhythm_h (y) (i : Fin 3) (hi : i ≠ 2) :
    dirDerivWithin univ (asymptoticUnitVec i) rhythm y = 0 := by
  change dirDerivWithin univ _ (fun x => Motif.χ (WindingPlacement.cue x)) _ = _
  rw [(Motif.loop.reg.regAt univ_mem).cdr.dirDerivWithin_after
    (WindingPlacement.cue_regular.regAt univ_mem).cdr, WindingPlacement.dirDerivWithin_cue]
  simp [asymptoticUnitVec, hi.symm, dirDerivWithin]

variable [Params]
wvariable GridOK

lemma dirDerivWithin_linger (x d : AsymptoticVector3) :
    dirDerivWithin univ d linger x = (rhythm x - 1) * d 2 := by
  exact (WindingPlacement.phased Motif.loop.reg' ..).trans (by rw [Motif.loop.primitive]; rfl)

variable [HarmonicTransfer.FarApart]

omit [Motif] in
lemma cue_map {P : Set AsymptoticVector3} (h : ∀ v ∈ P, ‖v 2‖ ≤ waxZ⁻¹) (y) :
    PositiveOrderJetBound P WindingPlacement.cue y (Metric.closedBall 0 1) :=
  WindingPlacement.cue_jet (fun v hv => by
    rw [norm_mul, GridOK.norm_kappa]; trop [h v hv]) _

lemma rhythm_jet {P : Set AsymptoticVector3} (h : ∀ v ∈ P, ‖v 2‖ ≤ waxZ⁻¹) (y) :
    JetBound P rhythm y 1 := (Motif.loop.jet _).comp (cue_map h y)

lemma linger_jet (y) : JetBound (rowDirs waxZ) linger y (rate 800)⁻¹ :=
  ((JetBound.const _).mul ((Motif.loop.jet' _).comp (cue_map (fun _ hv => hv.2) y))).mono (by
    rw [norm_inv, GridOK.norm_kappa, mul_one])

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
