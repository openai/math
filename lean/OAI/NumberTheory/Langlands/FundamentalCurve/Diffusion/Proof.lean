module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LieDiffusionVanishing.LevelStatement
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.LieTheory.Langlands.SmoothBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiffusionTheory.DiffusionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Triangle
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Mobile
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.TapeStage
import OAI.NumberTheory.Langlands.WaveHeight

/-!
# Diffusion vanishing in a phase with full tape

Uses the P1 spectral identity and tape height formula.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open ArithmeticIntersections Jet

public theorem proof
    [HaveTapeTransfer] [ModesTheory.{0}] [TinyTheory.{0}] [WaveTheory.{0}]
    [KernelAPI] [SetupAPI] [DegreeAPI] [TiltAPI] [RectangleTheory] :
    DiffusionTheory := by
  refine ⟨?_⟩
  intro R _ P L t G _ _ _ _ _ l m W hp hf hw
  have wave := waveBounds hw
  apply vanishes (frame W) (cost m.retainedᶜ m.law) wave
  intro w hw'
  suffices h : Tickets l m.sample (cost m.retainedᶜ m.law) w from
    ⟨h.stage.room⟩
  exact {
    pos := hw'
    setup := hp.jetSetup
    degree := hp.jetSetup.degreeLaws hf
    affine := fun ha => hp.affine.modeEnergy hp.spectral_energy _ _ ha
    finite := fun ha => wave.smooth ha.smooth
    thick := by
      intro a ha
      have reg : l.Regular a := by
        apply (hp.energy_ne_top _).mp
        rw [hp.spectral_energy.eq_spectralEnergy a.signal.isSignal a.signal.nonneg]
        exact wave.smooth ha.smooth
      exact ⟨hp.firm reg,ha.mass_lt,_,dist_self _,ha.smooth.continuous.lowerSemicontinuous⟩
    rect := fun h => RectangleTheory.second hp.jetSetup hp.jetSetup h hw'.le
  }
public theorem level_vanishing
    [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}] [DiffusionTheory] :
    LieDiffusionVanishing := by
  refine ⟨?_⟩
  intro R _ P G _ _ _ _ _ m h
  obtain ⟨t,l,hf,hp⟩ := h.hasWitness
  refine ⟨hp.spectral_energy.spectrum.isLieWave,fun W hW => ?_⟩
  have hj := DiffusionTheory.pureJump hp hf hW
  unfold LieWave.PureJump at hj
  refine ⟨hj, fun v => by simp [LieWave.A,hj], ?_⟩
  intro f hf hsym h0
  obtain ⟨hi,hval⟩ := hW.decomp hf hsym h0
  have : W.diff f = 0 :=
    Finset.sum_eq_zero fun i _ => ContinuousMultilinearMap.map_coord_zero _ 0 (hj i)
  exact ⟨hi, by simpa [this] using hval⟩
