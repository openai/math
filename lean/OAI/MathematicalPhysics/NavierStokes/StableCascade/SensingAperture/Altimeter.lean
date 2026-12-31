module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Basic
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Geometry

/-!
# From rough velocity pulses to primitive input

Càdlàg histories of velocity (and, separately, variation) in CW side
coordinates. We assume extensions beyond the aperture time interval
for the spatial jet bounds (`MCad` norm); vacuum need only be checked
at moderate hypertimes projecting to that interval.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-- History at each side offset. -/
abbrev Dial := AsymptoticVector3 → MCad AsymptoticVector3

/-- Input bounds and vacuum constraints. -/
structure Dial.Ok (u : Dial) : Prop where
  reg : RegularOn u room
  jet : ∀ x ∈ room, JetBound room u x old
  symm : ∀ t ∈ Hyper.colRange times, ∀ x ∈ room,
    (jacobianWithin univ (fun y => u y t) x).IsSymm
  div : ∀ t ∈ Hyper.colRange times, ∀ x ∈ room,
    (jacobianWithin univ (fun y => u y t) x).trace = 0

/-- Time primitive based at aperture approach. -/
def Dial.primitive (u : Dial) : Field :=
  fun t x => MCad.ii tApproach t (u x)

/-- The pair of velocity histories. -/
structure Altimeter where
  velocity : Dial
  variation : Dial

def Altimeter.Ok (z : Altimeter) :=
  Dial.Ok z.velocity ∧ Dial.Ok z.variation

lemma Dial.sub (u : Dial) (s t : 𝓡) (x : AsymptoticVector3) :
    u.primitive t x - u.primitive s x = MCad.ii s t (u x) :=
  MCad.ii_sub _ _ _ _

namespace Dial.Ok

variable {u : Dial} (hu : u.Ok)
include hu

omit p hu in
private lemma regEval (t : Hyper ℝ) :
    Regular (MCad.eval t : MCad AsymptoticVector3 →L[𝓡] AsymptoticVector3) :=
  regular_dcLinear _ (NearlyInternalOn.atCad NearlyInternalOn.id (.const _))

lemma reg_eval (t : Hyper ℝ) : RegularOn (fun y => u y t) room :=
  (regEval t).after hu.reg

lemma jet_eval (t : Hyper ℝ) (x : AsymptoticVector3) (hx : x ∈ room) :
    JetBound room (fun y => u y t) x old :=
  (hu.jet _ hx).clm_maps _ (regEval t) fun f hf => (f.norm_apply_le _).trans hf

/-- Each Jacobian entry itself gives a history, by differentiation in `MCad`. -/
private lemma entry {x : AsymptoticVector3} (hx : x ∈ room) (i j : Fin 3) :
    ∃ f : MCad 𝓡, (∀ t, f t = jacobianWithin univ (fun y => u y t) x i j) ∧
      ∀ t, MCad.ii tApproach t f = jacobianWithin univ (u.primitive t) x i j := by
  let π : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj i
  have h := (hu.jet _ hx).reg.cdr
  obtain ⟨f, he, hi⟩ := MCad.exists_map_ii (ILinear.clm π)
    (dirDerivWithin univ (asymptoticUnitVec j) u x)
  refine ⟨f, fun t => (he t).trans ?_, fun t => (hi _ t).trans ?_⟩
  · exact congrArg π (h.dirDerivWithin_clm (MCad.eval t) (asymptoticUnitVec j)).symm
  · exact congrArg π (h.dirDerivWithin_clm (MCad.ii _ t) (asymptoticUnitVec j)).symm

/-- A valid input gives a primitive suitable for synthesis. -/
lemma pool : Pool u.primitive := by
  have r (t) : Regular (MCad.ii tApproach t : MCad AsymptoticVector3 →L[𝓡] AsymptoticVector3) :=
    regular_dcLinear _ (MCad.iLinear_ii _ _).ni
  have sub {t : 𝓡} (ht : t ∈ times) :
      Hyper.colRange (uIcc tApproach t) ⊆ Hyper.colRange times :=
    fun _ hz => ⟨hz.1, times_sub approach_mem_times ht hz.2⟩
  constructor
  · have h : NearlyInternalOn (fun p => (tApproach, p.1, u p.2)) (times ×ˢ room) :=
      (NearlyInternalOn.const _).prod (NearlyInternalOn.id.fst.prod hu.reg.ni.liftRight)
    have g := MCad.ni_ii.after h -- infer before unifying (faster)
    exact g
  · exact fun t _ => (r t).after hu.reg
  · intro t ht x hx
    exact ((hu.jet _ hx).clm_regular _ (r t)).mono (mul_le_of_le_one_left (Real.exp_nonneg _)
      ((MCad.opNorm_ii_le _ _).trans (times_diff ht approach_mem_times)))
  · intro t _ s _ x hx
    rw [u.sub, mul_comm]
    exact MCad.norm_ii_le fun _ _ => (MCad.norm_apply_le _ _).trans (hu.jet _ hx).norm
  · intro t ht x hx
    ext i j
    rw [Matrix.transpose_apply]
    obtain ⟨f, hf, ef⟩ := hu.entry hx j i
    obtain ⟨g, hg, eg⟩ := hu.entry hx i j
    rw [← ef, ← eg]
    apply MCad.ii_congr
    intro r hr
    rw [hf, hg]
    exact (hu.symm _ (sub ht hr) x hx).apply i j
  · intro t ht x hx
    choose f h e using fun i => hu.entry hx i i
    calc
      _ = MCad.ii tApproach t (∑ i, f i) := by rw [map_sum]; simp [e, Matrix.trace]
      _ = MCad.ii tApproach t 0 := by
        apply MCad.ii_congr
        intro r hr
        change MCad.eval r _ = MCad.eval r _
        rw [map_sum, map_zero]
        simpa only [MCad.eval_apply, h] using! hu.div _ (sub ht hr) _ hx
      _ = 0 := map_zero _

end Dial.Ok

open Hyper

/-- Comparison on hypertimes implies Lipschitz-norm comparison in primitive. -/
lemma Dial.agrees {I : Set 𝓡} (hI : I.OrdConnected) {u : Dial} {v : Field} {M : ℝ}
    (hv : ∀ x ∈ room, NearlyInternalOn (fun t => v t x) I)
    (h : ∀ t ∈ colRange I, ∀ x ∈ room, ‖u x t - v t.col x‖ ≤ M) :
    Agrees I u.primitive v M := by
  intro t ht s hs x hx
  have sub := hI.uIcc_subset ht hs
  have curve := MCad.traces_ofCurve ((hv x hx).mono sub)
  rw [u.sub, ← curve.ii_eq_intervalIntegral_colRange, ← map_sub, mul_comm]
  exact MCad.norm_ii_le fun r hr => by
    rw [MCad.sub_apply, curve _ hr]
    exact h r ⟨hr.1, sub hr.2⟩ x hx

/-- Instance of the aperture ticket for a velocity payload. -/
abbrev Altimeter.Booked [FarApart] (z : Altimeter) (chart : Field) (clock : 𝓡 → 𝓡) :=
  Ticket chart z.velocity.primitive z.variation.primitive clock

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
