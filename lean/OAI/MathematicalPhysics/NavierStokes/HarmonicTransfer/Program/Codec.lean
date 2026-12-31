module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Coordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Encoding bore goals

Programs and regular ports are both read in sparse Cauchy
coordinates. Lift `HarmonicTransfer.exists_coordinates` and include the
unit conversion. Also give the `Cap.Goal` estimates on a history
of such jets.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Program

open Analysis.AsymptoticField VJet
open Real (exp)
open scoped FastCol FastPack FastVJet

variable [Scale] [Params] [Capacity]

/-- Cauchy coordinates at spatial origin, including velocity-unit conversion
(the jet is already expressed at the observation spatial scale). -/
def goalCode (j : Col (VJet degree)) (l : ObsKey degree) : 𝓡 :=
  (emissionTimescale * Rc)⁻¹ * observe degree (VJet.ceval j) 0 l

/-- Properties of `goalCode`. -/
structure Codec where
  pack : Col (VJet degree) →L[𝓡] Command degree
  bound : ‖pack‖ ≤ exp (-1)
  injective : Function.Injective pack
  reads : ⇑pack = goalCode

theorem codec [FarApart] [HarmTheory] [HarmColRecovery] : Nonempty Codec := by
  obtain ⟨a, b, inv, read⟩ := exists_coordinates degree
  -- Lift the coordinate map and its left inverse.
  let A := cLin (Col (VJet degree)) (Command degree) fun _ => a
  let B := cLin (Command degree) (Col (VJet degree)) fun _ => b
  have ha : LinDesc A _ := cLin_const _ _ a
  have hb : LinDesc B _ := cLin_const _ _ b
  refine ⟨⟨(emissionTimescale * Rc)⁻¹ • A, ?_, ?_, ?_⟩⟩
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha.norm).trans (by tfast)
  · have r : Function.LeftInverse B A := by
      intro j
      have h := represents_reprSeq j
      exact (hb.rep (ha.rep h)).eq_pt h fun _ => inv _
    have nz := inv_ne_zero (mul_pos Slot.emissionTimescale_pos Slot.Rc_pos).ne'
    exact fun _ _ h => r.injective (smul_right_injective _ nz h)
  · funext j l
    refine congrArg ((emissionTimescale * Rc)⁻¹ * ·) (show A j l = _ from ?_)
    have h := represents_reprSeq j
    have hz : VRep (fun _ => 0) (0 : AsymptoticVector3) := fun _ => Represents.zero
    refine (ha.rep h l).eq_pt (VJet.represents_iteratedPartialDeriv_ceval h hz l.word l.i) fun n => ?_
    have h' := read _ _ ((reprSeq j n).pot_eval 0) l
    rwa [VJet.taylor_eval, VJet.cut_self] at h'

/-- History in goal lanes. -/
def writeGoal (u : 𝓡 → Col (VJet degree)) : Cap.Goal := fun l =>
  TrigonometricField.build timeTile (fun t => goalCode (u t) l)

/-- The lanes record the history faithfully on the time tile. -/
def Written (u : 𝓡 → Col (VJet degree)) : Prop :=
  ∀ l, ∀ t ∈ timeTile.dom, writeGoal u l t = goalCode (u t) l

theorem Written.read {u} (h : Written u) (l) {t} (ht : t ∈ timeTile.dom) :
    cre (writeGoal u l t) = goalCode (u t) l := by
  rw [h l t ht, cre_ofReal]

namespace Codec

variable (c : Codec)
include c

theorem writes {u : 𝓡 → Col (VJet degree)} {A M : ℝ} (w : Width)
    (reg : Regular u)
    (jet : ∀ t ∈ timeTile.dom, JetBound {v | ‖v‖ ≤ w.tRate⁻¹} u t A)
    (hA : 0 ≤ A) (hm : exp (-1) * A ≤ M) :
    (‖writeGoal u‖ ≤ M ∧ ∀ l, Cap.Slow w (writeGoal u l)) ∧ Written u := by
  refine Cap.build_goal w ((mul_nonneg (Real.exp_pos _).le hA).trans hm)
    (fun l t => goalCode (u t) l) ?_ ?_ <;> rw [← c.reads]
  · exact fun l => (reg.clm c.pack).apply l
  · exact fun _ t ht => (((jet t ht).clm c.pack).apply _).mono
      ((mul_le_mul_of_nonneg_right c.bound hA).trans hm)

theorem disc {u : 𝓡 → 𝓡 → Col (VJet degree)} (h : ∀ z, ‖z‖ < 1 → Written (u z))
    (hd : ∀ t, Disc (fun z => u z t)) :
    Disc (fun z => writeGoal (u z)) := by
  refine Disc.pi fun l => TrigonometricField.disc_iff.mpr fun t ht =>
    ((((hd t).map c.pack).apply l).map (algebraMapCLM 𝓡 𝓒)).congr fun z hz => ?_
  rw [h z hz l _ ht, c.reads]
  rfl

theorem variation {u v : 𝓡 → Col (VJet degree)} (hu : Written u) (hv : Written v)
    {δ : ℝ} (hn : ∀ t, ‖u t - v t‖ ≤ δ) :
    ‖writeGoal u - writeGoal v‖ ≤ δ := by
  have h : ‖c.pack‖ ≤ 1 :=
    c.bound.trans (by tfast)
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hn 0))).mpr fun l =>
    TrigonometricField.norm_le fun t ht => ?_
  rw [Pi.sub_apply, TrigonometricField.sub_apply, hu l _ ht, hv l _ ht, ← c.reads,
    ← map_sub, norm_algebraMap, norm_one, mul_one, ← Pi.sub_apply, ← map_sub]
  exact (norm_le_pi_norm _ _).trans ((c.pack.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (hn _)))

end Codec
end HarmonicTransfer.Program

end

end OAI.MathematicalPhysics.NavierStokes
