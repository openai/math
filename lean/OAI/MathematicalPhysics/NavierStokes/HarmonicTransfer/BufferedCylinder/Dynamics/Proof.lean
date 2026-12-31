module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.ClosureOfPicardBox
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.TransportAndBoxGain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Roll.SolutionAndEndpointSymmetry

/-!
# Root unwinding dynamics: main theorems
-/

open OAI.Analysis.AsymptoticField.Signature OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

theorem physical [NearlyInternal.ColKernelTheory] :
    PhysicalTheory where
  api := {
    bounds := FG.snapshot
    reg_family := by
      intro T f D o p
      have h : RF T f D := ⟨p, o⟩
      exact ⟨h.S, h.raw⟩
    orient_raw := fun h g => (FG.turnOf h g).raw
    plot_far := fun p => (trace_plot p).far
    plot_raw_small := small_plot
  }

theorem dynamics [NearlyInternal.ColKernelTheory] :
    DynamicTheory where
  api := {
    localBox := fun r _ => localBox_aux r
    boxBound := fun r _ => boxBound_aux r
    initial_admissible := initial_aux
    plot_initial := plot_initial_aux
    small_rhs := small_rhs_aux
    ni_rhs := ni_rhs_aux
    plot_rhs := plot_rhs_aux
    congr_rhs := congr_rhs_aux
    orient_stage := orient_stage_aux
    plot_turn := plot_turn_aux
    orient_box := orient_box_aux
    orient_initial := orient_initial_aux
    orient_rhs := orient_rhs_aux
  }

theorem drive [DynamicTheory] [Sig.SolveTheory] [Sig.FlowTheory] :
    DriveTheory where
  api := {
    tracks_follow := fun hk h _ _ ha hA => Roll.tracks_follow hk h ha hA
    unique_tracks := fun hk h _ _ hX hY _ ha e => Roll.unique_tracks hk h hX hY ha e
    tracks_orient := fun h _ hX => Roll.tracks_orient h hX
    tracks_match := fun h _ hX => Roll.tracks_match h hX
    tracks_affine := Roll.tracks_affine
    good_affine := Roll.good_affine
    good_orient := Roll.good_orient
    symmetric_finish := Roll.symmetric_finish
    plot_tracks := Roll.plot_tracks
    plot_time := fun hk h _ hX _ hf => Roll.plot_time hk h hX hf
    reg_tracks := fun hk h _ hX _ hf => Roll.reg_tracks hk h hX hf
  }

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
