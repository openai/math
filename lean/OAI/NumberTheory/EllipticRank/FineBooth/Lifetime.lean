module

public import OAI.NumberTheory.EllipticRank.FineBooth.Prox
public import OAI.NumberTheory.RankCircuits.Dynamo.Run
public import OAI.NumberTheory.RankCircuits.Dynamo.ZoomTerm

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

set_option synthInstance.maxSize 4096
variable {z : Archive}

open Zoom

instance : S.Light footprint := ⟨by trop [footprint_card]⟩

def life (v : Site) :=
  S.res' (final.barrier v) (by trop [final_good.barrier_bounds v])

@[legal] theorem legal_life : Legal life := by unfold life; legal

theorem life_nn (v) : 0 ≤ life v := by
  unfold life Scale.res'
  rtrop [final_good.barrier_bounds v]

theorem life_step {v} (t : final.On v) :
    (final.dist 0 v).E (fun i => life (final.wire v i)) + 1 ≤ life v := by
  have b := final_good.barrier_bounds v
  have k := final_good.barrier_step t damp_zero
  have m : 0 ≤ (final.dist 0 v).avg (fun p => final.barrier (final.wire v p)) := by
    focus_sum; exact fun _ => (final_good.barrier_bounds _).1
  unfold life Scale.res'
  rw [← Weights.res_avg]
  · rtrop
  exact fun p => by trop [final_good.barrier_bounds (final.wire v p)]

theorem principle (f : Site → S.R) (l : Legal f) (C : S.R)
    (base : ∀ v, ¬final.On v → f v ≤ C)
    (step : ∀ v, final.On v → f v ≤ (final.dist 0 v).E (fun i => f (final.wire v i)))
    (v : Site) :
    f v ≤ C := by
  by_cases t : final.On v
  · have : f (ival (foot v)) - C ≤ life (ival (foot v)) * 0 := by
      apply absorb (fun u : Foot => f (ival u) - C) (fun u => life (ival u))
        (by legal) (by legal) 0 _ le_rfl
      intro u
      refine ⟨life_nn _,?_⟩
      by_cases q : final.On (ival u)
      · right
        refine ⟨final.dist 0 (ival u),fun i => foot (final.wire (ival u) i),?_⟩
        simp only [final_good.foot_wire q]
        refine ⟨life_step q,?_⟩
        atom_sum
        cash [step _ q]
      left; cash [base _ q]
    rwa [atFoot (final_good.mem t),mul_zero,sub_nonpos] at this
  exact base _ t
