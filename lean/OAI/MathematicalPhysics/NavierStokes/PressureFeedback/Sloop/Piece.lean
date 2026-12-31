module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
import OAI.Analysis.AsymptoticField.Thicken
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The short launch paths before the clearance long solve

Paper III RX.e. There is one piece per possible launch in the
second regular winding. First are the local pieces through just one
gear transition. Last is longer: short through parking, then
all the way through the split, dip, recovery and ascent.

In particular, this last piece overlaps the subsequent solver's
time range into the first winding, by the **neck collar** (wider
than the regular winding collar).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Sloop

open Analysis.AsymptoticField Asymptotic.Wind Cadence WindingPlacement BufferedCylinder Set
open scoped FastCol

section

variable [Scale] [Params] [Day] [Act] [Encore] [Hall]

/-- Start at `t2.start i`. -/
def piece (i : ℕ) : Set 𝓡 :=
  if i < t2.m then (LaunchDepth.Track.pairBand t2)
    i else (LaunchDepth.Track.shortBand t2) i ∪ neckBand

theorem piece_pair {i} (hi : i < t2.m) : piece i = (LaunchDepth.Track.pairBand t2) i := ite_eq_left hi

theorem piece_last : piece t2.m = (LaunchDepth.Track.shortBand t2) t2.m ∪ neckBand :=
  ite_eq_right (lt_irrefl _)

variable [Interlude]

/-- Incident harmonic command. -/
def cmd (i : ℕ) (t : 𝓡) :=
  (LaunchDepth.Track.play t2 i).cmd t + reel.cmd t

/-- The time-cut on a launch path, before handing off to the
long solve on the overlap into the first winding. -/
def half := thicken neckT (Iic t1.launch)

/-- The calendar used both to build the pieces and to use them.

`half` indeed cuts the full launch paths after these pieces (right at
the end of the piece for the last launch). The neck reaches through
the overlap with the first winding. There, the commands already agree;
from the neck side and also from the first winding side it's still a
command-free zone. -/
class Almanac : Prop where
  before : (LaunchDepth.Track.early t2) ⊆ half
  overlap : half ∩ (LaunchDepth.Track.path t1) 0 ⊆ neckBand ∩ (LaunchDepth.Track.shortBand t1) 0
  overlap_first : EqOn reel.cmd t1.whole.cmd (half ∩ (LaunchDepth.Track.path t1) 0)
  path {i} : i ≤ t2.m → piece i ⊆ half ∩ (LaunchDepth.Track.path t2) i
  bridge : piece t2.m = half ∩ (LaunchDepth.Track.path t2) t2.m
  short {i} : i ≤ t2.m → (LaunchDepth.Track.shortBand t2) i ⊆ piece i
  start {i} : i ≤ t2.m → t2.start i ∈ piece i
  region {i} : i ≤ t2.m → OpenRep (piece i)
  ord {i} : i ≤ t2.m → (piece i).OrdConnected
  near {i s t} : i ≤ t2.m → t ∈ piece i → ‖s - t‖ < Cadence.collar → s ∈ piece i
  cmd_short (i) : EqOn (cmd i) (LaunchDepth.Track.play t2 i).cmd (LaunchDepth.Track.early t2)
  cmd_neck : EqOn (cmd t2.m) reel.cmd neckBand

end

/-! ## Proof -/

section

variable [Scale] [Params] [HarmonicTransfer.FarApart]

omit [Scale] in
theorem wind_le : Cadence.collar ≤ neckT := by tfast

private lemma neck_pause {c : LaunchDepth.Track}
    {W ε} (a : Timed c W ε) : neckT ≤ c.pause :=
  le_trans (by tfast) (a.wide.le.trans a.laws.width_le)

variable [Day] [Hall]

section

omit [HarmonicTransfer.FarApart]

theorem neck_lt_launch : neck < t1.launch := sub_lt_self _ (by norm_num)

theorem neck_gap : ‖t1.launch - neck‖ = 1 := by
  change ‖t1.launch - (t1.launch - 0.01)‖ = 1
  rw [sub_sub_cancel]
  norm_num

private theorem trim {t} (ht : t ∈ half) (h : neck ≤ t) : t ∈ neckBand := by
  rw [neckBand, thicken_Icc_iff neck_lt_launch.le (Real.exp_pos _)]
  refine ⟨fun k => ?_, thicken_close_Iic ht⟩
  rw [k.antisymm h, sub_self, norm_zero]
  exact Real.exp_pos _

end

variable [Act] [Encore] [GridOK]

theorem early_through : (LaunchDepth.Track.early t2) ⊆ half :=
  thicken_mono wind_le (Iic_subset_Iic.mpr <| GridOK.finish₂.trans_le neck_lt_launch.le)

private theorem neck_after {t} (ht : t ∈ neckBand) : t2.start t2.m < t := by
  have h : Fringe neckT neck t := Fringe.rev.mpr <|
    (mem_thicken_Ici (Real.exp_pos _)).mp (thicken_set_mono Icc_subset_Ici_self ht)
  refine h.lower
    (GridOK.finish₂ ▸ GridOK.timed₂.laws.start_lt le_rfl) ?_
  rw [← GridOK.finish₂, GridOK.timed₂.laws.norm_start le_rfl, GridOK.timed₂.speed]
  tfast

theorem half_before {t} (ht : t ∈ half) : t < t1.gate 0 := by
  refine Fringe.upper ((mem_thicken_Iic (Real.exp_pos _)).mp ht)
    (GridOK.timed₁.laws.launch_lt (Nat.zero_le _)) ?_
  rw [GridOK.timed₁.laws.norm_launch (Nat.zero_le _), GridOK.timed₁.speed]
  tfast

theorem half_early [Dates] {t} (ht : t ∈ half) : t < 0.30 :=
  ((half_before ht).trans
    (GridOK.timed₁.laws.gate_lt GridOK.h.pos GridOK.h.lt.le)).trans_eq Dates.gate_mark

variable [Routes]

private theorem into_path {i} (hi : i ≤ t2.m) :
    piece i ⊆ half ∩ (LaunchDepth.Track.path t2) i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [piece_last, Routes.routes₂.short le_rfl]
    exact union_subset
      (fun _ h => ⟨early_through h.2, h.1⟩)
      (fun _ h => ⟨thicken_mono le_rfl Icc_subset_Iic_self h,
        subset_thicken (Real.exp_pos _) (neck_after h).le⟩)
  · rw [piece_pair h, Routes.routes₂.pair h]
    exact fun _ k => ⟨early_through (Routes.routes₂.to_mono h le_rfl k.2), k.1⟩

private theorem bridge : piece t2.m = half ∩ (LaunchDepth.Track.path t2) t2.m := by
  refine (into_path le_rfl).antisymm ?_
  rw [piece_last, Routes.routes₂.short le_rfl]
  rintro t ⟨th, tp⟩
  rcases le_total t neck with k | k
  · exact Or.inl ⟨tp, subset_thicken (Real.exp_pos _) (k.trans_eq GridOK.finish₂.symm)⟩
  exact Or.inr (trim th k)

private theorem overlap : half ∩ (LaunchDepth.Track.path t1) 0 ⊆
    neckBand ∩ (LaunchDepth.Track.shortBand t1) 0 := by
  rw [Routes.routes₁.short (Nat.zero_le _)]
  rintro t ⟨th, tp⟩
  have h := Fringe.rev.mpr ((mem_thicken_Ici (Real.exp_pos _)).mp tp)
  rw [GridOK.timed₁.laws.start_zero] at h
  exact ⟨trim th (h.lower neck_lt_launch (by rw [neck_gap]; tfast)).le,
    tp, subset_thicken (Real.exp_pos _) (half_before th).le⟩

omit [GridOK] [HarmonicTransfer.FarApart] in
private theorem short {i} (hi : i ≤ t2.m) : (LaunchDepth.Track.shortBand t2) i ⊆ piece i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [piece_last]; exact subset_union_left
  · rw [piece_pair h, Routes.routes₂.pair_union h]
    exact subset_union_left

private theorem cmd_play {t} (ht : t ∈ neckBand) : (LaunchDepth.Track.play t2 t2.m).cmd t = 0 := by
  have a := GridOK.timed₂
  have b := thicken_mono (neck_pause a) Icc_subset_Ici_self ht
  rw [← GridOK.finish₂] at b
  rcases Routes.routes₂.split t2.m t with k | k
  · exact (Routes.routes₂.play_initial le_rfl k).2.2.trans
      (a.laws.short_after le_rfl b).cmd
  · exact (Routes.routes₂.play_suffix le_rfl k).2.2.trans (a.laws.after b).cmd

variable [LaunchDepth.Cabinet] [LaunchLabels.Address] [Interlude] [Recorded]

omit [Routes] in
private theorem overlap_zero : EqOn reel.cmd 0 (half ∩ (LaunchDepth.Track.path t1) 0) := by
  intro _ h
  apply Recorded.cmd_after
  rw [← GridOK.timed₁.laws.start_zero]
  exact thicken_radius_mono wind_le h.2

private theorem almanac : Almanac where
  before := early_through
  overlap := overlap
  overlap_first _ h := by
    rw [overlap_zero h]
    symm
    have a := GridOK.timed₁
    exact (a.laws.before (thicken_radius_mono (neck_pause a) h.1)).cmd
  path := into_path
  bridge := bridge
  short := short
  start hi := short hi (subset_thicken (Real.exp_pos _)
    (left_mem_Icc.mpr (GridOK.timed₂.laws.start_lt hi).le))
  region hi := by
    rcases hi.eq_or_lt with rfl | h
    · rw [bridge]
      exact (openRep_thicken_Iic (Real.exp_pos _) _).inter (LaunchDepth.Track.open_path t2 _)
    · rw [piece_pair h]
      exact LaunchDepth.Track.open_pairBand t2 _
  ord hi := by
    rcases hi.eq_or_lt with rfl | h
    · rw [bridge]
      exact (ordConnected_thicken ordConnected_Iic).inter (LaunchDepth.Track.ord_path t2 _)
    · rw [piece_pair h]
      exact LaunchDepth.Track.ord_pairBand t2 _
  near hi := by
    rcases hi.eq_or_lt with rfl | h
    · rw [bridge]
      exact fun t d => ⟨mem_thicken_of_close t.1 (d.trans_le wind_le), mem_thicken_of_close t.2 d⟩
    · rw [piece_pair h]
      exact mem_thicken_of_close
  cmd_short i _ h := by
    have a := thicken_radius_mono wind_le h
    rw [GridOK.finish₂] at a
    rw [cmd, Recorded.cmd_before a, add_zero]
  cmd_neck _ h := by rw [cmd, cmd_play h, zero_add]

end

theorem provideAlmanac : WStep (HarmonicTransfer.FarApart GridOK Routes Recorded) (: Almanac) := by
  filter_upwards
  intros
  exact almanac

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
