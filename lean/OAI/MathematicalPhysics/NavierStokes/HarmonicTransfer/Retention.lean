module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Inherit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Surfaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Short
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Which reels the finale retains

Paper II A14–17. Times and readings of the long, short and impulse
stages: values of cell fields, and the recursive description of
the actual vacuum (branches and exterior). For using properties
proved on individual stages, we provide a record of when the
final solution agrees exactly with them.

We include the impulse stage interface itself (counterpart
of the long and short interfaces imported here).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## The impulse record

Paper II A17. The correction on the kick window with collars. Extends
the short history to include the rest of the incident flow (both fine ports),
retaining the scroll structure on a narrow-cap tile. The change in vacua
(besides incident) registers through a new jump. It has an extra smallness
and is responsible for changes measured in exterior vacuum.
-/

namespace HarmonicTransfer.Impulse

open Analysis.AsymptoticField FiberEquations ThroughLayer ChamberSolution
open scoped FastPack FastScroll

variable [Scale] [Params] [Capacity]

/-- Where kick should agree with the short stage. -/
def common (p : Prompt) := {t | t ∈ clock.dom ∧ (t ≤ start ∨ p.kick = 0)}

class Record where
  scroll : Prompt → 𝓡 → Scroll tile
  jump : Prompt → 𝓡 → Addendum wide

variable [Short]

abbrev older (p : Prompt) (σ : 𝓡) :=
  Short.scroll .full (p.request σ)

variable [EmissionCurve]

/-- Precondition from archiving the short history, before impulse. -/
class Before : Prop where
  positive {r : Request} : r.OK → ∀ b i, ∀ {s}, s ∈ Segment.full.flimsy.qSlab.dom →
    0 < ((Short.scroll .full r).cell b i s).film.m

variable [Skyline] [Record]

namespace Record

structure Good (p : Prompt) (σ : 𝓡) : Prop where
  sound : (scroll p σ).Sound σ
  ferries : (scroll p σ).Ferries clock.dom
  calibre : (scroll p σ).Calibre
  play : (scroll p σ).Play (jump p σ) (older p σ) id (fun _ => 1) p.kick.veil
  blank : ∀ t ∈ common p, (jump p σ).Blank t
  seam : SameStory (nodes (common p)) (scroll p σ).story (older p σ).story
  derivative_norm : ‖EmissionCurve.Shoal.derivative (jump p σ)‖ ≤ scalePowerNorm (-0.2)
  budget : ∃ F g, ∀ t ∈ clock.dom,
    EmissionCurve.Shoal.Budget (jump p σ) 0 F g t (Match.steps (rate t))
      ‖K‖⁻¹ ‖K‖⁻¹ (scalePowerNorm (-2.45))

end Record

class RecordOK : Prop where
  good {p : Prompt} : p.OK → ∀ {σ}, σ ∈ loose → Record.Good p σ
  story : RigOn (fun z => (Record.scroll z.1 z.2).story) (promptSet ×ˢ loose)
  jump : RigOn (fun z => Record.jump z.1 z.2) (promptSet ×ˢ loose)

end HarmonicTransfer.Impulse

namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set ThroughLayer
open EmissionCurve.Shoal (sheet)
open scoped FastPack

/-! ## Terminal times and changeovers -/

section

variable [Scale] [Params] {t : 𝓡}

def longTimes := late ∩ Iio CylinderEvolution.stop
def shortTimes := late ∩ Ioi FocusingFixedPoint.start
def changeover := late ∩ {t | ThroughLayer.Overlap t}

omit [Params] in
private lemma frozen_lt_stop : frozen < CylinderEvolution.stop := by
  unfold frozen CylinderEvolution.stop
  linarith only [dawn_pos]

lemma changeover_long : changeover ⊆ longTimes :=
  fun _ ht => ⟨ht.1, lt_trans (Overlap.adjacent ht.2).lt_frozen frozen_lt_stop⟩

lemma shortTimes_of_not_overlap (ht : t ∈ late) (h : ¬ ThroughLayer.Overlap t) :
    t ∈ shortTimes :=
  ⟨ht, lt_of_not_ge fun he => h (Overlap.start.mono he)⟩

variable [FarApart]

private lemma longStarts (ht : t ∈ late) : CylinderEvolution.start < t := by
  have e : seam - Slot.slot CylinderEvolution.start = 3 / 20 * Slot.t0 := by
    rw [seam, Slot.slot, CylinderEvolution.start, CylinderEvolution.duration_eq,
      neg_mul, mul_assoc, div_mul_cancel₀ _ Slot.hStar_pos.ne']
    ring
  have hp : 0 < seam - Slot.slot CylinderEvolution.start := e.symm ▸ mul_pos (by norm_num) Slot.t0_pos
  apply Slot.slot_strictMono.lt_iff_lt.mp
  refine (after_fringe.mp ht.1).lower (sub_pos.mp hp) ?_
  rw [e]
  trop []

lemma longTimes_mem : longTimes ⊆ CylinderEvolution.win.tile.dom :=
  fun _ ht => CylinderEvolution.win.sub ⟨(longStarts ht.1).le, le_of_lt ht.2⟩

lemma long_mem (ht : t ∈ late) (ho : ThroughLayer.Overlap t) : t ∈ CylinderEvolution.win.tile.dom :=
  longTimes_mem (changeover_long ⟨ht, ho⟩)

lemma short_mem (ht : t ∈ late) (hs : FocusingFixedPoint.start ≤ t) :
    t ∈ Segment.full.tile.dom := by
  refine Segment.full.win.sub ⟨hs, ?_⟩
  have h := Slot.term_lt_twice ht.2
  rw [Slot.term_slot] at h
  exact h.le.trans Time.stop_bound

lemma shortTimes_mem : shortTimes ⊆ Segment.full.tile.dom :=
  fun _ ht => short_mem ht.1 (le_of_lt ht.2)

private lemma overlap_lt (h : ‖t‖ ≤ ‖Dawn‖) : CylinderEvolution.overlap < t :=
  CylinderEvolution.overlap_lt_covered.trans
    (neg_lt_neg_iff.mp <| col_lt (neg_nonneg.mpr CylinderEvolution.covered_neg.le)
    (by simpa [CylinderEvolution.norm_covered] using h.trans_lt CylinderEvolution.duration_large))

omit [FarApart] in
lemma overlap_early (ht : t ∈ overlap) : t < CylinderEvolution.overlap :=
  Slot.slot_lt.mp ht.1.2

lemma overlap_changeover : overlap ⊆ changeover :=
  fun _ ht => ⟨ht.2, Overlap.start.mono
    ((overlap_early ht).trans (overlap_lt norm_pre_start.le)).le⟩

private lemma late_mid (hl : ‖t‖ ≤ ‖Dawn‖) (hr : t ≤ 0) : t ∈ late :=
  ⟨after_of_le (seam_onset.le.trans (Slot.term_le.mp (overlap_lt hl).le)),
    Slot.collar_lower Slot.one_mem_collar (Slot.slot_le.mpr (Slot.term_one.symm ▸ hr))⟩

lemma freeze_long {s : Segment} (ht : t ∈ s.tile.dom) : freeze t ∈ longTimes :=
  ⟨late_mid (Segment.norm_freeze ht).le (early_freeze t).neg.le,
    (freeze_le_frozen t).trans_lt frozen_lt_stop⟩

lemma late_change : -Dawn ∈ late :=
  late_mid (norm_neg _).le (neg_nonpos.mpr dawn_pos.le)

lemma clock_pos (ht : t ∈ Impulse.clock.dom) : 0 < t := by
  have hs : 0 < Impulse.start := Slot.term_one ▸ Slot.term_strictMono Slot.one_lt_kick
  refine (sub_lt_self_iff Impulse.start).mp (col_lt hs.le ?_)
  rw [norm_sub_rev, Impulse.norm_start]
  exact (Impulse.norm_sub_le ht).trans_lt (by trop [])

lemma clock_late : Impulse.clock.dom ⊆ late := by
  intro t ht
  refine ⟨after_of_le ((seam_onset.trans Slot.onset_lt_one).le.trans (Slot.term_le.mp ?_)),
    Impulse.slot_mem ht⟩
  rw [Slot.term_one]
  exact (clock_pos ht).le

lemma clock_shortTimes : Impulse.clock.dom ⊆ shortTimes :=
  fun _ ht => ⟨clock_late ht, FocusingFixedPoint.start_lt_dawn.trans
    ((neg_neg_of_pos dawn_pos).trans (clock_pos ht))⟩

lemma clock_short : Impulse.clock.dom ⊆ Segment.full.tile.dom :=
  clock_shortTimes.trans shortTimes_mem

section
omit [FarApart]

lemma clock_of (ht : t ∈ late) (h : Impulse.start ≤ t) : t ∈ Impulse.clock.dom :=
  ⟨ht.2, Or.inl (Slot.term_le.mp h)⟩

lemma longTimes_open : OpenRep longTimes := open_late.inter (OpenRep.Iio _)

lemma shortTimes_open : OpenRep shortTimes := open_late.inter (OpenRep.Ioi _)

lemma clock_open : OpenRep Impulse.clock.dom := by
  have h : OpenRep Impulse.window :=
    open_collar.inter (by
      simpa only [Fringe.rev] using Fringe.openRep_right Slot.collarWidth_pos Slot.kick)
  exact h.preimage ((NearlyInternalOn.const _).add
    (NearlyInternalOn.id.mul (NearlyInternalOn.const _)))

end
end

/-! ## Reading each stage -/

variable [Scale]

abbrev Reel.wet (f : Reel) : Gap.Vacuum := (f.vac, f.branch)

variable [EmissionCurve]

theorem Addendum.disc_current {τ ξ α : Tile 𝓡}
    {d : 𝓡 → Addendum (sheet τ ξ α)} (hd : Disc d) (t x) :
    Disc fun z => (d z).current t x := by
  have h := hd.map ((EmissionCurve.sea t x).restrictScalars 𝓡)
  exact (h.fst.map cre).prodMk (.pi (fun i => (h.snd.apply i).map cre))

/-- Reading one stage of the terminal solver.

* Use the scroll's interior cell readings.
* Keep the incident branch separate.
* To `old` (vacuum from an earlier stage, already retimed, rescaled or
  refilled as needed) add the jump solution from the scroll addendum.
-/
def Reel.stage {b : Tile Face} [CellCap b] {τ ξ α : Tile 𝓡}
    (p : 𝓡 → Scroll b) (φ : 𝓡 → AsymptoticVector3 → 𝓡)
    (old : Gap.Vacuum) (d : 𝓡 → Addendum (sheet τ ξ α)) : Reel := fun σ =>
  { cell := (p σ).cell
    inc := spate φ
    vac := fun t x => old.1 ((t, σ), x) + (d σ).current t x
    branch := fun i t y => old.2 i ((t, σ), y) + EmissionCurve.Shoal.shore cre i (d σ) (t, y) }

variable [Capacity] [Params] [FarApart]
  [Tune] [Harp] [MovingLoop] [MovingLoop.Wind] [Seam.Floe] [Prelude] [CylinderEvolution.Route]

def longOld (q : Prompt) : Gap.Vacuum :=
  Seam.heritage (fun p => (Slot.slot (CylinderEvolution.zeta p.1), p.2)) (Prelude.reel q).wet

def longReel (q : Prompt) : Reel :=
  let n σ := Harp.note (q.request σ)
  .stage (fun σ => CylinderEvolution.scroll (n σ)) q.slow.veil (longOld q)
    (fun σ => CylinderEvolution.addendum (n σ))

def shortOld (q : Prompt) : Gap.Vacuum :=
  (fun s => freezeSpeed s.1.1 • (longReel q s.1.2).vac (freeze s.1.1) s.2,
   fun i s => freezeSpeed s.1.1 • (longReel q s.1.2).branch i (freeze s.1.1) s.2)

variable [Short]

def shortReel (q : Prompt) : Reel :=
  .stage (fun σ => Short.scroll .full (q.request σ)) q.slow.veil (shortOld q)
    (fun σ => Short.jump .full (q.request σ))

/-! Unpacking exterior readings. -/

omit [Short] in
theorem long_vac (q : Prompt) (σ t : 𝓡) (x : AsymptoticVector3) :
    (longReel q σ).vac t x =
      let s := Slot.slot (CylinderEvolution.zeta t)
      let old := Prelude.reel q σ
      let jump := CylinderEvolution.addendum (Harp.note (q.request σ))
      Seam.below (old.vac s) (fun i => old.branch i s) x + jump.current t x := rfl

theorem short_vac (q : Prompt) (σ t : 𝓡) (x : AsymptoticVector3) :
    (shortReel q σ).vac t x =
      let jump : Addendum Segment.full.skin := Short.jump .full (q.request σ)
      freezeSpeed t • (longReel q σ).vac (freeze t) x + jump.current t x := rfl

variable [Impulse.Record]

def kickReel (q : Prompt) : Reel :=
  .stage (Impulse.Record.scroll q) q.trial.veil (shortReel q).wet (Impulse.Record.jump q)

theorem kick_vac (q : Prompt) (σ t : 𝓡) (x : AsymptoticVector3) :
    (kickReel q σ).vac t x =
      (shortReel q σ).vac t x + (Impulse.Record.jump q σ).current t x := rfl

variable [Finale]

/-- Times on which the final reel keeps each stage exactly.
Also records analytic dependence of the exterior value (cf.
`disc_current` for dependence via a jump). -/
class Retention : Prop where
  long {q : Prompt} : q.OK →
    (Finale.reel q).Sync changeover (longReel q)
  short {q : Prompt} : q.OK →
    (Finale.reel q).Sync
      (late ∩ Segment.full.tile.dom ∩ Iic (Slot.term Slot.kick)) (shortReel q)
  idle {q : Prompt} : q.OK →
    (Finale.reel q.idle).Sync (late ∩ Segment.full.tile.dom) (shortReel q)
  kick {q : Prompt} : q.OK →
    (Finale.reel q).Sync Impulse.clock.dom (kickReel q)
  rig {t x} : t ∈ late → x ∈ outside →
    RigOn (fun p => (Finale.reel p.1 p.2).vac t x) (promptSet ×ˢ loose)

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
