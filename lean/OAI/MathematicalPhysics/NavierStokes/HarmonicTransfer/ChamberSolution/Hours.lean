module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.AsymptoticField.Thicken
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Times for physical verification

`ChamberSolution` handles the part of the slot from `ChargingGeometry.entry = 2/5` through
the end (`Slot.last`), plus overlaps. In a slot:

* `hours` = this whole interval. Includes a tiny collar on the left
  (valuation ball at entry), and the right collar of the slot.
* `first`: A4–6; from the left of this interval up to
  `Slot.onset = 1 - 0.9*t0` (excluding).
* `second`: A14–17 stages; from `seam = 1 - t0`
  (including a tiny collar on its left) through slot and collar end.
  So there is overlap in the long flight *before* port onset.

`late` and `overlap` are in **terminal time**, with
`s = Slot.slot t = 1 + t * hStar` converting to slot time.

We will also need the product with a stress disk: `base`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set

variable [Scale] [Params]

/-- Handoff from A4–6 into the long flight (slot time).
Before the incident ports turn on. -/
def seam := 1 - Slot.t0

def after (t : 𝓡) : Set 𝓡 := {s | t ≤ s ∨ ‖s - t‖ < Slot.tiny}

def before (t : 𝓡) : Set 𝓡 := {s | s ≤ t ∨ ‖s - t‖ < Slot.tiny}

def first : Set 𝓡 := after ChargingGeometry.entry ∩ Iio Slot.onset

def second : Set 𝓡 := after seam ∩ Slot.collar

def hours : Set 𝓡 := after ChargingGeometry.entry ∩ Slot.collar

/-- Terminal units for the second era. -/
def late : Set 𝓡 := Slot.slot ⁻¹' second

def overlap : Set 𝓡 := Slot.slot ⁻¹' (first ∩ second)

theorem open_disk : OpenRep disk := by
  have e : disk = Metric.ball (0 : 𝓡) Slot.sigWorking := by
    ext x; rw [Metric.mem_ball, dist_zero_right]; rfl
  rw [e]; exact OpenRep.ball _ _

theorem open_base {I : Set 𝓡} (h : OpenRep I) : OpenRep (base I) :=
  h.prod open_disk

theorem after_of_le {t s : 𝓡} (h : t ≤ s) : s ∈ after t := Or.inl h

theorem after_self (t : 𝓡) : t ∈ after t := after_of_le le_rfl

theorem after_fringe {t s} : s ∈ after t ↔ Fringe Slot.tiny t s :=
  Fringe.rev.symm

theorem open_after (t : 𝓡) : OpenRep (after t) := by
  have e : after t = {s | Fringe Slot.tiny t s} := ext fun _ => after_fringe
  exact e.symm ▸ Fringe.openRep_right (Real.exp_pos _) t

theorem upper_after (t : 𝓡) : IsUpperSet (after t) :=
  fun _ _ h hx => after_fringe.mpr ((after_fringe.mp hx).trans_le h)

theorem after_mono {s t : 𝓡} (h : s ≤ t) : after t ⊆ after s :=
  fun _ hx => after_fringe.mpr ((after_fringe.mp hx).of_le h)

theorem ord_first : first.OrdConnected :=
  (upper_after _).ordConnected.inter ordConnected_Iio

theorem ord_second : second.OrdConnected :=
  (upper_after _).ordConnected.inter Slot.collar_ord

theorem ord_hours : hours.OrdConnected :=
  (upper_after _).ordConnected.inter Slot.collar_ord

theorem ord_late : late.OrdConnected :=
  ⟨fun _ ha _ hb _ h => ord_second.out ha hb ⟨Slot.slot_mono h.1, Slot.slot_mono h.2⟩⟩

theorem open_first : OpenRep first :=
  (open_after _).inter (OpenRep.Iio _)

theorem open_collar : OpenRep Slot.collar :=
  Fringe.openRep_left Slot.collarWidth_pos _

theorem open_second : OpenRep second := (open_after _).inter open_collar

theorem open_hours : OpenRep hours := (open_after _).inter open_collar

theorem open_late : OpenRep late :=
  open_second.preimage ((NearlyInternalOn.const _).add
    (NearlyInternalOn.id.mul (NearlyInternalOn.const _)))

theorem seam_onset : seam < Slot.onset :=
  sub_lt_sub_left (mul_lt_of_lt_one_left Slot.t0_pos (by norm_num)) 1

theorem seam_second : seam ∈ second :=
  ⟨after_self _, Slot.collar_lower Slot.onset_mem_collar seam_onset.le⟩

theorem onset_second : Slot.onset ∈ second :=
  ⟨after_of_le seam_onset.le, Slot.onset_mem_collar⟩

theorem first_hours : first ⊆ hours :=
  fun _ h => ⟨h.1, Slot.collar_lower Slot.onset_mem_collar (mem_Iio.mp h.2).le⟩

theorem term_late {t} : Slot.term t ∈ late ↔ t ∈ second :=
  by rw [late, mem_preimage, Slot.slot_term]

theorem term_seam_late : Slot.term seam ∈ late := term_late.mpr seam_second

variable [FarApart]

theorem disk_loose : disk ⊆ loose := by
  intro σ h
  change ‖σ‖ < Slot.sigWorking at h
  exact h.le.trans (by trop [])

omit [Scale] in
theorem tiny_le : Slot.tiny ≤ 1 := by trop []

theorem second_calm {x} (hx : x ∈ second) : ChargingGeometry.calm < x := by
  have h : Fringe 1 1 seam := .ball (by rw [seam, sub_sub_cancel]; trop [])
  refine (h.trans ((after_fringe.mp hx.1).weaken tiny_le)).lower
    (by norm_num [ChargingGeometry.calm]) ?_
  rw [show (1 : 𝓡) - ChargingGeometry.calm = 2 / 5 by norm_num [ChargingGeometry.calm]]
  trop []

theorem calm_seam : ChargingGeometry.calm < seam := second_calm seam_second

theorem entry_seam : ChargingGeometry.entry < seam :=
  lt_trans (by norm_num [ChargingGeometry.entry, ChargingGeometry.calm]) calm_seam

theorem entry_first : ChargingGeometry.entry ∈ first :=
  ⟨after_self _, entry_seam.trans seam_onset⟩

theorem seam_first : seam ∈ first :=
  ⟨after_of_le entry_seam.le, seam_onset⟩

theorem term_seam_overlap : Slot.term seam ∈ overlap := by
  rw [overlap, mem_preimage, Slot.slot_term]
  exact ⟨seam_first, seam_second⟩

theorem join_first : ChargingGeometry.join ∈ first :=
  ⟨after_of_le (by norm_num [ChargingGeometry.entry, ChargingGeometry.join]),
   lt_trans (by norm_num [ChargingGeometry.join, ChargingGeometry.calm]) (calm_seam.trans seam_onset)⟩

theorem second_hours : second ⊆ hours :=
  fun _ h => ⟨after_mono entry_seam.le h.1, h.2⟩

theorem hours_split : hours = first ∪ second := by
  refine Subset.antisymm (fun x h => ?_) (union_subset first_hours second_hours)
  rcases le_total x seam with hx | hx
  · exact Or.inl ⟨h.1, hx.trans_lt seam_onset⟩
  · exact Or.inr ⟨after_of_le hx, h.2⟩

theorem hours_pos {x} (hx : x ∈ hours) : 0 < x :=
  (after_fringe.mp hx.1).lower
    (by norm_num [ChargingGeometry.entry]) (by rw [ChargingGeometry.entry, sub_zero]; trop [])

theorem hours_norm {x} (hx : x ∈ hours) : ‖x‖ ≤ 1 :=
  Slot.norm_le_one hx.2 (hours_pos hx).le

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
