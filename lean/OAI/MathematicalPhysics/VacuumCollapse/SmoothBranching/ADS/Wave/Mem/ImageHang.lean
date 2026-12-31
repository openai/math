module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ImagePigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.DensAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KOrder

/-!
# Angular profiles of the excursions

Reflecting proof, ADS hcell to iprice: apply the cell portraits and insertion
estimates with principal density analysis, to supply inputs for angular
synthesis. In particular recover the two-scale endpoint density response
under activation of a satellite.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra WGeo Hart Tone Angle Palette
open scoped KOrder

variable [Request] [Design] [Block]

private theorem endpoint : 1 ∈ road := ⟨by norm_num, by norm_num⟩
private theorem unit_mass : 1 ∈ pond := ⟨by norm_num, by norm_num⟩

variable [Loom] [Through]

private theorem activation [FitTheory] {x : Stem} {r} (h : x.Perfect false r)
    (ha : x.Active 0) : x.dose.y.lam = 1 :=
  let b : Aux := { (0 : Aux) with y.lam := 1 }
  have z : Bud.Fits x.can false auxTop 0 := .zero
  have e : b.Fits x.can false auxTop := ⟨fun _ => ⟨ha,h.full⟩,z.W,z.X⟩
  congrArg (fun a => a.y.lam) ((h.kit le_rfl (Bool.false_le _) h.top le_rfl).out_back e)

variable [Book] [Prime] [Selection] [Limit] [Hart.Theory]

/-- The activation tangent estimates on the solved deck. -/
theorem Reel.Station.octave [ReleaseTheory] [Image] [SolTheory] [FitTheory]
    {p : Reel} {α} (h : p.Station α) (zero : p.knob 0 = 0) (hs : p.ts ≠ 0) :
    Pastiche (p.ts * p.ell) ((p.front α).octave p.ts)
      ((p.stem α).bodyRead ((p.stem α).dρ (p.stem α).dose.y)) := by
  have ha := h.sat.mpr hs
  have k := ReleaseTheory.playbook (h.dial zero) h.half
  have e : (p.stem α).dρ (p.stem α).dose.y =
      (p.stem α).dρ ((p.front α).whiff (p.drift α) ((p.stem α).dose.y.lam,
        (p.front α).activate p.meter)) := (k.dose rfl ha).ρ
  rw [e, activation (h.perfect zero) ha]
  refine (h.dose ha).narrow p.ts ?_
  change ExactPrice (p.r + (valZ p.ts).toReal - p.r) p.ts
  rw [add_sub_cancel_left, exactPrice_iff_valZ,
    EReal.coe_toReal (mt valZ_top_iff.mp hs) (bot_lt_valZ _).ne']

variable [Palette] [Dens.Theory]

class PaletteGlue [PaletteAngle] : Prop where
  broad : PaletteAngle.broad = Dens.Theory.broad

variable [Developed] [Deck] [ReleaseTheory] [Image] [SolTheory] [FitTheory]

@[instance_reducible] def makePaletteAngle : PaletteAngle where
  broad := Dens.Theory.broad
  seed := Dens.Theory.seed
  broad_good hq := by
    obtain ⟨_,h⟩ := Developed.get hq endpoint unit_mass
    rw [← h.ell, ← h.ts]
    exact Dens.Theory.broad_good h.reach
  seed_good hq := by
    obtain ⟨_,h⟩ := Developed.get hq endpoint unit_mass
    rw [← h.ell, ← h.ts]
    exact Dens.Theory.seed_good h.reach
  color hq hs := by
    obtain ⟨_,h⟩ := Developed.get hq endpoint hs
    rw [← h.ell, ← h.ts, Dye.colorRead, h.stem, ← h.mass]
    exact (Dens.Theory.readings h.reach (h.finish rfl) 0).color
      (Deck.station h.reach 0).portrait.pastiche
  dose hq sat hs := by
    obtain ⟨_,h⟩ := Developed.get hq endpoint hs
    rw [← h.ell, ← h.ts, Dye.doseRead, h.stem]
    rw [← h.ts] at sat
    exact (Dens.Theory.readings h.reach (h.finish rfl) 0).dose sat
      ((Deck.station h.reach 0).octave h.knob sat)

theorem makePaletteGlue :
    @PaletteGlue _ _ _ _ _ _ _ _ _ _ _ _ makePaletteAngle := by
  let := makePaletteAngle
  exact ⟨rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Mem.makePaletteAngle
  SmoothBranching.ADS.Wave.Mem.makePaletteGlue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
