module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Readout.ReadoutStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.VacuumOfShortConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapBeam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Complex
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Clock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IncidentFeedback

/-!
# Remote physical velocities

Outside the unit ball. Charging era: sharp direct estimate
(except regarding frequencies late in that era). For the next
era, use long and short flight readings; we won't need sharp
amplitudes from the vacuum this late.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Readout

open Analysis.AsymptoticField ChamberSolution ThroughLayer Slot Set Filter
open scoped FastPack Topology

section
variable [Scale]

/-! ## Charging vacuum -/

section
wvariable FarApart MovingLoop.Room Cavity.RefGood PreludeSafety
variable {p : Prompt} {s σ : 𝓡} {x : AsymptoticVector3}

def origin (p : Prompt) (σ : 𝓡) (x : AsymptoticVector3)
    (s : 𝓡) := ((Prelude.reel p).vac ((s, σ), x)).2

/-- On the full reel (without verifying any extension to physical space).
Here we use estimates at constant parameter. -/
theorem origin_extended
    (hp : p.OK) (hs : s ∈ first ∨ s ∈ LayerCharging.hours.dom) (hσ : σ ∈ disk) (hx : 1 < ‖x‖) :
    JetBound {d | ‖d‖ ≤ ‖1 - s‖} (origin p σ x) s (scalePowerNorm (-0.99) / ‖x‖ ^ 2) := by
  obtain ⟨a, g, _, _, e, -⟩ := PreludeSafety.good hp
  unfold origin
  rw [e, ← max_eq_right hx.le]
  have hs' : (s, σ) ∈ Cavity.window Slot.sigWorking :=
    ⟨hs.elim (fun h => (g.sub (show (s, σ) ∈ base first from ⟨h, hσ⟩)).1) id,
      (show ‖σ‖ < _ from hσ).le⟩
  have h := Cavity.RefGood.joint (slow := false) (a := fun _ => a σ) (c := 1) g.pos
    (by trop []) (.const _) (fun _ _ => g.valid (p := (seam, σ)) ⟨seam_first, hσ⟩) Subset.rfl
  refine ((h.vel hs' (Cavity.Safe.clear_ref (.inr hx))
    (by trop []) (fun _ => MovingLoop.Room.r_lower _)).left
      (P := Cavity.control false Slot.sigWorking s) (fun _ h => ⟨h, ?_⟩)).left ?_
  · simp; positivity
  · exact fun v hv => ⟨by simpa [LayerCharging.tempo] using hv, norm_zero.trans_le g.pos.le⟩

wvariable ReportLaw
variable (hp : p.OK) (hs : s ∈ first) (hσ : σ ∈ disk)
include hp hs hσ

theorem first_jet (hx : 1 < ‖x‖) :
    JetBound {d | ‖d‖ ≤ ‖1 - s‖} (fun t => velocity p σ t x) s (scalePowerNorm (-0.99) / ‖x‖ ^ 2) :=
  (origin_extended hp (.inl hs) hσ hx).congr <| eventually_of_mem
    (open_first.isOpen.mem_nhds hs) fun t ht =>
      Gap.Beam.clearVelocity (q := (t, σ)) (x := x) hp ⟨ht, hσ⟩ (.inr hx)

theorem first_decay : Decay (velocity p σ s) (scalePowerNorm (-0.99)) := by
  intro x hx
  trop [hx, (first_jet hp hs hσ hx).norm]

theorem first_remote (ht : s ∉ hum) : RemoteJet (velocity p σ) s := by
  have hh : s ≤ 13 / 20 := le_of_not_gt (fun hn => ht ⟨hs, hn⟩)
  have h1 : 1 ≤ ‖1 - s‖ := by
    have h := norm_mono (by norm_num) (sub_le_sub_left hh 1)
    rwa [show (1 - 13 / 20 : 𝓡) = 7 / 20 by norm_num, norm_div, norm_ofNat_col, norm_ofNat_col,
      div_one] at h
  intro x hx
  rw [heardRate, ite_eq_left (mem_Iio.mp hs.2).le]
  refine ((first_jet hp hs hσ hx).mono_set (fun _ hd => le_trans hd (le_trans ?_ h1))).mono ?_
  · trop []
  · trop [hx]

end

/-! ## Flight vacuum jets and clocks -/

variable {t : 𝓡}

abbrev airCost : ℝ := scalePowerNorm 100

def echo (P : Pic) (y : AsymptoticVector3) (t : 𝓡) := (P.vac t y).2

/-- Terminal-frequency jet bound. -/
def Air (t : 𝓡) (f : 𝓡 → AsymptoticVector3) := JetBound (Match.steps (Slot.late t)) f t airCost

theorem Air.add {f g} (hf : Air t f) (hg : Air t g) :
    Air t (fun s => f s + g s) :=
  (JetBound.add hf hg).mono (max_self _).le

theorem current_air [EmissionCurve] {y : AsymptoticVector3}
    {τ ξ α} {a : Addendum (EmissionCurve.Shoal.sheet τ ξ α)}
    (h : JetBound (Match.steps (Slot.late t)) (fun t => (EmissionCurve.sea t y a).2) t airCost) :
    Air t (fun t => (a.current t y).2) :=
  Asymptotic.CJet.b_re h

-- Inheritance by the short continuation has a time-change factor.

theorem freeze_echo {f : 𝓡 → AsymptoticVector3} (ht : t ∈ Segment.full.tile.dom)
    (hf : Air (ThroughLayer.freeze t) f) :
    Air t (fun t => freezeSpeed t • f (ThroughLayer.freeze t)) := by
  rw [Air, ← Segment.full_freq]
  exact Segment.jet_replay ht hf

theorem term_map {s : 𝓡} :
    PositiveOrderJetBound (Match.steps (rhoS s)) term s (Match.steps (Slot.late (term s))) := by
  have hm := PositiveOrderJetBound.id_box s (inv_pos.mpr (rhoS_pos s)).le
  refine ((hm.sub_const 1).const_smul hStar⁻¹ (fun v hv => ?_)).congr
    (Eventually.of_forall fun _ => div_eq_inv_mul ..)
  change ‖hStar⁻¹ * v‖ ≤ (Slot.late (term s))⁻¹
  change ‖v‖ ≤ (‖hStar‖⁻¹ * Slot.late (term s))⁻¹ at hv
  trop [hv, Slot.late_pos (term s)]

variable [Params] {x y : AsymptoticVector3} {σ s : 𝓡}

def Distant (y : AsymptoticVector3) := EmissionCurve.span < ‖y‖

theorem Distant.star (hy : Distant y) : 1 < ‖rStar • y‖ := by
  rw [norm_smul]
  exact (inv_lt_iff_one_lt_mul₀' (norm_pos_iff.mpr rStar_pos.ne')).mp hy

def lab (x : AsymptoticVector3) := rStar⁻¹ • x

theorem far (hx : 1 < ‖x‖) : Distant (lab x) := by
  rw [Distant, lab, norm_smul, norm_inv]
  exact lt_mul_of_one_lt_right (by unfold EmissionCurve.span; trop []) hx

variable [FarApart]

section
open CylinderEvolution

theorem clock_gap (ht : t ∈ win.tile.dom) :
    ‖1 - slot (zeta t)‖ = ‖duration‖ * ‖hStar‖ := by
  rw [slot, sub_add_cancel_left, norm_neg, norm_mul, norm_zeta ht]

theorem clock_map (ht : t ∈ win.tile.dom) :
    PositiveOrderJetBound (Match.steps (Slot.late t)) (fun t => slot (zeta t)) t
      {d | ‖d‖ ≤ ‖1 - slot (zeta t)‖} := by
  rw [clock_gap ht]
  have hi := (win_bounds ht).2.2
  have hr : (Slot.late t)⁻¹ ≤ ‖duration‖ :=
    (late_stretch ht).trans_le ((div_le_self (norm_nonneg _) (by trop [])).trans hi)
  have hz : JetBound (Match.steps (Slot.late t)) zeta t ‖duration‖ :=
    (jet_zeta hi).mono_set fun _ hd => le_trans hd hr
  exact (hz.mul (JetBound.const hStar)).map.const_add 1

end

variable [EmissionCurve]

/-! ## Long inheritance

Use a freeze (not a time change: no derivative factor).
We use rates from the charging reel even a little **beyond**
onset on that auxiliary clock.
-/

section
open Seam
wvariable MovingLoop.Room Iced Cavity.RefGood PreludeSafety

theorem quiet_echo {p : Prompt} {σ} (hp : p.OK) (hσ : σ ∈ disk)
    (hy : Distant y) (ht : t ∈ CylinderEvolution.win.tile.dom) :
    Air t (fun t => ((longOld p).1 ((t, σ), y)).2) := by
  have out : rStar • y ∉ anchor '' ribbon := by
    rintro ⟨z, hz, e⟩
    exact hy.star.not_ge (e ▸ Inheritance.ribbon_size hz)
  have e : (fun t => ((longOld p).1 ((t, σ), y)).2) =
      (fun t => vStar⁻¹ • origin p σ (rStar • y) (slot (CylinderEvolution.zeta t))) := by
    funext t
    simp only [longOld, heritage, below, Inheritance.sample, dite_eq_right out]
    rfl
  rw [e]
  exact ((JetBound.const vStar⁻¹).smul
    ((origin_extended hp (.inr (Quiet.zeta ht).mem) hσ hy.star).comp
      (f := fun t => slot (CylinderEvolution.zeta t)) (clock_map ht))).mono (by trop [hy.star])

end

/-! ## Jump contributions -/

variable [EmissionCurve.Props]

open CylinderEvolution in
theorem long_jump {a : Addendum stage} (ht : t ∈ win.tile.dom) (hy : Distant y)
    {l F g} (h : EmissionCurve.Shoal.Budget a l F g t (EmissionCurve.Shoal.rad (stretch t))
      (stretch t) (‖K‖⁻¹) (‖t‖ ^ (-1.88 : ℝ))) :
    Air t (fun t => (a.current t y).2) := by
  have hv := (EmissionCurve.JumpSolver.sea_bound h ht
    (EmissionCurve.SolveTheory.clear_far _ hy)).decay_v
  rw [← late_stretch ht] at hv
  apply current_air
  unfold Distant at hy
  exact (hv.left (fun _ h => ⟨h, norm_zero.trans_le (norm_nonneg _)⟩)).mono
    (by trop [hy, CylinderEvolution.lower ht])

section
wvariable ShortWorld

theorem short_jump {r : Request} (hr : r.OK)
    (ht : t ∈ Segment.full.tile.dom) (hy : Distant y) :
    Air t (fun t => ((Short.addendum .full r).current t y).2) := by
  have hy' := EmissionCurve.SolveTheory.clear_iff.mp ⟨_, EmissionCurve.SolveTheory.clear_far _ hy⟩
  obtain ⟨_, w⟩ := ShortWorld.witness hr
  apply current_air
  rw [← Segment.full_freq, Short.addendum, w.jump]
  exact (w.world.rate .full _ ht y hy' (le_trans (by trop []) (le_of_lt hy))).mono (by trop [])

end

/-!
## On the second era

The long and short readings cover the era. Return to slot time and physical
coordinates, using the velocity agreement from the archive.
-/

theorem Distant.away (hy : Distant y) : Away y :=
  away_of_clear (EmissionCurve.SolveTheory.clear_far _ hy)
    (lt_trans (by trop []) hy)

wvariable Capacity
variable {p : Prompt}

section
wvariable ReportLaw

def relay (p : Prompt) (σ : 𝓡) := echo (Finale.reel p σ)

theorem relay_eq (hp : p.OK) (hs : s ∈ second) (hσ : σ ∈ disk) (hx : 1 < ‖x‖) :
    velocity p σ s x = vStar • relay p σ (lab x) (term s) := by
  have h := ((ReportLaw.news hp).at_away (term_late.mpr hs) hσ (far hx).away).2
  rw [slot_term, show rStar • lab x = x from smul_inv_smul₀ rStar_pos.ne' _] at h
  exact h

wvariable Retention

theorem second_rig (hs : s ∈ second) (hx : 1 < ‖x‖) :
    RigOn (fun z : Prompt × 𝓡 => velocity z.1 z.2 s x) (promptSet ×ˢ disk) :=
  ((RigOn.const vStar).smul
    ((Retention.rig (term_late.mpr hs) (far hx).away.outside).snd.mono
      (prod_mono_right disk_loose))).congr
        (fun _ hz => (relay_eq hz.1 hs hz.2 hx).symm)

end

wvariable MovingLoop.Room Seam.Iced Cavity.RefGood PreludeSafety
wvariable CylinderEvolution.Route.Palimpsest TuneOK HarpOK

theorem long_echo (hp : p.OK) (hσ : σ ∈ disk)
    (ht : t ∈ CylinderEvolution.win.tile.dom) (hy : Distant y) :
    Air t (echo (longReel p σ) y) := by
  obtain ⟨_, _, _, h⟩ := (CylinderEvolution.voyage _ (hp.request (disk_loose hσ)).note).budget t ht
  exact (quiet_echo hp hσ hy ht).add (long_jump ht hy h)

wvariable ShortWorld

theorem short_echo (hp : p.OK) (hσ : σ ∈ disk)
    (ht : t ∈ Segment.full.tile.dom) (hy : Distant y) :
    Air t (echo (shortReel p σ) y) :=
  (freeze_echo ht (long_echo hp hσ (longTimes_mem (freeze_long ht)) hy)).add
    (short_jump (hp.request (disk_loose hσ)) ht hy)

wvariable Retention

theorem restored (hp : p.OK) (ht : t ∈ ChamberSolution.late) (hσ : σ ∈ disk)
    (hy : Distant y) : Air t (relay p.idle σ y) := by
  have n := open_late.isOpen.mem_nhds ht
  have hout := hy.away.outside
  by_cases ho : Overlap t
  · apply JetBound.congr (long_echo hp.idle hσ (long_mem ht ho) hy)
    filter_upwards [n, ho.eventually] with u hu hov
    exact congrArg Prod.snd ((Retention.long hp.idle σ (disk_loose hσ)).vac ⟨hu, hov⟩ hout)
  · have hs := shortTimes_mem (shortTimes_of_not_overlap ht ho)
    apply JetBound.congr (short_echo hp hσ hs hy)
    filter_upwards [n, Segment.full.tile.isOpen.mem_nhds hs] with u hu hd
    exact congrArg Prod.snd ((Retention.idle hp σ (disk_loose hσ)).vac ⟨hu, hd⟩ hout)

wvariable ReportLaw

theorem late_remote (hp : p.OK) (hs : s ∈ second) (hσ : σ ∈ disk) (hle : onset < s) :
    RemoteJet (velocity p.idle σ) s := by
  intro x hx
  rw [heardRate, ite_eq_right hle.not_ge]
  have h := JetBound.comp (restored hp (term_late.mpr hs) hσ (far hx)) term_map
  apply (((JetBound.const vStar).smul h).mono (by trop [])).congr
  exact eventually_of_mem (open_second.isOpen.mem_nhds hs) fun _ ht =>
    relay_eq hp.idle ht hσ hx

theorem remoteLaw : RemoteLaw where
  rig s hs x hx := by
    have r : RigOn (fun z : Prompt × 𝓡 => velocity z.1 z.2 s x) (promptSet ×ˢ disk) := by
      rcases hours_split ▸ hs with h | h
      · exact Gap.Beam.rigClear h (.inr hx)
      · exact second_rig h hx
    exact r.comp (f := fun z : Prompt × 𝓡 => (z.1.idle, z.2))
      ((RigOn.id.fst.fst.prodMk (.const _)).prodMk (.snd .id))
      (fun _ hz => ⟨Prompt.OK.idle hz.1, hz.2⟩)
  early hp hσ hs := first_decay hp hs hσ
  jet hp hσ hs ht hn := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact first_remote (Prompt.OK.idle hp) ⟨hs.1, hl⟩ hσ ht
    · exact late_remote hp ⟨.inl (seam_onset.trans hl).le, hs.2⟩ hσ hl

end

public theorem remoteStep :
    WStep (FarApart ReportLaw PreludeSafety Cavity.RefGood MovingLoop.Room Seam.Iced
      EmissionCurve.Props Retention CylinderEvolution.Route.Palimpsest TuneOK HarpOK
      ShortWorld)
      (: RemoteLaw) := by
  filter_upwards
  intros
  exact remoteLaw

end HarmonicTransfer.Readout

end

end OAI.MathematicalPhysics.NavierStokes
