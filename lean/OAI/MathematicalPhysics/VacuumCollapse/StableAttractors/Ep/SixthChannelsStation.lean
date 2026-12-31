module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStationDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadAPI

-- internal

/-!
# Establish the station FIR estimates
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Set Filter Topology Cyl

public theorem stationFIR : Usually StationFIR := /-impl-/ by
  filter_upwards [flatStation_good, flatStation_period, station_settings, station_period,
      flatStation_safePatch] with _ g p S P safe
  have pos : 0 < Δ := p ▸ g.bg.geometry.geo.pos
  let s := flatStation.par .inner
  have hi : s.Inner 0 Δ (flatStation.H .inner) := p ▸ g.bg.setup.inner
  obtain ⟨d, hd, h⟩ := safe.channels
  -- Combine the patch and time support properties.
  have seam : s.Seamed ⊤ readWindow d 0 Δ := by
    obtain ⟨_, _, h'⟩ := hi.channels
    refine ⟨pos, fun x hx => ?_, ⟨?_, ?_, ?_, ?_⟩, ends_nil hi.scale _ _⟩
    · rw [zero_add]; exact hx.2
    · exact fun c hc => (h.gauge c hc).region (h'.gauge c hc)
        (fun _ hx => ⟨hx.1, by simpa only [mem_ofPred_eq, zero_add] using hx.2.1⟩)
    · exact fun c hc => (h.constraint c hc).region (h'.constraint c hc)
        (fun _ hx => ⟨hx.1, by simpa only [mem_ofPred_eq, zero_add] using hx.2.1⟩)
    · simp [hi.cap]
    · simp [hi.scale]
  have per := safe.periodic
  rw [p] at per
  have win : repeatSet Δ readWindow ⊆ readPatch :=
    window_repeats (fun _ hx => interior_subset hx.1) per
  -- Transfer the reader constructed for these fixed settings.
  have eq : Ev (s.repeated 0 Δ = station.law .inner) := by
    evt [S, P] with a b
    rw [Background.law, a, b]
  have c := seam.channels
  refine
    { patch := safe.closed
      patch_periodic := per
      seamed := ⟨d, hd, S.mono (fun a => a.symm ▸ seam)⟩
      ia := (seam.aux.reader K hd win (c.compact_aux hi.scale)).congr
        (eq.mono fun e => congrArg Law.ia e)
      ic := (seam.constraint.reader K hd win
        (fun _ hm => (c.constraint _ hm).actCompact)).congr
        (eq.mono fun e => congrArg Law.ic e)
      cap := eq.mono (fun e => e ▸ cap_empty hi.cap _ _)
      f := eq.mono (fun e => by rw [← e]; exact hi.f)
      lam := eq.mono (fun e => by rw [← e]; exact Settings.lam_zero hi.periodic.Lambda)
      freeze_congr := eq.mono (fun e => by rw [← e]; exact fun _ _ => seam.freeze_congr_global win)
      off := eq.mono ?_
      base := unit_band ?_ }
  · intro _ e
    rw [← e]
    intro x hx
    have quiet := c.mist_repeated (t := 0) hi.scale (seam.off_window win (.inl hx))
    exact ⟨quiet.ia, quiet.ic⟩
  · intro x hx
    change K.g.Sym ⊤ (station.par .inner).base.a x 1 1
    refine (base_fields_sym (P := Δ) hx ⟨s, S.mono fun e => congrFun e _⟩ ?_).1
    exact S.mono fun e => by rw [e]; exact ⟨pos, hi.periodic, g.smooth _⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
