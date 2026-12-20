module

public import OAI.NumberTheory.BSD.C05.Grid.Sect.API
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Light
import OAI.NumberTheory.BSD.C05.Grid.Sect.Volume

namespace OAI.NumberTheory.BSD.C05.Vol

/-- Inputs on capacities and compatible sections used by volume optimization. -/
public theorem light [SectionAPI] : Light where
  cap := DFace.cap_bot
  cap_one := by intro _ _; rw [Face.cap_bot, Herm.delta_one]
  b_pos _ := DFace.b_pos _
  point hv := by
    have hd := pd_diag.mpr hv
    obtain ⟨f, hf, he⟩ := hd.exists_cost (rational_diag _)
    exact ⟨f, hf, he, by rw [← hf.delta_cost, he, hd.delta]⟩
  facts X := by
    have h := X.good.toGrid
    refine ⟨h.hasSections, h.vol_continuous _, h.vol_monotone _,
      fun _ _ hle => h.rvol_monotone _ hle, fun U => ?_⟩
    simpa only [DFace.cap_bot] using h.vol_le ⊥ U

end OAI.NumberTheory.BSD.C05.Vol
