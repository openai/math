module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.GridsClosure
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Blend
import OAI.NumberTheory.Langlands.BlochKato.Radar.BlendBuild
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintGain

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Closed

scoped instance blend : Radar.BlendAPI := by
  constructor
  intro G _ _ _ _ _ _ B F _ R h
  exact h.blend_of_paints (fun hd _ hy hr => h.affine.free.paint h.affine hd hy hr)

end OAI.NumberTheory.Langlands.BlochKato.Section.Closed
