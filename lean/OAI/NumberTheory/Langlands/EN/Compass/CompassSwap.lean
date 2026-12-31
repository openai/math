module

public import OAI.NumberTheory.Langlands.EN.Compass.CompassGeo
public import OAI.NumberTheory.Langlands.EN.SwapDefs

public section

namespace OAI.NumberTheory.Langlands.EN.Compass

variable {K : LabelKit} {G : Geo K}

/-- Swap splitting descends to the parallel geometry. -/
theorem swapSplit (C : Compass G) (hs : SwapSplit G) : SwapSplit C.geo := by
  intro A B x hx
  obtain ⟨y,z,h⟩ := hs (C.embed x) (by simpa using congrArg C.embed.app hx)
  obtain ⟨hy,hz⟩ := (C.parallel_tens y z).mp (h ▸ C.parallel_embed x)
  exact ⟨⟨y,hy⟩, ⟨z,hz⟩, Subtype.ext h⟩

end OAI.NumberTheory.Langlands.EN.Compass
