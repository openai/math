module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.KLV
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Fundamental

import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Air
import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Inner
import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Echo.Coda
import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Tone
import OAI.LieTheory.Langlands.HWClosure

public section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

theorem fundamental : Fundamental := by
  exact air

theorem klv : KLV := by
  constructor
  · intro G P _ _ _ _ _ _ _ _ r l s pw lr rl
    exact (Echo.of_all l s pw lr rl).recover
  · intro G _ _ _ _ e h
    obtain ⟨T,hT⟩ := SubTor.exists_isMax G
    obtain ⟨C⟩ := T.exists_chamber
    obtain ⟨p⟩ := Harp.nonempty hT C
    exact p.inner_of_isConj e h

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
