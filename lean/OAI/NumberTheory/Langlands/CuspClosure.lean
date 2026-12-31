module

public import OAI.NumberTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.AutoRealization.ArchPacket
import OAI.NumberTheory.Langlands.RapidBound
import OAI.NumberTheory.Langlands.MGL.ArchClosure

/-!
# Closure: cuspidal decay and spectral decomposition
-/

public section

namespace OAI.NumberTheory.Langlands

open MGL

theorem cuspDecay : CuspDecay := by
  constructor
  intro n F _ _ _ π r hu hc D m hm
  have := haveAutoGrowth
  have := haveArchDecay F
  apply r.rapid_of_compact hu D m
  intro s hs
  obtain ⟨C, _, h⟩ := HaveArchDecay.rapid (NeZero.pos n) (r.archPacket hu hm)
    (fun _ v _ => hc v) D hs
  exact ⟨C, h ()⟩

theorem haveCuspDecomp : HaveCuspDecomp := by
  have := cuspDecay
  exact haveCuspDecomp_ofDecay

end OAI.NumberTheory.Langlands
