module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FlatDuet.Flat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Chord
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-! Chord and observation. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN

theorem flatDuet [Duets] : FlatDuet where
  struck hx _ emit hu :=
    le_antisymm (entropy_nonpos _ (low_listen _ hx.lowAll)) (hu.ge.trans (listen_mono emit _ _))
  dist hx _ _ u v hr h h' := h.isometry h' hx.le hx.le u v hr

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
