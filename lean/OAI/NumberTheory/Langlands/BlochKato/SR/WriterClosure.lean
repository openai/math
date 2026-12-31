module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Reprise
import OAI.NumberTheory.Langlands.BlochKato.SR.Perform
import OAI.NumberTheory.Langlands.BlochKato.SR.Showtime
import OAI.NumberTheory.Langlands.BlochKato.SR.Grow
import OAI.NumberTheory.Langlands.BlochKato.SR.StitchClosure
import OAI.NumberTheory.Langlands.BlochKato.SR.FinaleClosure
import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixClosure

/-!
# Writer, closure

Assembles upstream results.
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

theorem reprise : Reprise := by
  let := Engine.prefixAPI
  exact @Orchestra.reprise showtime crownTheory stitch finale

theorem writer : Writer := by
  exact reprise.writer

end OAI.NumberTheory.Langlands.BlochKato.SR
