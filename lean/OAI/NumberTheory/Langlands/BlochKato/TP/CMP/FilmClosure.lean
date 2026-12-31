module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.FilmAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Reel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.JoinAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Project
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arithmetic

/-! Closure for compact comparison. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

theorem filmAPI [SysAPI] [JoinAPI] [GCXAPI] [Cello.CellAPI] : FilmAPI := by
  exact film_given signs levels_factor

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
