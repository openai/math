module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Local
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shrink
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Simple
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Omission

/-! Closure for the sys infrastructure. -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

theorem sysAPI : SysAPI := by
  exact {
    unit_bijective := fun x y _ hp ↦ Sys.unit_bijective x y hp
    local_germ := fun x y _ hp ↦ Sys.local_germ x y hp
    extend_sheaf := Sys.extend_sheaf
    shrinks := fun x y _ hp ↦ Sys.shrinks x y hp
    ses := Sys.ses
    surj := Sys.surj
    stone := Sys.stone
    omission := fun _ _ _ p J i hi ↦ (p.omission J).bij i hi
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
