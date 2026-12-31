module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExhibitAPI.API
import OAI.GroupTheory.Langlands.GC.Detector.DetectorClosure
import OAI.GroupTheory.Langlands.GC.GlobalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BridgeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.CellClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.GearClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Combine
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.FilmClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Outcome
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.JoinClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.LocalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SoftClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.CompletionClosure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open GroupTheory.Langlands

theorem exhibitAPI : ExhibitAPI := by
  let := Epoch.standard
  have := GC.globalPT
  have := GC.Detector.theory
  have := sprayDone
  have := Studio.Fabric.forestTheorem
  have := sysAPI
  have := joinAPI
  have := Cello.cellAPI
  have := GCX.api
  have := filmAPI
  have := bridgeAPI
  have := punctAPI Point.completion
  have := Clutch.gear
  exact ⟨fun R _ => combine R (Pixel.kit R).receipt⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
