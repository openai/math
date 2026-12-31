module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.GridClosure
public import OAI.Probability.Langlands.PointLift
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomAction
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.MeasAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Unfold
import OAI.Probability.Langlands.PointLift.PointLiftProof
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.UnfoldBuild
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicClose
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisClose
import OAI.NumberTheory.Langlands.BlochKato.Spring.Close
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomClose
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.ActionBuild
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunLayer
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.FilmSun
import OAI.NumberTheory.Langlands.BlochKato.Section.OrdinaryClose
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintBuild

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Closed

open Probability.Langlands

scoped instance point : PointLift.API := by
  exact PointLift.api

scoped instance basic : Fam.BasicAPI := by
  exact Fam.basicAPI

scoped instance axis : Fam.AxisAPI := by
  exact Fam.axisAPI

scoped instance room : Scope.RoomAPI := by
  exact Scope.roomAPI

scoped instance action : Scope.ActionAPI := by
  exact Scope.actionAPI_of_roomAPI

scoped instance sun : Scope.SunAPI := by
  exact Scope.sunAPI

scoped instance meas : Scope.MeasAPI := by
  exact Scope.measAPI

scoped instance rr : Fam.RRAPI := by
  exact Spring.rrAPI

scoped instance reserve : Fam.ReserveAPI := by
  exact Spring.reserveAPI

scoped instance ordinary : Fam.OrdinaryAPI := by
  exact Fam.ordinaryAPI

scoped instance paint : Fam.PaintAPI := by
  exact Fam.paintAPI

scoped instance unfolds : Fam.UnfoldAPI := by
  exact Fam.unfoldAPI

end OAI.NumberTheory.Langlands.BlochKato.Section.Closed
