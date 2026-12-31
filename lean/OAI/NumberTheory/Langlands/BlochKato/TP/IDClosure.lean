module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.KindleAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.KnobDepthAPI.DepthAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.ReadAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.Base.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelPostAPI.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveArchMatch.ArchMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePin.Pin
import OAI.NumberTheory.Langlands.FundamentalCurve.ModelAPI.Straight
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.FlameClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickProof
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.KiteAPI.KiteGaugeClosure

/-! Torch / Knob closures. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections Arith FundamentalCurve Torch Torch.ID

attribute [local instance]
  HaveCanSpec.proved
  TraceKit.proved
  HaveTiltTrick.proved
  Base.HaveDual.proved
  haveGroupingKit
  KernelAPI.proved
  FocusSlopeAPI.proved
  OC.pathAPI
  OC.wireAPI
  Mixed.Finish.dualSpindleAPI
  Jet.SetupAPI.proved
  SlotsAPI.proved
  LevelSourceAPI.proved
  LevelPostAPI.proved
  HaveArchMatch.proved
  HavePin.proved
  ModelAPI.proved
  sceneAPI
  flameAPI
  Ramp.WickAPI.of_scene
  KiteAPI.proved

local instance : Supplies where
  ambient _ _ := inferInstance
  grouping _ _ := inferInstance
  eval _ _ := inferInstance
  trace _ _ := inferInstance
  adapt T _ _ := fun h => ModelAPI.artin T h

public instance PinReadAPI.proved : PinReadAPI := by
  exact readAPI

public instance KnobDepthAPI.proved : KnobDepthAPI := by
  exact depthAPI

public instance Torch.KindleAPI.proved : Torch.KindleAPI := by
  exact kindleAPI

end OAI.NumberTheory.Langlands.BlochKato.TP
