module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Pads
public import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Amplify
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Correct
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Execute
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Fitting
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Install
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Lift
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Read
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Reduce
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Spine
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Upgrade
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
public import OAI.NumberTheory.BSD.RADCOM.HasOrder
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
public import OAI.NumberTheory.BSD.Statement
import OAI.NumberTheory.BSD.Assembly
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Comm
import OAI.NumberTheory.BSD.RADCOM.C08.Core.PadsProof
import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Split.AmplifyBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Combine
import OAI.NumberTheory.BSD.RADCOM.C08.Split.CorrectBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.ExecuteBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.FittingBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.InstallBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.LiftBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.ReadBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.ReduceBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SpineBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.UpgradeBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueBuild
import OAI.NumberTheory.BSD.RADCOM.Hub.Spine
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Join.Part13
import OAI.NumberTheory.BSD.RADCOM.Join.Part14
import OAI.NumberTheory.BSD.RADCOM.Join.Part15
import OAI.NumberTheory.BSD.RADCOM.Join.Part16
import OAI.NumberTheory.BSD.RADCOM.Join.Part17
import OAI.NumberTheory.BSD.RADCOM.Join.Part20
import OAI.NumberTheory.BSD.RADCOM.Join.Part21
import OAI.NumberTheory.BSD.RADCOM.Join.Part22
import OAI.NumberTheory.BSD.RADCOM.Join.Part23
import OAI.NumberTheory.BSD.RADCOM.ShortBridge

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.Approx.CommTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.Approx.CommTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.Approx.comm

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.UpgradeTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.UpgradeTask
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.upgradeTask
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.Approx.SplitTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.Approx.CommTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.FittingTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.FittingTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.Fitting.build

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.LiftTask.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.LiftTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.liftTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.FittingTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.ReadTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.ReadTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.readTask
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.FittingTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.VenueTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.VenueTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.venue_provider

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.InstallTask.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.InstallTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.installTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.LiftTask.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.ReadTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.VenueTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.CorrectTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.CorrectTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.correctTask
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.VenueTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.ExecuteTask.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.ExecuteTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.executeTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.CorrectTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.VenueTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.AmplifyTask.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.AmplifyTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.amplifyTask.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.VenueTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.ReduceTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.ReduceTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.reduceTask

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.Theory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.Theory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.theory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.UpgradeTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.InstallTask.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.ExecuteTask.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.AmplifyTask.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.ReduceTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.Spine.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.Spine.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.spine.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.Theory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SplittingTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.NSatTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.PadTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.PadTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.padTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.Persistence :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.Persistence :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.persistence
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.LowerShort :
    @_root_.OAI.NumberTheory.BSD.RADCOM.LowerShort :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Spine.lowerShort
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.Existence)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Construction)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Stage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C07.Stage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.Spine)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Spine)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Stage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.Installer)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.Stage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Stage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C15.Stage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PermService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RestrictionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PushThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Keep)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.IsoSatService.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.Spine.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.OptimizerTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PadTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.Persistence)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Lower :
    @_root_.OAI.NumberTheory.BSD.Lower :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.lower_of_short
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EllipticRank.Upper)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LowerShort)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.MainStatement :
    @_root_.OAI.NumberTheory.BSD.MainStatement :=
  @_root_.OAI.NumberTheory.BSD.of_bounds
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EllipticRank.Upper)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Lower)
