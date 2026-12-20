module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagLattice
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Task
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.BeamService
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Horizontal
public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Literal
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Optics
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Readout
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Resonance
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.OneTest
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Optic
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.SimultaneousReturns
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignAPI
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Desk
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Independence
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Patch
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation
public import OAI.NumberTheory.BSD.RADCOM.C15.Stage
public import OAI.NumberTheory.BSD.RADCOM.C15.Support
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAssociated
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Service
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shear
public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagRules
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Polarize
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.HorizontalProof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Impact
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Echo
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.InterferenceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ReadoutProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ResonanceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Plays
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Wave
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.OneTag
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Redeem
import OAI.NumberTheory.BSD.RADCOM.C14.Lifting
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Collision
import OAI.NumberTheory.BSD.RADCOM.C15.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Axis
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Combine
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Descent
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Splitting
import OAI.NumberTheory.BSD.RADCOM.C15.Force
import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Found
import OAI.NumberTheory.BSD.RADCOM.C15.StageProof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Detect
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Endpoint
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal
import OAI.NumberTheory.BSD.RADCOM.IsoSat.Conclusion
import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part10
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Join.Part13
import OAI.NumberTheory.BSD.RADCOM.Join.Part21
import OAI.NumberTheory.BSD.RADCOM.Join.Part22
import OAI.NumberTheory.BSD.RADCOM.Mix.ShearProof
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Drum.TapeComparison :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Drum.TapeComparison :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Drum.tapeComparison
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.DrumAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reception)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.FiniteSurvival)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reel.Entropy)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Drum.LiftBound :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Drum.LiftBound :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting.liftBound
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.DrumAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reception)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.FiniteSurvival)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reel.Entropy)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.OneTag :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.OneTag :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.oneTag
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.DrumAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.RidgePack)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reception)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.FiniteSurvival)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reel.Entropy)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Drum.TapeComparison)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Drum.LiftBound)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Simultaneous :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Simultaneous :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind.simultaneous
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.DrumAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.OneTag)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Drum.TapeComparison)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.RidgePack)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SF.Thermal.Packing.{jv0} :
    @_root_.OAI.NumberTheory.ShaFiniteness.Thermal.Packing.{jv0} :=
  @_root_.OAI.NumberTheory.ShaFiniteness.Thermal.packing.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Crash.Impact.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Crash.Impact.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena.impact.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SF.Thermal.Packing.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Shelf :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Shelf :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.shelf_collision
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Crash.Impact.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Collision :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Collision :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.collision
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Shelf)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Book.EncAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.EchoTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.EchoTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.echoTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Readout :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.Readout :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.readout
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.EchoTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Kernel :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.Kernel :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitKernel.Detect.kernel
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Kernel.DivLES)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Interference :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.Interference :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.interference
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Kernel)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.JetShortenAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.ShearAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.ShearAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.shearAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Resonance :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.Resonance :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.resonance
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Kernel)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.ShearAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.EchoTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.ReturnsThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.ReturnsThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Detect.conclusion
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Book.EncAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.StageExit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Simultaneous)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Collision)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Readout)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Interference)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Detect.Resonance)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.FlagLattice :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.FlagLattice :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.prove_flagLattice

public theorem OAI.NumberTheory.BSD.RADCOM.Join.LitMult.SingleWall :
    @_root_.OAI.NumberTheory.BSD.RADCOM.LitMult.SingleWall :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitKernel.singleWall
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Kernel.DivLES)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.AlignAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.AlignAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.alignAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.SingleWall)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Pencil)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.PropagationThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.PropagationThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.propagationThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.FlagLattice)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.AlignAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.WallGeometry)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Compare.BeamService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Compare.BeamService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux.beamService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Duo.API)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C14.OneTest :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C14.OneTest :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C14.Drum.oneTest
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.DrumAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reception)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.FiniteSurvival)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.Reel.Entropy)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Compare.HorizontalThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Compare.HorizontalThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Compare.provideHorizontal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.AlignAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.ComparisonThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.ComparisonThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Compare.providesComparison
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Compare.BeamService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.DrumAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C14.OneTest)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Compare.HorizontalThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.SupportThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.SupportThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.provideSupport
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.BackLocal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.AlignAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.AxisPatch :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.AxisPatch :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Axis.axisPatch
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.Rectangle :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Rectangle :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitKernel.Endpoint.rectangle
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Kernel.DivLES)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.Splitting :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Splitting :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.splitting
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.AxisPatch)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.Rectangle)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.Descent :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Descent :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.descent
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.Independence :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.Independence :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.independence
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.Splitting)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C15.Endpoint.Descent)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C15.Stage :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C15.Stage :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C15.stage
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.RestorationThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.ReturnsThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PropagationThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.ComparisonThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.SupportThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.Independence)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.IsoSatService.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.IsoSatService.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.IsoSatProof.serviceProof.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.Approx.SplitTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.Approx.SplitTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.Approx.Polarize.split
