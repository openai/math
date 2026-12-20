module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ray
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Final
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Tests
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.VolumeCoupling
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Outer
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Transport
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Movie
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Press
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Supply
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PricingProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.ShorteningProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.DetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.FreezeProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.TheoryProof
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Asymptotic
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Condition
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Atom
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Shear
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Spectral
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LedgerProof
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Optimize
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Rotation
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iterate
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.TransportProof
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Construction
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Detection
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CastingProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Director
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.FoundationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PropagationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SightProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SupplyProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UsePress
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Region.Proof

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Sight :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Sight :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.sight

public theorem OAI.NumberTheory.BSD.RADCOM.Join.WallRayTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.WallRayTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.wall_ray_theory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.WallFreezeTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.WallFreezeTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.wall_freeze_theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallRayTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.HMat.RegionTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.HMat.regionTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.WallDetTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.wall_det_theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallFreezeTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Casting :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Casting :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.casting
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Foundation :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Foundation :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.foundation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.WallTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.WallTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.wall_theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Shortening :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.Shortening :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.shortening
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.Pricing :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.pricing
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Shortening)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Grading :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading.service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Propagation :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Propagation :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.propagation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Grading)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Studio :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.studio
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Sight)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Casting)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Foundation)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Propagation)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.UsePress :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UsePress :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.use_press

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Supplier :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Supplier :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.supplier
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.PP.TensorTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Studio)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.UsePress)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Iteration :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Iteration
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.iteration
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.PairCollapse :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.PairCollapse
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.collapseProof
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Iteration)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Grid.SectionsTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Grid.sectionsTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.VolumeTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Grid.VolumeTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Grid.volumeTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.SplitTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.SplitTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.split_service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.VolumeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.AtomAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.atomAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.VolumeDensity :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.VolumeDensity :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.volumeDensity
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.ScoreDetection :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.ScoreDetection :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.scoreDetection
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.VolumeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.LedgerTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.LedgerTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.ledger
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.ScoreDetection)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Shear :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.Shear :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.shear
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Conditioning :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.Conditioning :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.condition
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.VolumeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Flatness :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.Flatness :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.flatness
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.FiniteWitness :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.FiniteWitness :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.finiteWitness
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.SplitTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.LedgerTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Shear)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Conditioning)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Flatness)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Asymptote :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.Asymptote :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.asymptote
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.SplitTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.VolumeDensity)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.FiniteWitness)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Collapse :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.Collapse :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.collapse
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.AtomAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.SectionsTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Grid.VolumeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.VolumeCoupling :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.VolumeCoupling :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Couple.finish
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Asymptote)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Couple.Collapse)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.WorldTransport :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.WorldTransport :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.worldTransport
