module
public import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Branch
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.CellAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Landing
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Service
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Brew
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Legacy
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Victory
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bench
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fabric
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowAPI
public import OAI.NumberTheory.HeckeWeil.T.API
public import OAI.NumberTheory.HeckeWeil.T.VolAPI
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Trees
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendPay
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.CellProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Horizon
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Cold
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.LandingProof
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Sources
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.VictoryProof
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Board
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Capacity
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Foundation
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Grow
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Parity
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Roll
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Seed
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Service
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Table
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Warmup
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetProviders
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowProviders
import OAI.NumberTheory.BSD.RADCOM.Join.Part02

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.VolAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.T.VolAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toVolAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.StripAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.T.StripAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toStripAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.PanelAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.PanelAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.panelAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.GetsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.WidthAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.VolAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.StripAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.SegmentAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.SegmentAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.Hall.segment_api

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.VictoryAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.VictoryAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.victoryAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.PanelAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.SegmentAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.GetsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.WidthAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.VolAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.TargetAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.T.TargetAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toTargetAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Seed :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Seed :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Seed.done
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.TargetAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Tile.Capacity :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Tile.Capacity :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Tile.capacity

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Bonus :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Bonus :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Shear.bonus
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Tile.Capacity)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.AlmanacThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.AlmanacThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.foundation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Bonus)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Grow :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Grow :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.grow
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.AlmanacThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Warmup :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Warmup :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.warmup

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Symmetrize :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Symmetrize :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.symmetrize

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Parity :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Parity :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.parity

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.BoardTheorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.BoardTheorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.board_done
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Seed)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Grow)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Warmup)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Symmetrize)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Parity)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.TableTheorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.TableTheorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.table_done

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Theorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Theorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.assemble
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.BoardTheorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.TableTheorem)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.LandingTheorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.LandingTheorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.LandingProof.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Stamp.ColdTransfer :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.ColdTransfer :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.coldTransfer

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.ArchMotion :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.ArchMotion :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Motion.arch_motion

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TPM.Buckets :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Buckets :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.TPM.Bucketing.serviceBuckets
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.ArchMotion)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.BrewService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.BrewService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Buckets)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.Spectrum.WAPI :
    @_root_.OAI.NumberTheory.RankCircuits.Spectrum.WAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.wapi
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Witt.RowAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.RowAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.rowAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Witt.TransferAPI.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.TransferAPI.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.transferAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.CellAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.CellAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.Inner.cells
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.RowAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.TransferAPI.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.LegacyAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.LegacyAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.Inner.legacy
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.CellAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.DigitAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.digit_api
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.CellAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Witt.JetRowAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.JetRowAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.jetRowAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.PayAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.PayAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.pay_api
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.CellAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.RowAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.BranchAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.Down.branchService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.JetRowAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.PayAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Witt.JetForceAPI.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.JetForceAPI.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.jetForceAPI.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI)
