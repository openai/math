module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

namespace AxisymmetricTransport

section Column

open ContinuousLinearMap

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a : Tile X} [CellCap a]

def cells : a.Vol →L[𝓒] (Block → a.Ypk) :=
  pi fun b => totalQ.comp (proj b)

/-- Continuum prefix primitive in each sheet. -/
def continuum : a.Vol →L[𝓒] a.Vol :=
  pi fun b => pi fun _ => liftQ.comp ((startY b).comp cells)

theorem cells_apply (f : a.Vol) (b) : cells f b = totalQ (f b) := by
  simp only [cells, pi_apply, comp_apply, proj_apply]

theorem continuum_apply (f : a.Vol) (b i) :
    continuum f b i = liftQ (startY b (cells f)) := by
  simp only [continuum, pi_apply, comp_apply]

variable [Challenge]

/-- Our through-layer operator. Continuum for the nominal
solution; for standalone emission use the actual cells. -/
def column : a.Vol →L[𝓒] a.Vol :=
  if Challenge.goal = .wide then continuum else mount

def total : a.Vol →L[𝓒] Packet a :=
  if Challenge.goal = .wide then totalY.comp cells else totalV

theorem column_wide (h : Challenge.goal = .wide) : column (a := a) = continuum :=
  ite_eq_left h

theorem total_wide (h : Challenge.goal = .wide) (f : a.Vol) :
    total f = totalY (cells f) := by rw [total, ite_eq_left h, comp_apply]

theorem column_narrow (h : Challenge.goal = .narrow) : column (a := a) = mount :=
  ite_eq_right (by rw [h]; decide)

theorem total_narrow (h : Challenge.goal = .narrow) : total (a := a) = totalV :=
  ite_eq_right (by rw [h]; decide)

end Column

structure Sheet (τ : Tile 𝓡) [CellCap (τ.prod zTile)] where
  iY : Packet (τ.prod zTile)
  oY : Packet (τ.prod zTile)
  iF : Packet (τ.prod zTile)
  oF : Packet (τ.prod zTile)
  ip : Packet (τ.prod zTile)
  op : Packet (τ.prod zTile)
  jump : Packet (τ.prod zTile)
  Y : (τ.prod zTile).Vol
  p : (τ.prod zTile).Vol
  u : (τ.prod zTile).Vol
  m : (τ.prod zTile).Vol
  del : (τ.prod zTile).Vol
  shift : (τ.prod zTile).Vol
  v0 : (τ.prod zTile).Vol
  masked : (τ.prod zTile).Vol

abbrev emission [AxisymmetricTransport] :
    Sheet timeTile := { (inferInstance : AxisymmetricTransport) with }

abbrev Sheet.toBed (d : Sheet timeTile) : AxisymmetricTransport := { d with }

namespace Sheet

variable {τ : Tile 𝓡} [CellCap (τ.prod zTile)]

/-- Agreement of sheets on time sections in the common domain. -/
structure Sync {τ' : Tile 𝓡} [CellCap (τ'.prod zTile)] (s : Set 𝓡)
    (d : Sheet τ) (e : Sheet τ') : Prop where
  iY : Packet.Sync s d.iY e.iY
  oY : Packet.Sync s d.oY e.oY
  iF : Packet.Sync s d.iF e.iF
  oF : Packet.Sync s d.oF e.oF
  ip : Packet.Sync s d.ip e.ip
  op : Packet.Sync s d.op e.op
  jump : Packet.Sync s d.jump e.jump
  Y (b i) : Packet.Sync s (d.Y b i) (e.Y b i)
  p (b i) : Packet.Sync s (d.p b i) (e.p b i)
  u (b i) : Packet.Sync s (d.u b i) (e.u b i)
  m (b i) : Packet.Sync s (d.m b i) (e.m b i)
  del (b i) : Packet.Sync s (d.del b i) (e.del b i)
  shift (b i) : Packet.Sync s (d.shift b i) (e.shift b i)
  v0 (b i) : Packet.Sync s (d.v0 b i) (e.v0 b i)
  masked (b i) : Packet.Sync s (d.masked b i) (e.masked b i)

variable (d : Sheet τ)

structure Good : Prop where
  single_iY : Single d.iY
  single_oY : Single d.oY
  single_iF : Single d.iF
  single_oF : Single d.oF
  single_ip : Single d.ip
  single_op : Single d.op
  single_jump : Single d.jump
  single_Y (b i) : Single (d.Y b i)
  single_p (b i) : Single (d.p b i)
  single_u (b i) : Single (d.u b i)
  single_m (b i) : Single (d.m b i)
  single_del (b i) : Single (d.del b i)
  single_shift (b i) : Single (d.shift b i)
  single_v0 (b i) : Single (d.v0 b i)
  single_masked (b i) : Single (d.masked b i)
  valid_iY : ExteriorPotential.Valid d.iY
  valid_oY : ExteriorPotential.Valid d.oY
  norm_Y (b i) : ‖2 * d.Y b i - 1‖ < 1

/-- Material derivative in a lane. -/
def D (b : Block) (i : Strip) (f : (τ.prod zTile).Qpkt) :=
  dt f + d.u b i * dz f

/-- Log radial speed. -/
def W : (τ.prod zTile).Vol := fun b i =>
  d.D b i (d.Y b i) * Ring.inverse (2 * d.Y b i)

/-- Radial acceleration over radius. -/
def rr : (τ.prod zTile).Vol := fun b i =>
  d.D b i (d.D b i (d.Y b i)) * Ring.inverse (2 * d.Y b i) -
    (d.W b i) ^ 2

/-- Through-pressure density, raw. -/
def g : (τ.prod zTile).Vol := fun b i =>
  -(d.m b i * d.rr b i)

variable [Challenge]

/-- Prescription from the axial design and density windows. -/
structure Spec [Layout] [KPop] [DPop] [PadPop] : Prop where
  v0_apply (b i) {x} : x ∈ (τ.prod zTile).qSlab.dom →
    d.v0 b i 0 x = rest b i (Frame.z x) x.2
  shift_apply (b i) {x} : x ∈ (τ.prod zTile).qSlab.dom →
    d.shift b i 0 x = (origin - Frame.t x : 𝓡) * d.v0 b i 0 x + d.del b i 0 x
  masked_apply (b i) {x} : x ∈ (τ.prod zTile).qSlab.dom →
    d.masked b i 0 x =
      window b i x.2 (Frame.z x + cre (d.shift b i 0 x)) *
        (1 + dz (d.shift b i) 0 x)
  m_apply (b i) {x} : x ∈ (τ.prod zTile).qSlab.dom →
    d.m b i 0 x = amplitude b i x.1.2 x.2 * d.masked b i 0 x

def N := total d.m

def J := total (d.m * d.u)

def G := total d.g

variable [Vacuum]

/-- Geometric equations, layer through-integrations, reduced pressure
from inner wall up to any level, vacuum on each side, jump.
Do not yet impose pressure compatibility at top. -/
structure Geometry : Prop where
  oY_eq : d.oY = d.iY + d.N
  Y_eq : d.Y = liftV d.iY + column d.m
  oF_eq : d.oF = d.iF - (d.J - (U : 𝓒) • d.N)
  ip_eq : d.ip = ExteriorPotential.pressure .inner d.iY d.iF
  op_eq : d.op = ExteriorPotential.pressure .outer d.oY d.oF
  p_eq (b i) : d.p b i = liftV d.ip b i + red (column d.g b i)
  red_jump : red d.jump = ExteriorPotential.pot .outer d.oY d.oF -
    ExteriorPotential.pot .inner d.iY d.iF

/-- Exact quiet equations on the slab. -/
structure Law : Prop extends Good d, Geometry d where
  kin_i : red d.iF = dt d.iY + (U : 𝓒) • dz d.iY
  kin_o : red d.oF = dt d.oY + (U : 𝓒) • dz d.oY
  compat : d.ip + red d.G = d.op
  jump_eq : dt d.jump + (U : 𝓒) • dz d.jump =
    ExteriorPotential.bern .outer d.oY d.oF - ExteriorPotential.bern .inner d.iY d.iF - d.G
  continuity (b i) : dt (d.m b i) + dz (d.m b i * d.u b i) = 0
  axial (b i) : d.D b i (d.u b i) + d.p b i + d.rr b i * dz (d.Y b i) = 0
  shift_eq (b i) : d.D b i (d.shift b i) = -d.u b i
  masked_eq (b i) : dt (d.masked b i) + dz (d.masked b i * d.u b i) = 0

/-- Initial slice prescription (standalone emission). -/
structure Start (t : 𝓡) : Prop where
  shift (b i) : Packet.Sync {t} (d.shift b i) (0 : (τ.prod zTile).Qpkt)
  jump : Packet.Sync {t} d.jump (total (d.m * d.W))
  impulse (b i) :
    Packet.Sync {t} (d.u b i - d.v0 b i)
      (liftV (ExteriorPotential.pot .inner d.iY d.iF) b i +
        dz (column (d.m * d.W) b i) - d.W b i * dz (d.Y b i))

end Sheet
end AxisymmetricTransport

class BedLaw [Challenge] [Vacuum] [AxisymmetricTransport] : Prop where
  law : AxisymmetricTransport.emission.Law
  start : Challenge.goal = .narrow → AxisymmetricTransport.emission.Start Time.start

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
