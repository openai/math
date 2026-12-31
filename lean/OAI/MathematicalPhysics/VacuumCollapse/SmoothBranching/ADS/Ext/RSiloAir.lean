module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlidePort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTScale

/-!
# Compact arena at a step (and at dawn)

Its scale parameters and reference fields are obtained at the world index,
and its annulus from the environment in use. For preliminary work and
continuity at the first step there's also a version with preliminary annulus
(e.g. guess for the dividing label).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage T.Glide Silo

/-- Axial order of the private disks. -/
def T.mz [Request] [Design] [Moment] : ℝ := (⌈h ^ (-3 / 2 : ℝ)⌉₊ : ℝ)

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]

def Silo.arena (l : Lane) (w : UIdx) (a : Ann ℝ) : Hall ℝ :=
  letI : UIdx := w
  { lane := l
    d := d
    h := h
    s := photonWidth
    m := m
    ann := a
    off := Vista.off
    mz := if l = .main then 1 else T.mz
    eta := if l = .main then Aperture.eta else Aperture.slow }

def Silo.arenaK [Zoom] (l : Lane) (w : Hy UIdx) (a : Hy (Ann ℝ)) : Hall K where
  lane := l
  d := K.of (arena l w a).d
  h := K.of (arena l w a).h
  s := K.of (arena l w a).s
  m := K.of (arena l w a).m
  ann := Ann.shadow a
  off := shadowZ (Fin 4 → K) K (arena l w a).off
  mz := if l = .main then 1 else K.of (arena l w a).mz
  eta := if l = .main then K.real Aperture.eta else K.of (arena l w a).eta

def Stage.Site.hall (p : Site) : Hall ℝ := arena p.lane p.world p.env.ann

def Stage.Site.hall0 (p : Site) : Hall ℝ := arena p.lane p.world p.env.ann0

def Stage.Site.venue (p : Site) : Cloth ℝ :=
  letI : UIdx := p.world
  Vista.venue p.lane

namespace Stage.Scenario
variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

def hall : Hall K := arenaK lane world point.env.ann

def venue : Cloth K :=
  shadowZ (Fin 4 → K) (Matrix (Fin 4) (Fin 4) K) point.venue

end Stage.Scenario

namespace Silo

def dawnVenue : Hy (Cloth ℝ) := Vista.venue .main

def dawnVenueK : Cloth K :=
  shadowZ (Fin 4 → K) (Matrix (Fin 4) (Fin 4) K) dawnVenue

variable [T.Glide.Early]

def dawnHall [u : UIdx] : Hall ℝ :=
  arena .main u Early.ann

def dawnHallK : Hall K :=
  arenaK .main (fun [u : UIdx] => u) Early.ann

end Silo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
