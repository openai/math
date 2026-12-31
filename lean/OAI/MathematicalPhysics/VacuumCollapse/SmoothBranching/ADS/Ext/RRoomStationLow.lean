module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CR
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir

/-!
# Film: stationary twin data

These are metric/source fields shared in the AdS exterior, on the main
lane. We use the elliptic solver `Ell.cr` under the hood; only need to
*store* a pair of sources. Reconstruction is exact. The gauge source is
immutable.

* The world gives the active ground solution (reference metric `venue`).
* `mist` reads a source, in compact response with the world parameters,
  as a metric presentable to the wave program. It agrees inside a belt
  with the actual elliptic solution and extends harmlessly. The actual
  cosmological constant is used except during a preliminary construction
  ("dawn") at zero.
* The "twin" source yields the stationary (through-wall) income for the
  generation. On renewal, the old twin source survives one more year as the
  "base" used to regenerate a nomination metric.

See ADS `rell`, especially reservation and renewal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage Silo

namespace Room.Station

structure Ground (R : Type) where
  h : R
  a : R
  S : Cloth R
  /-- Big source on satellite disks. The rest (`S - SD`) is small. -/
  SD : Cloth R
  H : (Fin 4 → R) → Fin 4 → R
  venue : Cloth R

namespace Ground

section
variable [Ell.Respond] (d : Ground ℝ) (Λ : ℝ) (s : Cloth ℝ)

def shutter (r : ℝ) : ℝ :=
  Real.smoothTransition ((0.38 ^ 2 - (r - 3) ^ 2) * 100)

def cr : Cloth ℝ := Ell.cr d.h d.a Λ s d.H

def mist : Cloth ℝ := fun x =>
  d.venue x + shutter (Ax.srad x) • (d.cr Λ s x - d.venue x)
end

section
variable [Ell.KRespond] [Zoom] (d : Ground K) (Λ : K) (s : Cloth K)

def kshutter (r : K) : K :=
  K.smoothTransition ((0.38 ^ 2 - (r - 3) ^ 2) * 100)

def kcr : Cloth K := Ell.kcr d.h d.a Λ s d.H

def kmist : Cloth K := fun x =>
  d.venue x + kshutter (AxK.srad x) • (d.kcr Λ s x - d.venue x)
end

end Ground

structure Film (R : Type) where
  base : Cloth R
  twin : Cloth R

instance : Inhabited (Film ℝ) := ⟨⟨0, 0⟩⟩

/-! ### Zooming -/

section
variable [Zoom]

def project (f : Hy (Cloth ℝ)) : Cloth K :=
  shadowZ (Fin 4 → K) (Matrix (Fin 4) (Fin 4) K) f

def Ground.shadow (d : Hy (Ground ℝ)) : Ground K where
  h := K.of d.h
  a := K.of d.a
  S := project d.S
  SD := project d.SD
  H := shadowZ (Fin 4 → K) (Fin 4 → K) d.H
  venue := project d.venue

def Film.shadow (f : Hy (Film ℝ)) : Film K :=
  ⟨project f.base, project f.twin⟩

end

/-! ### Production -/

/-- World sources of the ground solution. -/
class Backdrop [Request] [Design] [Forecast] [Block] where
  S : Hy (Cloth ℝ)
  SD : Hy (Cloth ℝ)
  H : Hy ((Fin 4 → ℝ) → Fin 4 → ℝ)

/-- Preliminary stock (also seeds both base and twin in year zero). -/
class DawnStock [Request] [Design] [Forecast] [Block] where
  S : Hy (Cloth ℝ)

/-- Maker of the next twin. -/
class NewStock [Request] [Design] [Forecast] [Block] [Script] [Cast] where
  S [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Hy (Cloth ℝ)

end Room.Station
open Room.Station

/-! ### Retrieval -/

def Bus.film (s : Bus) : Film ℝ := s.get 900000

variable [Request] [Design] [Forecast] [Block]
variable [Backdrop] [Vista] [DawnStock]

def Stage.Site.ground (p : Site) : Ground ℝ :=
  letI : UIdx := p.world
  ⟨h, holeSpin, Backdrop.S, Backdrop.SD, Backdrop.H, p.venue⟩

namespace Stage.Input

def film (p : Input) (s : Bus) : Film ℝ :=
  letI : UIdx := p.world
  if p.mark.i = 0 then ⟨DawnStock.S, DawnStock.S⟩ else s.film

variable [Aperture] [Ell.Respond]

def baseMist (p : Input) (s : Bus) : Cloth ℝ :=
  p.ground.mist p.hall.lam (p.film s).base

def twinMist (p : Input) (s : Bus) : Cloth ℝ :=
  p.ground.mist p.hall.lam (p.film s).twin

end Stage.Input

namespace Room.Station

def dawnGround : Hy (Ground ℝ) :=
  fun [i : UIdx] => Site.ground ⟨.main, i, default⟩

def dawnGroundK : Ground K :=
  Ground.shadow dawnGround

def dawnS : Cloth K := project DawnStock.S

def dawnMist [Ell.KRespond] : Cloth K :=
  dawnGroundK.kmist 0 dawnS

end Room.Station

namespace Stage.Scenario

variable [Script] [Cast] [Zoom] [Desk] [Desk.Compact] [Scenario]

def ground : Ground K := Ground.shadow point.ground

variable [Hand]

def film : Film K := Film.shadow (point.film Hand.old)

def newS [NewStock] : Cloth K := project NewStock.S

variable [Aperture] [Ell.KRespond]

def baseMist : Cloth K := ground.kmist hall.lam film.base
def twinMist : Cloth K := ground.kmist hall.lam film.twin
def newMist [NewStock] : Cloth K := ground.kmist hall.lam newS

end Stage.Scenario

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
