module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.FourthRaysJacobi

/-!
# Jacobi rank and crossing the exterior horizon
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Cyl

variable [Epoch]

def exteriorGen [Cur] (x : X 4) : X 4 :=
  Ray.event 1 (Ray.rhs (station.wide .outer) 0 (x 0)
    (X.tail x, X.tail (normal .outer (station.H .outer) x)))

def exteriorNormal [Cur] (l : Kit.Lens) (b : Tube) (x : X 4) :=
  jac (fun z => b.back (cross .outer z - (album l).offset)) x 0

def Crosses (l : ℋ Kit.Lens) (A : ℋ Rail) (b : ℋ Tube) (x : ℋ (X 4)) : Prop :=
  InTube A.c.s A.c.hi x ∧
  (Ev (∃ t ∈ l.lineTimes .outer, stamp l .outer t = x 3)) ∧
  Cv (gap (station.H .outer) (traceEmb l b .outer x)) 0

def GeneratorSecant (x y : ℋ (X 4)) : Prop :=
  Ev (|y 0 - x 0| ≤ shutter ^ 50) ∧
  Cv ((y 0 - x 0)⁻¹ • (y - x) - exteriorGen x) 0

/-- Rank and non-tangency assertions:

* lower bound for size of the transfer matrix, also its determinant near
  horizon crossing;
* at crossings the label covector pairs nontrivially with exterior generator;
* two sheet points at crossings can't form a short secant in the generator
  direction (`pair` more quantitatively allows points off the sheet). -/
structure OpenSky (l : ℋ Kit.Lens) (A : ℋ Rail) (b : ℋ Tube) : Prop where
  transfer {u t : ℋ ℝ} (h : InTube A.c.s A.c.hi (ixt u 0 t)) :
    ordinary.Dom (min 1 |t|) ‖b.transfer A.c.s u t‖
  det {x : ℋ (X 4)} (h : Crosses l A b x) :
    ordinary.Dom (1 : ℋ ℝ) (b.transfer A.c.s (x 0) (x 3)).det
  transverse {x : ℋ (X 4)} (h : Crosses l A b x) :
    let z : ℋ (X 4) := traceEmb l b .outer x
    ordinary.Dom (1 : ℋ ℝ) (exteriorNormal l b z ⬝ᵥ exteriorGen z)
  pair {x y : ℋ (X 4)} (hx : Crosses l A b x) (hy : Crosses l A b y)
      (h : GeneratorSecant (traceEmb l b .outer x) (traceEmb l b .outer y)) :
    ordinary.Dom (traceEmb l b .outer y - traceEmb l b .outer x) (max ‖xx x‖ ‖xx y‖)

def Crossings : Prop :=
  ∀ {n} {D : Reed n} {l : ℋ Kit.Lens} {A : ℋ Rail} {σ : ℋ (X n → Seed)},
    D.Builds l A σ → Sharp l (σ D.p) → OpenSky l A (D.draw A σ D.p)

/-! ## Nominal aiming coordinates at the waist -/

/-- Spatial transverse tail label held fixed. Endpoint coordinates
(longitudinal tail label, transverse momentum ratio, clock). -/
def waistAim [Cur] (l : Kit.Lens) (x : X 4) : X 4 :=
  (rail l).nominal.E (x 3)
    (X.cons (x 0) (X.tail (rail l).key.1), -X.cons 1 (xx x))

def waistPt [Cur] (l : Kit.Lens) : X 4 :=
  ixt ((rail l).key.1 0) (-X.tail (rail l).key.2) 0

def WaistRank : Prop :=
  ∀ l : ℋ Kit.Lens, Ev l.Ok →
    ordinary.Dom (1 : ℋ ℝ) (jac (waistAim l) (waistPt l)).det

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
