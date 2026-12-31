module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Moor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTiming

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCatalog -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTiming

-- internal

/-!
# Raw formulas and station journeys

Nominal placement certificate `Moored`: the catalog has clearance, shifted copies
are consistent, cold stripe prices are right, the rails run on schedule, and we
can describe shooting on a neighborhood of each nominal ruling. Main result `moored`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Cyl
variable [Epoch]

/-! ## Formulas -/

open Moor (mount)

theorem stripe_eq [Cur] (t : ℝ) (θ : X 2) :
    stripe t θ = waist (Moor.rate t θ) := /-impl-/ by rfl

theorem stamp_eq [Cur] (l : Kit.Lens) :
    stamp l = Moor.stamp l := /-impl-/ by rfl

theorem survey_eq [Cur] (l : Kit.Lens) :
    survey l =
      (let A := mount l (album l).s
       ⟨A.key, Moor.ride A, A.mast, A.c.hi, stamp l .outer l.stop⟩) := /-impl-/
  sealedSurvey.property l

/-! ## Journeys from perturbed bend data

Parametrize comoving launch near the rail via nearby roots at bend.
Run station rays exactly to the waist and back. Meet chamber-chart
rulings after reparametrizing by stamp germs.
-/

namespace Moor
open Ray (Phase event dil)
open Topology

abbrev Root := ℝ × Phase 3

section
variable [Cur] (l : Kit.Lens)

def base : Root := (l.t, l.z)

/-- Launch variable from any nearby root; rescale momentum by f. -/
def start (f : ℝ) (p : Root) : Phase 3 :=
  dil f (station.wideZoom.sample l.t p.1 p.2 (l.t + (album l).s.lo))

def factor :=
  (-(station.wideZoom.sample l.t l.t l.z (l.t + (album l).s.lo)).2 0)⁻¹

def offsetPt (y : X 4) := y - (album l).offset

/-- Exact root at the waist event, as germ. -/
def Return (p : Root) (f : ℝ) : Prop :=
  let L := (rail l).nominal
  ∀ᶠ q in 𝓝 p, L.Deep (q.1 - l.t) (start l f q) ∧
    L.state (q.1 - l.t) (start l f q) =
      (offsetPt l (event q.1 q.2), f • Ray.momentum stationI 0 q.1 q.2)

/-- Launch event (centered), chart readback at target stamp.
`d` is an extension through the nominal stamp at (base,t),
with speed there in `(0,C]`. -/
def Reads (s : Side) (t : ℝ) (d : Root × ℝ → ℝ) (C : ℝ) : Prop :=
  CAt 1 d (base l, t) ∧
  d (base l, t) = Ep.stamp l s t ∧
  deriv (fun v => d (base l, v)) t ∈ Set.Ioc 0 C ∧
  ∀ᶠ z in 𝓝 (base l, t),
    let p := z.1
    let source := start l (factor l) p
    (rail l).nominal.Runs (d z) source ∧
    readCylinder s ((rail l).nominal.E (d z) source + (album l).offset) =
      event z.2 (through station.wide s p.1 z.2 p.2)
end

structure Journey (i : ℋ Kit.Lens) : Prop where
  pilot : Rail.InnerPilot (rail i)
  outer : Rail.OuterPilot (xRail i)
  positive : Ev (0 < factor i)
  scale : ordinary.Dom (factor i) 1 ∧ ordinary.Dom (1 : ℋ ℝ) (factor i)
  key : Ev (start i (factor i) (base i) = (rail i).key)
  returns (p : ℋ Root) (hp : Cv (p - base i) 0) :
    Ev (∀ f, 0 < f → Return i p f)
  reads (s : Side) (t : ℋ ℝ) (ht : Ev (t ∈ i.lineTimes s)) :
    ∃ C : ℝ, Ev (∃ d, Reads i s t d C)
  tail (t : ℋ ℝ) (ht : Ev (t ≤ i.t)) :
    Ev (∀ᶠ p in 𝓝 (base i),
      (rail i).nominal.Deep (t - i.t) (start i (factor i) p) ∧
      (rail i).nominal.Z (t - i.t) (start i (factor i) p) =
        dil (factor i) (station.wideZoom.sample i.t p.1 p.2 t))

end Moor

structure Moored : Prop extends Catalogued where
  schedule : Scheduled
  journey {i : ℋ Kit.Lens} (hi : Ev i.Ok) : Moor.Journey i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
