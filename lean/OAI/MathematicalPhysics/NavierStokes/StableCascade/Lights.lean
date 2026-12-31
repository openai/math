module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Game
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstructionPayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential

/-!
# Aperture source witnesses

At the main chamber we don't just need control on the size of the emitted
velocity; we need to identify it locally as coming from an interior source.
`Glows` asks for *exact* agreement with a Biot–Savart field on the
aperture in the sharp world. Test this at arbitrary hyperreal times,
even up to the edges of slots, on either side.

`Lights`: a sufficient criterion, in terms of raw representatives.
The other classes combine this and air provenance.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade

open Analysis.AsymptoticField

namespace CavityDisplay

open Set PhysicalCascade
open scoped FastCol FastVector ContDiff

variable [Scale] [p : Params]

namespace Shade

abbrev aperture := HarmonicTransfer.TwoRegionControl.e 219
abbrev radius := Real.exp (HarmonicTransfer.Ex.Rc - p.S 1062)

def frame (t : Hyper ℝ) (x : AsymptoticVector3) : CapsuleExposure.Fax.X →L[𝓡] AsymptoticVector3 :=
  (SolX.evalMap (m := 1000200) (by decide) x).comp
    ((MCad.eval t).comp SmTime.trace)

abbrev field (t : Hyper ℝ) (f : CapsuleExposure.Fax.X) (x : AsymptoticVector3) := frame t x f

variable [r : HarmonicTransfer.Guard.Rooms]

/-- Interior to the guard; small compared to the aperture; extra small
up to the end of placement. -/
def zone (t : 𝓡) : Set AsymptoticVector3 :=
  {x | 0.19 ≤ r.d t x ∧ ‖x‖ ≤ radius ∧
    (t ≤ HarmonicTransfer.TwoRegionControl.tBack → ‖x‖ ≤ Real.exp (HarmonicTransfer.Ex.Rc / 2))}

structure Source (t : 𝓡) (W : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular W
  sol : cdiv univ W = 0
  supp : Function.support W ⊆ zone t

variable {t : 𝓡} {W : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

theorem Source.sealed (h : Source t W) (hn : W x ≠ 0) : 0.19 ≤ r.d t x :=
  (h.supp hn).1

theorem Source.small (h : Source t W) (hn : W x ≠ 0) :
    ‖x‖ ≤ Real.exp (HarmonicTransfer.Ex.Rc - p.S 1062) :=
  (h.supp hn).2.1

theorem Source.early (h : Source t W) (hn : W x ≠ 0) :
    t ≤ HarmonicTransfer.TwoRegionControl.tBack → ‖x‖ ≤ Real.exp (HarmonicTransfer.Ex.Rc / 2) :=
  (h.supp hn).2.2

theorem Source.bounded (h : Source t W) : BoundedSupport W :=
  ⟨radius, fun _ hx => not_ne_iff.mp fun hn => hx.not_ge (h.small hn)⟩

end Shade

section

variable [HarmonicTransfer.Guard.Rooms]

structure SourceAt (t : 𝓡) (F W : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends Shade.Source t W where
  view {x} : ‖x‖ ≤ HarmonicTransfer.TwoRegionControl.e 219 → F x = NearlyInternal.cBs W x

def Sourced (t : 𝓡) (F : AsymptoticVector3 → AsymptoticVector3) : Prop := ∃ W, SourceAt t F W

def Glows (f : CapsuleExposure.Fax.X) : Prop :=
  ∀ t : Hyper ℝ, Sourced t.col (Shade.field t f)

end

/-- At a single raw time in either activation phase. -/
structure Donor [Almanac] (i : ℕ) (A ε t r : ℝ) (w F : VF) : Prop where
  time : t ∈ wakes i
  radius : (r = writerRad i ∧ t ≤ 0.18) ∨ r = postRad i
  reg : ContDiff ℝ 2 w
  sol : coordDivergence w = 0
  bound : ∀ x, ‖w x‖ ≤ A
  tail : ∀ x, ‖x‖ ≤ 0.4 * cash 218 i → D i t x ≤ 0.2 → ‖w x‖ ≤ ε
  proxy : F = box (cash 218 i) r w

/-- If there's a representative obtained from the literal proxy applied
to donor vorticity slices. No time regularity of the raw vorticity needed;
not even piecewise continuity. -/
class Lights [HarmonicTransfer.Guard.Rooms] [Almanac] : Prop where
  issue {f : CapsuleExposure.Fax.X} {F} {A ε : RepresentativeSequence ℝ} (hr : Represents F f)
      (hA : PolyGrowth A) (hε : Rapid ε)
      (hd : Ev i, ∀ t, F i t = 0 ∨ ∃ r w, Donor i (A i) (ε i) t r w (F i t)) :
      Glows f

end CavityDisplay

open Analysis.AsymptoticField CapsuleExposure WakeConstruction Activation AmbientField

variable [Scale] [Params] [HarmonicTransfer.Guard.Rooms] [Screens] [Engine]

class RegularStages.EngineLight : Prop where
  burn {x} : Engine.run.Ok x → Blend (Engine.run.out x) ∧ CavityDisplay.Glows (Engine.run.out x)

variable [Width] [Gates] [Palette]

/-- Two spatial guarantees on a Main model report. Even at unrelated weather. -/
class Aura.MainLight : Prop where
  lit {x s y z w} :
    (Gates.enter .early).Ok x → (Gates.flash .early s).Ok y →
    Palette.run.Ok z → Engine.run.Ok w →
    let f := (Gates.enter .early).out x + (Gates.flash .early s).out y +
      (Palette.run.out z).1 + Engine.run.out w
    Blend f ∧ CavityDisplay.Glows f

namespace RegularStages

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet] [PortObservation.Op]

class LightLaw : Prop where
  main {m f} : Valid m f → CavityDisplay.Glows f.main.val ∧ CavityDisplay.Glows f.main.vel

end RegularStages
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
