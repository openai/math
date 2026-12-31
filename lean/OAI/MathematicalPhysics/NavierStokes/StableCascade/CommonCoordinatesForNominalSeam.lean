module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
import OAI.Analysis.AsymptoticField.VecDescent

/-!
# Common coordinates for the nominal seam

Matching up the raw coordinates, times and accumulation point with
those of Paper II. Also masks on closed windows.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField
variable [Scale]

open HarmonicTransfer StableCascade

namespace Slot

lemma last_lt_two : Slot.last < 2 := Age.C.good.last_lt_two

lemma represents_physLast : Represents PhysicalCascade.lastTime Slot.last :=
  Hyper.projectsTo_mk.mp Age.projectsTo_last

end Slot

namespace PhysicalCascade.Home

variable [Params]

theorem boost : VRep PhysicalCascade.boost Slot.boost := by
  have ax : Slot.axial = cpowN (Ex.N + Ex.Rc + Ex.Bd) := by
    rw [Slot.axial, Slot.vStar_eq, ← mul_assoc, ← cpowN_add, ← cpowN_add, ← cpowN_add,
      add_assoc, show Ex.T + Ex.U = Ex.Bd from add_sub_cancel ..]
  rw [Slot.boost, ax]
  exact (vrep_unitVec _).smul (represents_cpowN _)

theorem pole {t : RepresentativeSequence ℝ} {s : 𝓡} (r : Represents t s) :
    VRep (fun i => PhysicalCascade.pole i (t i)) (Slot.center s) :=
  boost.smul (Represents.one.sub r)

end PhysicalCascade.Home

/-!
## Interpretation of seals

Through nominal closed lifetimes, for the same era times irrespective
of coincidences in Col.
-/

namespace PhysicalCascade

open Set
variable [p : Params]

open scoped FastVector FastCol
open HarmonicTransfer.Guard (Stamp)

/-- Represents a seal, used on a closed time span in the slot chart. -/
def Reflects (I : ℕ → Set ℝ) (q : ℕ → ℝ → R3 → ℝ) (z : Guard.Stamp) : Prop :=
  ∀ ⦃t : RepresentativeSequence ℝ⦄ ⦃s : 𝓡⦄ ⦃x : RepresentativeSequence R3⦄ ⦃y : AsymptoticVector3⦄,
    Represents t s → VRep x y → (Ev i, t i ∈ I i) →
    Represents (fun i => q i (t i) (x i)) (z s y)

class Echo [Almanac] [r : Guard.Rooms] : Prop where
  q : Reflects season Q r.q
  d : Reflects wakes D r.d
  e : Reflects pockets E r.e
  s : Reflects (fun _ => univ) S Guard.minus

end PhysicalCascade

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
