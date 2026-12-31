module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicHarp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.R
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSeed

-- internal

/-!
# Leading radiation in a venue

A choice of TT basis at the past tail determines a polarization
basis at the vertex. See [V] §§H5, K2.3. The pair of amplitudes on
the rays can then be given explicitly by regular conic propagation.

A `Harp` (coefficient prescription in the TT basis) gives:
* `tip` — incoming leading radiation at the vertex,
* `strum` — actual amplitude profile on the regular part.

Thus `tip` matches inward *radius* times amplitude. Equivalently,
the vertex value of `duration` times amplitude is the negative of
`tip`, for *signed* duration on either side.

Here we always use aligned components. Labels refer to
the reference echo.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue

set_option autoImplicit false

open ER Veil

variable {c : Source.Config} {j : Job c}

/-- Polarization basis at the vertex, smooth in label. -/
def basis (v : Venue j) (i : j.Id) (x : Pt) : Fin 2 → Ten ℝ := /-impl-/
  Classical.epsilon (v.Seeded i) x

@[expose] section

variable (v : Venue j)

/-- Basis amplitudes on the regular part of the packet. -/
def amp (i : j.Id) (p : Pt) : Fin 2 → Ten ℝ :=
  let x := (j.beam i).dec p
  let r := Conic.R (j.beam i).a j.base.ice j.base.pull x (p 0)
  fun m => (x 0 - p 0)⁻¹ • r.mulVec (v.basis i x m)

def tip (u : Harp j) (i : j.Id) (k : ℤ) (x : Pt) : Ten ℂ :=
  blend (v.basis i x) (u i k x)

def strum (u : Harp j) (i : j.Id) (k : ℤ) (p : Pt) : Ten ℂ :=
  blend (v.amp i p) (u i k ((j.beam i).dec p))

local notation "Patch" i:max => j.arena ∩ Beam.punct (j.beam i) j.G (8*j.w)

structure Voice : Prop where
  smooth (i) : COn ⊤ (v.basis i) {x | Label x}
  stereo (i) : ∀ x ∈ Labels (j.beam i).o (8*j.w),
    let p := (j.beam i).a.pos (x 0)
    Carve.Stereo (j.base.pull p) ((j.G p).skyQ (X.tail x)) (v.basis i x)
  regular (i) : COn ⊤ (v.amp i) (Patch i)
  wave (i) : ∀ p ∈ Patch i,
    Carve.Stereo (j.base.pull p) (grad4 (j.beam i).phase p) (v.amp i p)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue
