module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs

/-!
# Unstable space and retarded response

[V] I1.3. We will use these definitions on a full ball station as well
as on wedge restrictions. Inputs here are **lab accelerations**. No
station geometry is required in the definitions. We make total choices and
only use them on good plays (with `Host`), and on good inputs (`Force`).
See `Dynamics` for the resulting API and `Spectral` and `Evolution` for
the proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open Source (Config)

variable {c : Config} (p : Play c)

/-- Real unstable seam space at working level. Includes neutral spectrum. -/
def Unstable : Submodule ℝ (Space c (work c)) :=
  ((level c).reality (work c)).real ⊓
    (outerProj (p.mono (work c)) 1).range.restrictScalars ℝ

/-- Echo on the real unstable space. -/
def act : p.Unstable ≃L[ℝ] p.Unstable :=
  Classical.epsilon fun A => ∀ x, (A x).val = p.mono (work c) x.val

/-- Real part of unstable projection. -/
def take : Space c (work c) →L[ℝ] p.Unstable :=
  Classical.epsilon fun P => ∀ x,
    (P x).val = ((level c).reality (work c)).reEnd (outerProj (p.mono (work c)) 1 x)

/-- The unstable part of a seam state. -/
def part (x : State c) : p.Unstable :=
  p.take (x.bundle (work c))

/-- Solution with working regularity on the whole line: in addition to
`lin` (whose regularity we repeat for convenience in this interface),
at each time the snapshot has the working remainder regularity. -/
structure IsRun (u : Feed ℝ) (x : Run c ℝ) : Prop where
  lin : p.Lin univ u x
  reg : p.Reg univ c.W x
  has : ∀ t, (p.linSnap u x t).Has (p.slice t) (work c)

/-- Continuing an unstable vector to the whole line, solving homogeneous
linearized equations. Unique on the domain of interest. -/
def continued (b : p.Unstable) : Run c ℝ :=
  Classical.epsilon fun x => p.IsRun 0 x ∧
    ∀ i : ℤ, p.linState 0 x (i * p.L) = ((p.act ^ i) b).val.val

/-- Response from zero in the past, to a lab acceleration. -/
def ret (f : Tensor ℝ) : Run c ℝ :=
  Classical.epsilon fun x => p.IsRun (.ofForce f) x ∧ ∃ t, p.Same (Iic t) x 0

/-- Unstable coefficient measured at seam `i`, referred back to seam zero. -/
def coeff (x : Run c ℝ) (i : ℤ) : p.Unstable :=
  (p.act ^ (-i)) (p.part (p.linState 0 x (i * p.L)))

/-- Unstable coefficient of the retarded solution after forcing ends. -/
def retU (f : Tensor ℝ) : p.Unstable :=
  Classical.epsilon fun b => ∀ᶠ i in Filter.atTop, p.coeff (p.ret f) i = b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
