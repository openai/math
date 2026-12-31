module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain

/-!
# Fixed setup for augmented evolution

A stage consists of domain, period, settings. Rate, profile and force live
separately (in `Feed`). The domain is closed in all spacetime and given
in the **aligned** coordinates. Conversely settings and forces are in
**lab** (Eulerian) coordinates. We work in the interior cylinder. As usual we
keep the hypotheses (e.g., closedness) separate from the data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set

/-- The domain is specified in aligned coordinates, settings in lab coordinates. -/
structure Stage where
  D : Set (X 4)
  L : ℝ
  par : ER.Settings

/-- Uniform spacetime inward cones with horizontal axis depending only on space. -/
def HCones (D : Set (X 4)) (δ : ℝ) : Prop :=
  ∀ x : X 3, ∃ v : X 3, ‖v‖ ≤ 1 ∧ ∀ t : ℝ, InwardAt D (X.cons t x) (X.cons 0 v) δ

namespace Stage

variable (s : Stage)

def slice (t : ℝ) : Set (X 3) := X.cons t ⁻¹' s.D
def slab (I : Set ℝ) : Set (X 4) := {x ∈ s.D | x 0 ∈ I}
def block : Set ℝ := Icc 0 s.L

/-- Periodic domain, uniformly Lipschitz (time-independent cone cover). -/
structure Valid (s : Stage) : Prop where
  pos : 0 < s.L
  closed : IsClosed s.D
  small : s.D ⊆ Cyl.tube 1
  ray : ∀ t, Cyl.focus ∈ s.slice t
  echo : Function.Periodic s.slice s.L
  cones : ∃ δ > 0, HCones s.D δ

end Stage

/-- Constant rates. -/
abbrev Speed (E : Type) := Fin 4 → E
/-- Primitive specifying a pulse, in reference coordinates (as for `Source.Profile`). -/
abbrev Prof (E : Type) := X 3 → Fin 2 → E
/-- Eulerian metric components or acceleration. -/
abbrev Tensor (E : Type) := X 4 → ER.Ten E
/-- Input triple subject to variation: rates, message profile, acceleration.
We take one pulse profile, to be repeated. -/
abbrev Feed (E : Type) := Speed E × Prof E × Tensor E

namespace Feed

variable {E : Type}

abbrev speed (u : Feed E) := u.1
abbrev rates (u : Feed ℝ) : Cyl.Rates := u.speed
abbrev profile (u : Feed E) := u.2.1
abbrev force (u : Feed E) := u.2.2

def ofSpeed [Zero E] (v : Speed E) : Feed E := (v, 0, 0)
def ofProfile [Zero E] (p : Prof E) : Feed E := (0, p, 0)
def ofForce [Zero E] (f : Tensor E) : Feed E := (0, 0, f)

def map {F : Type} (f : E → F) (u : Feed E) : Feed F :=
  (f ∘ u.speed, fun x => f ∘ u.profile x, fun x => f ∘ u.force x)

abbrev ofReal : Feed ℝ → Feed ℂ := map Complex.ofReal
abbrev re : Feed ℂ → Feed ℝ := map Complex.re
abbrev im : Feed ℂ → Feed ℝ := map Complex.im

end Feed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
