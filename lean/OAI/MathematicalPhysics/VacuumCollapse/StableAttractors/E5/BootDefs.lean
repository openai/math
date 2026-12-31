module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo

/-!
# Supported bootstraps (V E5, N4.2; Drift)

Test for obtaining a corrected **periodic** solution from finite-slab a priori estimates
and uniqueness at a lower level for eternal solutions. This is for the exterior problem,
support inside the spatial ball. No stability assumption up front.
See Boot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
@[expose] public section
noncomputable section

open ER Wave Cyl Set MeasureTheory

/-- Spatially differentiated first-order energy test (scaled). Here norm2 is the L²
norm; used with regularity and support via Corrects. -/
def Energy (q : ℕ) (S : ℝ) (w : TenF) (t M : ℝ) : Prop :=
  ∀ d : List (Fin 3), d.length ≤ q →
    let u := pds (d.map Fin.succ) w
    norm2 volume (slice (jet u (pd 0 u)) t) ≤ M * S ^ d.length

/-- Trial cycle. Like Cycle, with inflow and channels cap-only; they need only have
regularity k. Trial solves in a collar. Correction value displacements up to B
lie in a safe hyperbolicity neighborhood. -/
structure Trial (k : ℕ∞) (R a L B : ℝ) (s : Settings) (g : TenF) : Prop where
  radius : R ∈ Ioo 0 Real.pi
  period : 0 < L
  rim : Rim .supp R g
  periodic : s.Periodic L
  cap : CapOnly s
  channels : ∃ d > 0, s.Channels k (interior (box R a L)) d
  base : s.RegBase k (Cyl.tube R)
  periodic_g : Cyl.Periodic g L
  field : COn k g (Cyl.tube R)
  safe : ∀ x ∈ Cyl.tube R, ∀ z : Ten ℝ, ‖z‖ ≤ B → Temporal (unpack (g x + z))
  collar : ∃ r ∈ Ioo 0 R, ∀ x ∈ Cyl.tube R, r ≤ rad x → (s.repeated a L).F g x = 0

/-- Correction on a time interval, its regularity sufficient to state the energy
bounds classically. The supported condition can be required everywhere (despite
the fact we test regularity only along the slab). -/
structure Corrects (q : ℕ) (S M B R a L : ℝ) (s : Settings) (g : TenF)
    (I : Set ℝ) (w : TenF) : Prop where
  reg : COn (q + 5 : ℕ) w (Wave.slab I)
  supp : ∀ x, R < rad x → w x = 0
  solves : ∀ x ∈ Cyl.tube R, x 0 ∈ I → (s.repeated a L).F (g + w) x = 0
  energy : ∀ t ∈ I, Energy q S w t M
  safe : ∀ x ∈ Wave.slab I, ‖w x‖ ≤ B

/-- A priori bootstrap improvement on finite slabs with zero correction Cauchy data:
if Corrects holds through time T, the energy and value bounds at T improve by half. -/
def Improves (q : ℕ) (S M B R a L : ℝ) (s : Settings) (g : TenF) : Prop :=
  ∀ T, a < T → ∀ w : TenF, ydata w a = 0 →
    Corrects q S M B R a L s g (Icc a T) w →
    Energy q S w T (M / 2) ∧ (∀ x, ‖slice w T x‖ ≤ B / 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
