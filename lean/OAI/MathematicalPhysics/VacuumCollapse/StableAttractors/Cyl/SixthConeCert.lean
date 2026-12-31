module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs

/-!
# Radial certificate for a horizon (V B2)

`Cert k s g I h f c`: on either cylinder, `f` is a radial certificate at slab
times `I`. In all applications `IsHorizon` will hold too. We normalize
to `0.25` at the horizon. Larger values are on the rim side; there the
spatial radial slope is at least `c` and (in the repelling time direction,
interior future/exterior past) all physical causal slopes give derivative
at least `c * (f - 0.25)`. Thus in the exterior the analogous radius
increasing toward the cap is `1.5 - f`; both match the coordinate `r` near
the overlap. The extension of `f` on the center side is regular but not
required to be a radial or temporal coordinate.

For strongly perturbed radial models use `simpleCert`; for more general
transfers construct the required `f` as in B3 / Course.3.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

/-- Coordinate outward radial vector on one chart, defined away from the axis. -/
def radial (x : X 4) : X 4 := X.cons 0 (ang (X.tail x))

structure Cert (k : ℕ∞) (s : Side) (g : GField) (I : Set ℝ)
    (h : Horizon) (f : X 4 → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  reg (x : X 4) : x 0 ∈ I → x ∈ tube 1 → CAt k f x
  rim (x : X 4) : x 0 ∈ I → x ∈ tube 1 → 0.49 ≤ rad x → f x = rad x
  eq (x : X 4) : x 0 ∈ I → x ∈ tube 1 → (f x = 0.25 ↔ gap h x = 0)
  lt (x : X 4) : x 0 ∈ I → x ∈ tube 1 → (f x < 0.25 ↔ gap h x < 0)
  slope (x : X 4) : x 0 ∈ I → x ∈ tube 1 → 0 ≤ gap h x →
    c ≤ fderiv ℝ f x (radial x)
  speed (x : X 4) : x 0 ∈ I → x ∈ tube 1 → 0 ≤ gap h x →
    ∀ v : X 4, v 0 = 1 → Future (g x) dtCov v →
      c * (f x - 0.25) ≤ -s.sign * fderiv ℝ f x v

namespace CertAux

abbrev dir (x : X 4) := ang (X.tail x)
abbrev ray (x : X 4) (r : ℝ) := X.cons (x 0) (r • dir x)
abbrev foot (h : Horizon) (x : X 4) := ray x (h x)

def rise (r : ℝ) := Real.smoothTransition (10 * (r - 0.10))
def band (r : ℝ) := rise r * rise (0.50 - r)
def seed (x : X 4) := rise (rad x) * rad x

end CertAux

open CertAux

/-- Adjust a trial certificate to be exact on h. Subtract its trace error
with a cutoff (so no change if already exact). -/
def adapt (h : Horizon) (f : X 4 → ℝ) (x : X 4) : ℝ :=
  f x - band (rad x) * (f (foot h x) - 0.25)

/-- A simple candidate; adapt the (cut-off) radius itself. -/
def simpleCert (h : Horizon) (x : X 4) : ℝ := adapt h seed x

namespace Cert

variable {k j : ℕ∞} {s : Side} {g : GField} {I J : Set ℝ} {h : Horizon} {f : X 4 → ℝ}
  {x : X 4} {c : ℝ}
variable (hc : Cert k s g I h f c)
include hc

theorem mono (hk : j ≤ k) (hJ : J ⊆ I) : Cert j s g J h f c where
  pos := hc.pos
  reg _ t x := (hc.reg _ (hJ t) x).of_le (WithTop.coe_le_coe.mpr hk)
  rim _ t := hc.rim _ (hJ t)
  eq _ t := hc.eq _ (hJ t)
  lt _ t := hc.lt _ (hJ t)
  slope _ t := hc.slope _ (hJ t)
  speed _ t := hc.speed _ (hJ t)

variable (ht : x 0 ∈ I) (hx : x ∈ tube 1)
include ht hx

lemma ge : 0.25 ≤ f x ↔ 0 ≤ gap h x := by rw [← not_lt, hc.lt _ ht hx, not_lt]

lemma gt : 0.25 < f x ↔ 0 < gap h x := by
  rw [lt_iff_le_and_ne, hc.ge ht hx, ne_comm, Ne, hc.eq _ ht hx, eq_comm, ← lt_iff_le_and_ne]

end Cert

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
