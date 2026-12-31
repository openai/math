module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry

/-!
# Perturbing an ideal wire

A polygon of bends in the station lies on the entrance gate ray at its first pin,
the exit gate ray at its last pin, with each bend linked by a null ray.
No ray frequency data. Time order automatic in our applications.

`Prep` restores ideal wire data after an infinitesimal perturbation
of the polygon satisfying these constraints. `Pins` is designed to need
only bend events and outgoing directions, not attach the data to
particular ray representatives. The seeds provide further freedom
in pole placement, used in the Kit.5 argument.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Transmit

structure Polygon where
  /-- Bend events. -/
  x : ℕ → X 4
  /-- Unit outgoing momenta (including last). -/
  p : ℕ → X 3
deriving Inhabited

namespace Polygon

variable (P : Polygon)

def t (i : ℕ) : ℝ := P.x i 0

def pos (i : ℕ) : X 3 := X.tail (P.x i)

def z (i : ℕ) : Ray.Phase 3 := (P.pos i, P.p i)

structure Pins (n : ℕ) (G : X 4 → Mat 4) (s r : ℝ) (a b : Ray.Phase 3) : Prop where
  unit (i : ℕ) : i < n → len (P.p i) = 1
  first : P.pos 0 = (Ray.flow G 0 s (P.t 0) a).1
  last : P.z (n-1) = Ray.dflow G r (P.t (n-1)) b
  edge (i : ℕ) : i+1 < n →
    P.pos (i+1) = (Ray.flow G 0 (P.t i) (P.t (i+1)) (P.z i)).1

structure Near (P Q : ℋ Polygon) (n : ℋ ℕ) : Prop where
  x {i : ℋ ℕ} : Ev (i < n) → Cv (P.x i - Q.x i) 0
  p {i : ℋ ℕ} : Ev (i < n) → Cv (P.p i - Q.p i) 0

end Polygon

abbrev Seed := ℕ → X 2

def Seed.Tiny (u : ℋ Seed) (n : ℋ ℕ) : Prop :=
  ∀ i : ℋ ℕ, Ev (i ≤ n) → Cv (u i) 0

/-- Ruling direction as function of two adjacent seeds. -/
abbrev Flex := X 2 × X 2 → X 3

/-- At seeds infinitesimally close to 0 the local pole parametrization
has nondegenerate limiting first derivative in each of the two seed
blocks available to it. (One block is unavailable at first/last
bend.) Also controls variation, via convergence of jets through order two. -/
def Flex.Regular (f : ℋ Flex) (i n : ℋ ℕ) : Prop :=
  ∃ F : Flex,
    (∀ z : ℋ (X 2 × X 2), Cv z 0 → CvJet 2 f z F 0) ∧
    (Ev (0 < i) → ∀ v : X 2, fderiv ℝ F 0 (v, 0) = 0 → v = 0) ∧
    (Ev (i+1 < n) → ∀ v : X 2, fderiv ℝ F 0 (0, v) = 0 → v = 0)

end Transmit
end

namespace Wire

open Transmit

def polygon (w : Wire) (G : X 4 → Mat 4) : Polygon where
  x i := (w.leg i).event G
  p i := momDir ((w.leg i).sweep G 1).2

/-- A wire restored over a perturbed polygon, with ruling directions via
the seed maps. -/
structure Draws (w : Wire) (G : X 4 → Mat 4)
    (P : Polygon) (f : ℕ → Flex) (u : Seed) : Prop where
  event (i : ℕ) : i < w.n → (w.leg i).event G = P.x i
  out_dir (i : ℕ) : i < w.n →
    momDir ((w.leg i).sweep G 1).2 = P.p i
  ruling (i : ℕ) : i < w.n →
    momDir ((w.leg i).ruling G) = f i (u i, u (i+1))

end Wire

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
