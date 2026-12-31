module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectInput

/-!
# Output of optical selection

In the selection theorem the returned scenario is a family at the actual scale of the construction, equipped
with thresholds `B < C` on each segment. At B the edge loses uniqueness
of first arrivals (meaning: for `B < b < C` we will have some
infinity generator having multiple winning rays; at the threshold
itself there is still uniqueness). At C the edge
last touches the auxiliary horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Topology Kerr

/-- The edge point realizes some first arrival. -/
def Winning (d : Backdrop) (f : V 3 → ℝ) (n : V 3) : Prop :=
  ∃ r, d.cyl.Winner (d.cyl.cap f) r ∧ r.src = edgePt f n

/-- Phase conditions for an individual parameter pair. `b` is amplitude,
`B` and `C` are thresholds, `m` is the contact angle on this segment. -/
structure Regime (d : Backdrop) (f : V 3 → ℝ) (b B C : ℝ) (m : V 3) : Prop where
  edge : d.cyl.Edge 6 f
  radius : ∀ n, rad n = 1 → 0.49 < f n
  escape : b < C → ∃ n, rad n = 1 ∧ f n < d.h (0, n)
  full : b < C → d.cyl.Full (d.cyl.cap f)
  single : b ≤ B → d.cyl.Single (d.cyl.cap f)
  win : b ≤ B → ∀ n, rad n = 1 → Winning d f n
  outside : b ≤ B → ∀ n, rad n = 1 → f n < d.h (0, n)
  gap : B < b → b < C → d.cyl.Gap (d.cyl.cap f)
  touch : b = C → f m = d.h (0, m)
  strict : C ≤ b → ∀ n, rad n = 1 → (C < b ∨ n ≠ m) → d.h (0, n) < f n

structure Scenario where
  d : ℝ × V 3 → Backdrop
  B : V 3 → ℝ
  C : V 3 → ℝ
  birth : V 3 → V 3
  contact : V 3 → V 3

/-- The addresses vary bi-Lipschitzly, with open image in the sphere. -/
structure Steering (D : Set (V 2)) (a : V 2 → V 3) : Prop where
  unit : ∀ y ∈ D, rad (a y) = 1
  bounds : ∃ L > 0, ∀ y ∈ D, ∀ y' ∈ D,
    dist (a y) (a y') ≤ L * dist y y' ∧ dist y y' ≤ L * dist (a y) (a y')
  openMap : ∀ y ∈ D, map a (𝓝 y) = 𝓝[{n | rad n = 1}] (a y)

/-- Varying in a three-dimensional parameter disk we get:

* steering of addresses on the horizontal two-plane;
* steering on a two-disk in which the contact threshold remains fixed.

We ask the latter as a germ of a C¹ graph, so in each case we control a
nontrivial open disk of addresses.
-/
structure Helmed (D : Set (V 3)) (C : V 3 → ℝ) (a : V 3 → V 3) : Prop where
  horizontal : Steering {y | tx 0 y ∈ D} (a ∘ tx 0)
  level : ∃ r > 0, ∃ g : V 2 → ℝ, g 0 = 0 ∧ ContDiffOn ℝ 1 g (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball 0 r, tx (g y) y ∈ D ∧ C (tx (g y) y) = C 0) ∧
    Steering (Metric.ball 0 r) (fun y => a (tx (g y) y))

/-- Graph on an individual edge. -/
abbrev Run.edge (R : Run) (w : ℝ × V 3) (n : V 3) := R.f (w, n)

namespace Scenario

variable (s : Scenario) (R : Run) (l : ℝ) (D : Set (V 3))

def address (y : V 3) : V 3 :=
  R.A ((s.C y, y), s.contact y)

def birthAddress (y : V 3) : V 3 :=
  R.A ((s.B y, y), s.birth y)

/-- Conditions on a segment apart from applicability of the exterior estimates. -/
structure Segment (y : V 3) : Prop where
  left : l < s.B y
  between : s.B y < s.C y
  right : s.C y < 1
  birth : rad (s.birth y) = 1
  contact : rad (s.contact y) = 1
  phase : ∀ b ∈ Ioo l 1,
    Regime (s.d (b, y)) (R.edge (b, y)) b (s.B y) (s.C y) (s.contact y)
  cyl : ∀ b ∈ Ioo l 1, Cyl.Tends 6 100 (𝓝 b) (fun a => (s.d (a, y)).cyl)
    (s.d (b, y)).cyl
  edge : ∀ b ∈ Ioo l 1, Cyl.EdgeTends 6 (𝓝 b) (fun a => (s.d (a, y)).cyl)
    (s.d (b, y)).cyl (fun a => R.edge (a, y)) (R.edge (b, y))
  stable_win : ∀ n, rad n = 1 → n ≠ s.birth y →
    ∀ᶠ bn in 𝓝 (s.B y, n), rad bn.2 = 1 →
      Winning (s.d (bn.1, y)) (R.edge (bn.1, y)) bn.2
  stable_outside : ∀ᶠ b in 𝓝 (s.B y), ∀ n, rad n = 1 →
    R.edge (b, y) n < (s.d (b, y)).h (0, n)
  bounds : ∃ L > 0, ∀ b ∈ Ico (s.C y) 1, ∀ n, rad n = 1 →
    let gap := R.edge (b, y) n - (s.d (b, y)).h (0, n)
    let r := b - s.C y + dist (R.A ((b, y), n)) (s.address R y) ^ 2
    gap ≤ L * r ∧ r ≤ L * gap
  slope : ∃ m > 0, ∃ M > 0, ∀ b ∈ Ioo l 1, ∀ b' ∈ Ioo l 1, b ≤ b' → ∀ n, rad n = 1 →
    let gap := fun z => R.edge (z, y) n - (s.d (z, y)).h (0, n)
    gap b' - gap b ∈ Icc (m * (b' - b)) (M * (b' - b))
  addr_inv : ∀ b ∈ Ioo l 1, ∀ n, rad n = 1 → ∀ m, rad m = 1 →
    dist n m ≤ 2 * dist (R.A ((b, y), n)) (R.A ((b, y), m))

structure Valid : Prop where
  segment : ∀ y ∈ D, s.Segment R l y
  steering : Helmed D s.C (s.address R)
  address_cd : ∀ y ∈ D, ContDiffAt ℝ 1 (s.address R) y

/-- Outcome requested from selection in an exterior regime `good`:
matching of metrics on the slab about the seam, and thresholds with
control of birth and cloak addresses. -/
structure Tailored (good : Backdrop → Prop) (z z₂ : V 3) (r : ℝ) : Prop
    extends s.Valid R l D where
  late : ∀ w ∈ Ioo l 1 ×ˢ D, good (s.d w)
  agree : ∀ w ∈ Ioo l 1 ×ˢ D, ∀ q ∈ Cylinder, q 0 < 0.001 → (s.d w).g q = R.g w q
  early : ∀ y ∈ D, dist (s.birthAddress R y) z < r
  cloak : ∀ y ∈ D, dist (s.address R y) z₂ < r

end Scenario

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
