module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Config
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVMixedTrial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery.Retraction
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Four-wave testing of periodic defects

A single stencil suffices. Each chord of this shape in an eligible
direction yields *diagonal* fourth-variation tests with replication
count `m`. Specifically, if the phase reading on the center has
coefficients y, and stress reading on the dual columns is z, then
we can generate either of the following:

* linear response `v ↦ ⟨y, v⟩ z`;
* quadratic response `v ↦ ⟨y, v⟩² z` with zero linear response.

Generation is in the sense of `Trial.Wins`: signed tests, up to
rescaling and arbitrarily small error, on retracted families.
Both types have negligible cost to an additional scalar marking.
We ask enough regularity depending on low probe level `n`, center
dimension `d`, and replication count but not on the station or
period. The tests need not preserve a high regularity level.

This is the input to the partition-rank and surgery argument. In
the application we work at an identity return packet, but this
interface is more general: we need a durable finite border, while nonvanishing
or richness of actual readings is handled by other constructions.
-/

set_option autoImplicit false
noncomputable section

@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Cyl Filter SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.East Stabilization.Branching.Cal
open SmoothBranching.Stab.Pigment
open scoped Matrix.Norms.Elementwise Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {d : ℕ}

/-!
## Periodic defect as a smooth measurement

For Mc, compose the two trimmed defects with encoding and re-gauging.
The specialized assembly used later has higher regularity and
paired geometry; this file gives the basic regularity interface,
including fixed levels where the outputs can be measured.
-/

namespace Trim

def defect (t : Trim d) (c : Spec) (P : ℝ) (g : Fabric) : V d →L[ℝ] V d :=
  t.D1 c.γ P (c.cell P (geP g))

def quadratic (t : Trim d) (c : Spec) (P : ℝ) (g : Fabric) : V d →L[ℝ] V d →L[ℝ] V d :=
  t.D2 c.γ P (c.cell P (geP g))

end Trim

namespace Trial

/-- Low regularity for measuring response. -/
def minLevel : ℕ := 700000

structure Responds (p n : ℕ) (c : Spec) (g : Fabric) (t : Trim d) : Prop where
  defect : Gauge.SmoothNear (Cyc.gauge p n) .ofNorm 5 (t.defect c (shift p)) g
  quadratic : Gauge.SmoothNear (Cyc.gauge p n) .ofNorm 5 (t.quadratic c (shift p)) g
  symm : ∀ᶠ g' in (Cyc.gauge p n).around g, ∀ x y,
    t.quadratic c (shift p) g' x y = t.quadratic c (shift p) g' y x

/-! ## High supply at the reference station -/

/-- Geometry, regularity and border on the expanding side. -/
structure Testbed [SiteCore] (φ : Farm) (a : Shell) (c : Spec) (t : Trim d)
    (o : Shop) : Prop where
  header : ∃ r, Header φ r a
  cd : IsCd (7 * φ.θ.S / 10 : ℕ) a.g
  sound : c.Sound a.P
  clear : c.Clear a.P (geP a.g)
  stable : Stable φ.θ c.γ a.P 600000 (c.setup a.P (geP a.g)) (c.u a.P (geP a.g))
  backed {k : ℕ} : 600000 ≤ k → k ≤ 7 * φ.θ.S / 10 →
    t.Backed c.γ a.P (c.cell a.P (geP a.g)) k o

/-- Markings that are smooth and read within the shrinking-side sheet. -/
structure Mark (n : ℕ) (a : Shell) (mark : Fabric → ℝ) : Prop where
  smooth : ContDiffAt ℝ 5 (fun g => mark (Cyc.val g)) (Cyc.lift a.p n a.g)
  privateRead : ∀ᶠ g in (Cyc.gauge a.p n).around a.g,
    (∀ z, a.sheet.gap z ≤ 0 → g =ᶠ[𝓝 (ofI z)] a.g) → mark g = mark a.g

def AtLevel [SiteCore] (s : Stencil) (d m n S : ℕ) : Prop :=
  ∀ ⦃φ : Farm⦄ ⦃a : Shell⦄ ⦃c : Spec⦄ ⦃t : Trim d⦄ ⦃o R F mark⦄ ⦃h : Chord⦄,
    let e := c.cell a.P (geP a.g)
    φ.θ.S = S →
    Testbed φ a c t o →
    Surgery.Retraction a.p n R F a.g →
    Mark n a mark →
    Ex.Eligible φ a e.u s h →
    Wins m (Cyc.gauge a.p (Surgery.input n)) a.g (mark ∘ R)
      (fun g v => t.defect c a.P (R g) v)
      (fun g v => t.quadratic c a.P (R g) v v)
      (dotProduct (Ex.Y e.u (fun i => t.Y c.γ a.P e (Pi.single i 1)) h))
      (Ex.Z e.u (fun i => t.Z c.γ a.P e o (Pi.single i 1)) h)

class API [SiteCore] : Prop where
  responds {d p n : ℕ} {θ : Turf} {c : Spec} {g : Fabric} {t : Trim d}
      (hn : minLevel ≤ n)
      (mem : (Cyc.gauge p n).mem g)
      (sound : c.Sound (shift p))
      (base : Base θ c.γ (shift p) 600000
        (c.setup (shift p) (geP g)) (c.u (shift p) (geP g)))
      (primed : t.Primed c.γ (shift p) (c.cell (shift p) (geP g)) 600000) :
      Responds p n c g t

  test : ∃ s : Stencil, ∀ d m n, 0 < m → minLevel ≤ n →
    ∀ᶠ S in atTop, AtLevel s d m n S

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
