module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyArc

/-!
# Atlas for local operators

We need only a simple two-patch stereographic atlas in space. Both
patches straighten the equatorial wall. For spacetime we augment these
by intervals centered at arbitrary times. This file gives definitions
for local coordinates and extraction of the pullback of a section to
the unit torus (with a bump and half-density factor).
The bumps used with extraction/insertion should be supported on the
1/4-cube, so there is no wrapping ambiguity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Matrix

/-- Product distance modulo the period. -/
def cdist [Period] (p q : ESU) : ℝ :=
  max (arc p.1 q.1) (dist p.2 q.2)

/-- Index of one of the two spatial patches. -/
structure SPatch where
  plus : Bool

/-- Index of a spacetime patch. -/
structure Patch where
  sp : SPatch
  t : ℝ

namespace SPatch

/-- Exchange the last two coordinates to straighten the equator in the atlas. -/
def swap (p : S3) : S3 :=
  ⟨arr4 (p.1 0) (p.1 1) (p.1 3) (p.1 2), by
    simpa [dotProduct, Fin.sum_univ_four, add_assoc, add_comm, add_left_comm] using p.2⟩

variable (s : SPatch)

/-- Parametrization. Used primarily on the 1/4-cube. -/
def pt (x : V 3) : S3 :=
  swap ((sph.stereo s.plus).symm ((16 : ℝ) • x))

/-- Point belongs to the (unrestricted) patch. -/
def valid (p : S3) : Prop :=
  swap p ∈ (sph.stereo s.plus).source

/-- Inverse of `pt` on valid points. -/
def loc (p : S3) : V 3 :=
  (16 : ℝ)⁻¹ • sph.stereo s.plus (swap p)

/-- Density factor for L² pullback. -/
def half (_s : SPatch) (x : V 3) : ℝ :=
  Real.sqrt ((16 * sph.factor ((16 : ℝ) • x)) ^ 3)

/-- Coordinate covector to frame components. -/
def freq (x : V 3) : Mat 3 3 :=
  (jac S3 (flat 3) s.loc (s.pt x) * S3.frame (s.pt x))ᵀ

/-- Frame covector pulled back to patch coordinates. -/
def cot (x : V 3) : Mat 3 3 :=
  (S3.coframe (s.pt x) * jac (flat 3) S3 s.pt x)ᵀ

end SPatch

namespace Patch
variable (s : Patch)

/-- Parametrization, with unwrapped time. Used primarily on the 1/4-cube. -/
def pt (x : V 4) : ESU :=
  (s.t + 8 * x 0, s.sp.pt (space x))

def valid (p : ESU) : Prop :=
  s.sp.valid p.2

def loc (p : ESU) : V 4 :=
  vecT ((p.1 - s.t) / 8) (s.sp.loc p.2)

/-- Coordinates using a representative in the time cell centered at the patch. -/
def focus [Period] (p : ESU) : V 4 :=
  vecT (fold (p.1 - s.t) / 8) (s.sp.loc p.2)

def half (x : V 4) : ℝ :=
  Real.sqrt 8 * s.sp.half (space x)

def block (a : ℝ) (M : Mat 3 3) : Mat 4 4 :=
  Matrix.of (vecT (vecT a 0) (fun i => vecT 0 (M i)))

/-- Coordinate covector to frame components. Under the spacetime
frequency convention, the result encodes (−τ, ξ). -/
def freq (x : V 4) : Mat 4 4 :=
  block 8⁻¹ (s.sp.freq (space x))

/-- Frame covector pulled back to patch coordinates. -/
def cot (x : V 4) : Mat 4 4 :=
  block 8 (s.sp.cot (space x))

end Patch

/-- Wrap a point into a unit coordinate cube. -/
def intoCube {n : ℕ} (x : V n) : V n :=
  fun i => toIcoMod zero_lt_one (-(1/2)) (x i)

namespace SPatch
variable {E I : Type} (s : SPatch) (b : V 3 → ℝ)

/-- Physical half-density extraction with bump, periodized on the unit torus. -/
def pullFn [SMul ℝ E] (f : S3 → E) (x : V 3) : E :=
  let y := intoCube x
  (b y * s.half y) • f (s.pt y)

/-- Physical insertion of a local section with bump, adjoint for L². -/
def pushFn [Zero E] [SMul ℝ E] (g : V 3 → E) (p : S3) : E := by
  classical
  exact if s.valid p then
    let y := s.loc p
    (b y / s.half y) • g y
  else 0

/-- Bump on the original space. -/
def weight (p : S3) : ℝ := by
  classical
  exact if s.valid p then b (s.loc p) else 0

/-- Pull back with bump (typically supported in the 1/4 cube of the chart). -/
def pull : MatOp (S3.Freq × I) (Λ 3 × I) :=
  ⟨fun j i => analyze (s.pullFn b (S3.psi i.1)) j.1 * unit i.2 j.2⟩

end SPatch

namespace Patch
variable {E I : Type} [Period] (s : Patch) (b : V 4 → ℝ)

/-- Physical half-density extraction with bump, periodized on the unit torus. -/
def pullFn [SMul ℝ E] (f : ESU → E) (x : V 4) : E :=
  let y := intoCube x
  (b y * s.half y) • f (s.pt y)

/-- Physical insertion of a local section with bump, adjoint for L². -/
def pushFn [Zero E] [SMul ℝ E] (g : V 4 → E) (p : ESU) : E := by
  classical
  exact if s.valid p then
    let y := s.focus p
    (b y / s.half y) • g y
  else 0

/-- Bump on the original space. -/
def weight (p : ESU) : ℝ := by
  classical
  exact if s.valid p then b (s.focus p) else 0

/-- Pull back with bump (typically supported in the 1/4 cube of the chart). -/
def pull : MatOp (CIdx × I) (Λ 4 × I) :=
  ⟨fun j i => analyze (s.pullFn b (cmode i.1)) j.1 * unit i.2 j.2⟩

end Patch

/-! ## Canonical partitions of unity -/

/-- Spatial mesh bump. Its support lies in the 1/8 cube; its pull to S³
by either patch depends only on ambient coordinate #2. These two
functions form a square partition of unity. -/
def spMesh (x : V 3) : ℝ :=
  Real.sin (Real.pi / 2 *
    Real.smoothTransition (2 * (sph.factor ((16 : ℝ) • x) - 1) + 1 / 2))

/-- Patch in the spatial mesh; both Boolean choices are used. -/
def spChart (b : Bool) : SPatch :=
  ⟨b⟩

/-- Space-time mesh bump. With `meshChart`, again a square partition. -/
def mesh [Period] (x : V 4) : ℝ :=
  spMesh (space x) * gridBump (8 * x 0 / paneStep)

def meshChart [Period] (i : Pane × Bool) : Patch :=
  ⟨spChart i.2, mark i.1⟩

/-- Auxiliary cutoff, 1 on a neighborhood of the mesh bump support. -/
def meshCap {n : ℕ} (x : V n) : ℝ :=
  ∏ i, Real.smoothTransition (2 - 32 * x i ^ 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
