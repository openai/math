module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery.Retraction
public import OAI.MathematicalPhysics.VacuumCollapse.IVPoleIllumination
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Config
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Between lasers: higher-order pole surgery

Input: an illuminated dossier from the reverse laser. The disk
carries some additional marks which must be held exact and which
are jointly submersive on physical vacuum tangents.

Output: a successful dossier point and a fixed expanding-side marker
configuration. Arbitrarily nearby we have

* the original marks hit,
* the expanding center semisimple at identity,
* its quadratic response armed, and
* full rank for the marks *and center matrix jointly* on physical
  vacuum tangents.

`lo` is a low level where one has smooth (five times continuously
differentiable) mark readings. It must be fixed before taking
the absolute regularity parameter `S` sufficiently large.
`d` is the (large) center dimension. `k` is an auxiliary width
for arming.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open SmoothBranching.Render SmoothBranching.Cyl Filter Set
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {A M : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

/-!
## Mark readings

In the high-order control surgery we continue to hold certain
finite-dimensional marks fixed. Submersion hypotheses and conclusions
are expressed on physical vacuum tangents.
-/

/-- Full rank on vacuum tangents, also allowing variation in
auxiliary parameters. -/
def Spans (p n : ℕ) (f : Tensor → A → M) (g : Tensor) (a : A) : Prop :=
  ∀ y : M, ∃ h u, CapTangent 2 p n g h ∧
    HasDerivAt (fun t : ℝ => f (g + t • h) (a + t • u)) y 0

theorem Spans.of_le {p n n' : ℕ} {f : Tensor → A → M} {g : Tensor} {a : A}
    (hs : Spans p n f g a) (hn : n' ≤ n) : Spans p n' f g a := by
  intro y
  obtain ⟨h, u, ht, hd⟩ := hs y
  exact ⟨h, u, ht.of_le hn, hd⟩

/-- The marks are smoothly defined (already on low regularity inputs),
hit the target, and have full rank on tangents. -/
structure Marked (p lo hi : ℕ) (f : Tensor → A → M) (g : Tensor) (a : A) : Prop where
  smooth : ContDiffAt ℝ 5 (fun z => f z.1.val z.2) (Cyc.lift p lo g, a)
  exact_marks : f g a = 0
  rank : Spans p (input hi) f g a

/-! ## Conclusion -/

open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab

/-- Regularity at the output of surgery. -/
def high (S : ℕ) : ℕ := 96 * S / 100

variable [SiteCore] {d : ℕ}

/-- Input conditions at one station of the disk. -/
structure Prepared (φ : Farm) (lo : ℕ) (f : Tensor → A → M)
    (s : Shell) (a : A) : Prop where
  heart : Heart φ 0.196 s
  reg : Render.Reg 2 s.p s.g
  damped : Damping.Damped (input (high φ.θ.S)) s.g
  marked : Marked s.p lo (high φ.θ.S) f s.g a
  privacy : ∀ᶠ g in (Cyc.gauge s.p lo).around s.g,
    (∀ z, s.sheet.gap z ≤ 0 → g =ᶠ[𝓝 (ofI z)] s.g) →
    f g a = f s.g a

/-- Desired output station. -/
structure Active (φ : Farm) (k : ℕ) (c : East.Config d)
    (f : Tensor → A → M) (p : ℕ) (g : Tensor) (a : A) : Prop where
  reg : Render.Reg 2 p g
  cd : IsCd (high φ.θ.S) g
  live : c.Live φ.θ (shift p) (geP g)
  mat : c.mat (shift p) (geP g) = 1
  armed : Armed k ((c.cell (shift p) (geP g)).square c.γ (shift p) c.β c.R)
  exact_marks : f g a = 0
  rank : Spans p (high φ.θ.S) (fun v u => (f v u, c.mat (shift p) (geP v))) g a

/-- A point around which surgery has produced activated vacua. -/
structure Launch (φ : Farm) (k : ℕ) (c : East.Config d)
    (f : Tensor → A → M) (s : Shell) (a : A) : Prop where
  inside (z) : z ∈ c.prototype.locus → s.rev.sheet.gap (revT z) < 0
  live : c.Live φ.θ s.P (geP s.g)
  near : ∃ᶠ z in (Cyc.gauge s.p (high φ.θ.S)).around s.g ×ˢ 𝓝 a,
    Active φ k c f s.p z.1 z.2

/-- High enough threshold for surgery. -/
def Enabled (k d markDim lo S : ℕ) : Prop :=
  ∀ ⦃A M : Type⦄ [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    ⦃φ : Farm⦄ ⦃D : Pole.Dossier d⦄ ⦃f : Tensor → A → M⦄ ⦃a : Pole.Mat d → A⦄,
    φ.θ.S = S →
    Module.finrank ℝ M = markDim →
    D.Valid φ.θ → D.Lit φ → ContinuousOn a Pole.disk →
    (∀ x ∈ Pole.disk, Prepared φ lo f (D.shell x).rev (a x)) →
    ∃ x ∈ Pole.disk, D.G (D.g x) = 0 ∧
      ∃ c : East.Config d, Launch φ k c f (D.shell x).rev (a x)

class API : Prop where
  threshold (k d markDim lo : ℕ)
      (hd : Fintype.card (pairs k) ^ 2 ≤ d) (hl : coreLevel ≤ lo) :
      ∀ᶠ S in atTop, Enabled k d markDim lo S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Surgery
