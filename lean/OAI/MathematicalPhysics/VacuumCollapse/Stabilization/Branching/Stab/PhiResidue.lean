module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiMessage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# High-order residual and cusp estimates

See Hc4, Hf2, Hf4.3. These estimates are used for genuine linear evolutions (Hf), solver
estimates, and stability (including tape verification). In particular the
good regularity in the linearized residual uses a high estimate for the
remainder of the *base* field.

We use the I-chamber shop's force gauge to require continuity and
spatial regularity; here the support condition in this gauge is vacuous.
Level `j+1` for this gauge means forcing has spatial order `j`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "Field" => Ground (Ten ℝ)

def Take.pass [Cusp.Engine] {θ : Turf} (τ : Take θ) : (ℤ → Page) →ₗ[ℝ] Field :=
  τ.tip.play τ.cut τ.P

namespace Phi

def roof (θ : Turf) : ℝ := θ.S + 100000 * θ.B

/-- Cusp size level with loss for box dimension and tape growth. -/
def reach (θ : Turf) (η : ℝ) (d : ℕ) : ℝ :=
  θ.S - 20 - d - η * θ.S

/-- Condition on a tape. `r` is an arbitrary scale in these bounds. -/
structure PassTape {θ : Turf} (b : Budget) (B : Hy Box) (τ : HC (Take θ))
    (η : ℝ) (r : Hy ℝ) (pages : HC (ℤ → Page)) : Prop where
  range : η ∈ Icc (0 : ℝ) (100000 * θ.B / θ.S)
  bound : ∃ P R : ℝ, Ev (B.At (τ.P = P)) ∧ 0 < R ∧
    pages ≲g[b, (Cusp.tape θ P η R).box B] r

/-- Linear variation inputs for estimating the residual. Slots solve
the slot variation but no wave equation is required. -/
structure PassSong [Cusp.Engine] {θ : Turf} (b : Budget) (B : Hy Box)
    (T : Set ℝ) (τ : HC (Take θ)) (η : ℝ) (r : Hy ℝ) (s : HC (Song θ)) : Prop where
  tape : PassTape b B τ η r s.tape
  smooth : Ev (B.At (s.tip.Class (Cusp.buffer θ) T ∧ s.u.Per T ∧ s.tip.QClass 2 T))
  slots : s.slots ≲g[b, (Gauge.ofNorm.cube 2 T).box B] r
  rates : s.rates ≲g[b, Gauge.ofNorm.box B] r
  low : s.u ≲g[b, (Low θ θ.xlo T).box B] r
  law : Ev (B.At (τ.tip.DLaw s.tip T))

/-- Size and regularity of the cusp or its variation on a slab. -/
structure Shine (θ : Turf) (b : Budget) (B : Hy Box)
    (T : Set ℝ) (η : ℝ) (r : Hy ℝ) (u : HC Field) : Prop where
  regular : Ev (B.At (u.Class 2 T ∧ u.Per T ∧ Ha.shopI.FitsOn T u))
  level (d : ℕ) : Ev (B.dim ≤ d) →
    u ≲g[b, (Ground.Wave (reach θ η d) T).box B] r

/-- Observe on a fixed slab. Also allow global observations when
working without tape growth. -/
inductive Observe : Set ℝ → ℝ → Prop
  | slab {a z η : ℝ} (h : a < z) : Observe (Icc a z) η
  | univ : Observe Set.univ 0

end Phi

open Phi

class StackAPI [Cusp.Engine] : Prop where
  pulse {θ : Turf} {p : Props} {τ : Take θ} :
    Trial p τ → PulseBoard .base (Box.unit ∅) p (θ.pct 90) τ
  variant {θ : Turf} {p : Props} {τ : Take θ} {σ : Hy (Take θ)} :
    Original p τ → Variant p τ σ → PulseBoard .base (Box.unit ∅) p (θ.pct 90) σ
  stack {θ : Turf} {p : Props} {τ : Take θ} :
    Trial p τ → τ.Basic → Stack .base (Box.unit ∅) p τ
  build {θ : Turf} {B : Hy Box} {p : Props}
    {τ : Take θ} {σ : HC (Take θ)} {C R : ℝ} :
    Trial p τ → τ.Basic → Ev (B.dim ≤ θ.B) → 0 < R →
    (∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Neighbor τ (vertex s σ)) →
    Ev (B.At (CheckB p σ C)) →
    Ev (∃ h j : ℝ, B.At (σ.k = h ∨ σ.k = j)) →
    σ.k⁻¹ ≲g[Gauge.ofNorm.box B] 1 →
    σ.setup.wires ≲g[(Ha.Setup.iso (2 * θ.S)).box B] 1 →
    σ.u ≲g[(Low θ θ.xlo univ).box B] 1 →
    σ.slots ≲g[(Gauge.ofNorm.cube 2 univ).box B] 1 →
    σ.rates ≲g[Gauge.ofNorm.box B] 1 →
    σ.tape ≲g[(Page.ink (θ.S ^ 4) R).box B] 1 →
    Stack .base B p σ
  vertex {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {s : Hy (Finset ℕ)} :
    Stack b B p τ → Ev (s ⊆ B.axes) → Stack b (Box.unit ∅) p (vertex s τ)

class ResidueAPI [Cusp.Engine] : Prop where
  norm {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} :
    Cloth b B p (2 * θ.S) τ →
    (τ.mach p).op τ.u - τ.cF p ≲g[b, (Ha.shopI.force (roof θ + 1) univ).box B] 1
  cusp {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {T : Set ℝ} {pages : HC (ℤ → Page)} {η : ℝ} {r : Hy ℝ} :
    Cloth b B p (2 * θ.S) τ → Observe T η → Seat b B T τ →
    PassTape b B τ η r pages →
    Shine θ b B T η r (τ.pass pages) ∧
    (τ.mach p).op (τ.pass pages) ≲g[b, (Ha.shopI.force (roof θ + 1) T).box B] r
  dshine {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {T : Set ℝ} {s : HC (Song θ)} {η : ℝ} {r : Hy ℝ} :
    Stack b B p τ → Observe T η →
    PassSong b B T τ η r s →
    Shine θ b B T η r (τ.dcusp s)
  linear {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {T : Set ℝ} {feedback : Bool}
    {s : HC (Song θ)} {η : ℝ} {r : Hy ℝ} {j : ℝ} :
    Stack b B p τ → Observe T η →
    (feedback = true → Ev (B.At (Ha.Listens τ.setup.span T))) →
    PassSong b B T τ η r s →
    j ∈ Icc (θ.S : ℝ) (roof θ) →
    τ.rem ≲g[b, (Ground.Wave j univ).box B] 1 →
    (τ.mach p).op (τ.drem s) - τ.clinF p feedback s.u
      ≲g[b, (Ha.shopI.force (j - 3) T).box B] r

  stationary {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} :
    Stack b B p τ →
    Shine θ b B univ 0 1 τ.cusp ∧
    (τ.mach p).op τ.cusp ≲g[b, (Ha.shopI.force (roof θ + 1) univ).box B] 1
  light {θ : Turf} {b : Budget} {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {f : HC Field} :
    Stack b B p τ → Ev (B.dim ≤ 16) →
    Ev (B.At (∀ t, EqOn (τ.F t) (f t) Ha.ki)) →
    Ev (B.At (f.Per univ)) →
    f ≲g[b, (Ground.Iso θ.S univ).box B] 1 →
    τ.rem ≲g[b, (Ground.Wave θ.crown univ).box B] 1 →
    τ.image ≲g[b, (Take.brightness θ).box B] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
