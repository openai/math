module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Building the spacetime with wall from a lower region, core and upper region

The construction of ADm (especially ADm1.1), on three pieces. First we have the
greatest development at least up to a marked later slice; here we insert a star core
at a given scale. We are also supplied with an upper region (a kind of box), matching
the data on the folded cut, already carrying the continuation of the candidate
horizon by an optical level, and with the appropriate lift of smoothness. We glue
the three, producing a workspace with closed pre-side and optical strip as in the
asymptotically flat construction. The rest of ADm, including the actual identification
of the predictable region on that workspace, is separate.

* `IsLower`: greatest development, and matching of the core **input** on the later slice
* `IsUpper`: properties of the upper region, including matching to core **output**
* `Model`: workspace and marking, with main properties `Model.Correct`
* `Model.EmbedsLower`: past of the marked slice embeds, matching the I chart
* `Model.EmbedsUpper`: upper box embeds through the candidate horizon
* `API.build`: produces such a model

For matching we use physical data only — the two fundamental forms at interior
points. At the edge on the wall we also match markings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ADS.Star Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-! ## Lower piece -/

/-- Causal past of the later slice. -/
def past (L : Universe) (μ : V 3 → L.M) : Set L.M :=
  L.h.past L.U (μ '' disk)

/-- The slice is parametrized on the whole disk in core coordinates; wall cut the
graph of `b`, without specifying the sphere labeling. Physically we insert the core
at length scale `ℓ`, so the data of `L` on this disk agree with the core input
scaled by `ℓ`. -/
structure IsLower (c : Core) (ℓ : ℝ) (L : Universe) (μ : V 3 → L.M) (b : sph 2 → ℝ) : Prop where
  pos : 0 < ℓ
  lam : c.lam = -3 * ℓ ^ 2
  mg : L.MG
  cd : CdNear (flat 3) L.M ∞ μ disk
  maps : MapsTo μ disk L.U
  injOn : InjOn μ disk
  spacelike : ∀ z ∈ disk, (L.h.first (flat 3) μ z).PosDef
  after : MapsTo μ disk (L.h.chronFuture L.U L.initial)
  boundary : ∀ θ : sph 2, μ θ.val ∈ L.face
  mark : range (fun θ : sph 2 => L.mark (μ θ.val)) = {q : cyl | q.1 = b q.2}
  data : ∀ z ∈ interior disk, L.g.data μ z = (ℓ ^ 2 • c.d.h z, ℓ • c.d.k z)

/-! ## Upper piece -/

/-- A box `K` with two-sided margins for the spacetime fields.
The optical coordinate `u` near the top extends at least continuously
through the box. The separator continues as `u=0`; `δ` marks the top. -/
structure Upper where
  W : Wall (flat 4)
  U : Set (V 4)
  K : Set (V 4)
  u : V 4 → ℝ
  δ : ℝ

/-- Negative metric gradient. -/
def Upper.ray (A : Upper) (p : V 4) : V 4 :=
  -((A.W.h.mat p)⁻¹ *ᵥ jac (flat 4) line A.u p 0)

/-- Properties of an upper box to match to the core's folded output.

Time is the zeroth coordinate, spatial disk `disk`. Bottom at time zero on the
shell running from a small depth past the section, out to the wall. On the wall
we keep track of the marking between bottom `b` and deadline `d`. Wall is the usual
boundary of that tube (`Wall.Good` and relative openness). Optical property is
asked as a germ through the wall.

Lift is tested in the box itself: it suffices for all feet, in the past in the
box, to be either at the wall or over points of smooth folded data. -/
structure IsUpper (r : ℕ) (c : Core) (ℓ : ℝ) (b : sph 2 → ℝ) (A : Upper) (d : sph 2 → ℝ) :
    Prop where
  pos : 0 < A.δ
  good : A.W.Good ((r : ℕ∞ω) + 1) A.U
  relOpen : RelOpen A.U tube
  compact : IsCompact A.K
  sub : A.K ⊆ A.U
  temporal : A.W.h.TemporalOn (fun p : V 4 => p 0) A.K
  time : ∀ p ∈ A.K, A.W.h.time p (tx 1 0)
  local_mem : ∀ p ∈ A.K, ∀ᶠ q in 𝓝 p, q ∈ A.K ↔ q ∈ tube ∧ 0 ≤ q 0 ∧ A.u q ≤ A.δ
  cont : ∀ p ∈ A.K, ContinuousAt A.u p
  optical : ∀ p ∈ A.K, -A.δ < A.u p →
    CdAt (flat 4) line 2 A.u p ∧ ∀ᶠ q in 𝓝 p, A.W.h.causal q (A.ray q) ∧
      A.ray q ≠ 0 ∧ bil (A.W.h.mat q) (A.ray q) (A.ray q) = 0
  transverse : ∀ p ∈ A.W.face A.K, -A.δ < A.u p →
    (jac (flat 4) line A.W.Ω p *ᵥ A.ray p) 0 < 0
  bottom : ∀ z : V 3, tx 0 z ∈ A.K ↔ z ∈ disk ∧ c.sec z - rad z ≤ A.δ
  label : ∀ z : V 3, tx 0 z ∈ A.K →
    max (-A.δ) (A.u (tx 0 z)) = max (-A.δ) (c.sec z - rad z)
  data : ∀ z ∈ interior disk, c.sec z - rad z < A.δ →
    A.W.g.data (tx 0) z = (ℓ ^ 2 • c.fold.h z, ℓ • c.fold.k z)
  lift : ∀ y ∈ A.K, A.u y < A.δ →
    (∀ z ∈ interior disk, A.W.h.Causal A.K (tx 0 z) y →
      ∀ᶠ z' in 𝓝 z, ContDiffAt ℝ ∞ c.fold z') →
    ∃ U, U ⊆ A.U ∧ A.W.Good ∞ U ∧ y ∈ U
  dom_subset : A.W.dom A.K ⊆ {q : cyl | b q.2 ≤ q.1}
  dom_pre : A.W.dom {x ∈ A.K | A.u x < 0} = {q : cyl | q.1 ∈ Ico (b q.2) (d q.2)}
  dom_end : A.W.dom {x ∈ A.K | A.u x = 0} = {q : cyl | q.1 = d q.2}

/-! ## Result -/

/-- A workspace in core units. The `Sky` is only an auxiliary record shared
with the ordinary passage construction; in particular our wall needn't be its
parametrized image. -/
structure Model where
  w : World.Workspace
  F : Sky w.N
  s : World.Strip w.N
  mark : w.N → cyl

namespace Model
variable (M : Model)

/-- The wall in original units. -/
def wall (ℓ : ℝ) : Wall M.w.N :=
  ⟨M.w.h, fun x => M.F.Ω x / ℓ, M.mark⟩

/-- Candidate pre side (including corresponding part of the wall). -/
abbrev B (c : Core) := M.w.preA c.h M.s

/-- Candidate horizon. -/
abbrev C (c : Core) := M.w.cylinder c.h M.s

/-- Geometric properties. Besides the common shape configuration,
we record properties specific to the marking and wall, and regularity through it:
smooth on the pre side and through the regular part of the candidate horizon
(even at the wall), with finite-order control through the entire wall. -/
structure Correct (r : ℕ) (c : Core) (ℓ : ℝ) (d : sph 2 → ℝ) : Prop extends
    M.w.ShapeA r c.gi c.ge c.repaired c.h M.F M.s where
  pos : 0 < ℓ
  wall_good : (M.wall ℓ).Good ((r : ℕ∞ω) + 1) M.w.D
  smooth_part : ∃ U, (M.wall ℓ).Good ∞ U ∧ U ⊆ M.w.D ∧ M.B c ⊆ U ∧
    ∀ p ∈ Cylinder.domain, p.2 ≠ (M.C c).star → (M.C c).e p ∈ U
  phys : M.w.P = interior M.w.D
  scale : (M.wall ℓ).g = M.w.g.scale (ℓ ^ 2)
  sw : ∀ x ∈ M.w.I ∩ M.w.E, M.w.ec ∘ M.w.ic.symm =ᶠ[𝓝 (M.w.ic x)] World.switch
  no_reverse : ∀ γ, ¬ M.w.h.reverse.Ray M.w.Upper γ
  end_regular : ∀ θ, CdAt cyl M.w.N r (M.C c).e (1, θ)
  end_smooth : ∀ θ : sph 2, θ ≠ (M.C c).star →
    ∀ᶠ q in 𝓝 ((1 : ℝ), θ), CdAt cyl M.w.N ∞ (M.C c).e q
  end_mark : range (fun θ => M.mark ((M.C c).e (1, θ))) = {q : cyl | q.1 = d q.2}

/-- Embeds the lower piece. The embedding exists as a germ along the closed past
of the marked slice; that past itself maps exactly to the past piece of the
workspace. We also record the pre-side marking for combining with this. -/
structure EmbedsLower (c : Core) (ℓ : ℝ) (L : Universe) (μ : V 3 → L.M)
    (b d : sph 2 → ℝ) (e : L.M → M.w.N) : Prop where
  emb : ∃ U, L.W.Good ∞ U ∧ U ⊆ L.U ∧ past L μ ⊆ U ∧
    L.W.Emb (M.wall ℓ) ∞ U (M.B c) e
  image : e '' past L μ = M.w.Past
  slice : (e ∘ μ) '' disk = range M.w.σ
  chart : ∀ z ∈ World.disk, e (μ z) = M.w.ic.symm (tx 0 z)
  dom : (M.wall ℓ).dom (M.B c) = (M.wall ℓ).dom M.w.Past ∪
    {q : cyl | q.1 ∈ Ico (b q.2) (d q.2)}

/-- Embeds the upper piece through level zero; for identifying wall stress. -/
def EmbedsUpper (r : ℕ) (ℓ : ℝ) (A : Upper) : Prop :=
  ∃ U e, A.W.Good ((r : ℕ∞ω) + 1) U ∧ U ⊆ A.U ∧ {x ∈ A.K | A.u x ≤ 0} ⊆ U ∧
    A.W.Emb (M.wall ℓ) ((r : ℕ∞ω) + 1) U M.w.D e

end Model

/-- Gluing theorem. `R` is precision of the core, `r` desired precision in this step. -/
class API [CoreKit] : Prop where
  build {R r : ℕ} (hr : 30 ≤ r) (hR : r ≤ R)
      {c : Core} (hc : good R c)
      {ℓ : ℝ} {L : Universe} {μ : V 3 → L.M} {b d : sph 2 → ℝ} {A : Upper}
      (lower : IsLower c ℓ L μ b)
      (upper : IsUpper r c ℓ b A d)
      (mark : ∀ θ : sph 2, L.mark (μ θ.val) = A.W.mark (tx 0 θ.val)) :
    ∃ (M : Model) (e : L.M → M.w.N), M.Correct r c ℓ d ∧ M.EmbedsLower c ℓ L μ b d e ∧
      M.EmbedsUpper r ℓ A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build
