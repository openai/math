module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec

/-!
# Optical gauges at Scri

Reference construction for passing from a quiet future leg to the wide
development (cf. optical constructions in Iq and CLK).

We use the host's extended compactification, including the **unfolded**
static knot to spatial infinity. Near Scri we construct a full strip in
the far double-null gauge; this includes a choice of outgoing label with
fixed values near the static seam and at the other end through a marked
band. It also produces gating functions for joining to this strip, and
a reference satisfying quantitative conditions of the far stability
theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology Host

/-- Far collar gauge of the host. -/
structure Chart where
  /-- Upper gate limit. -/
  G₀ : ℝ
  /-- Posted height in the host. -/
  Y : V 4 → ℝ
  /-- Map to DN coordinates near Scri. -/
  Δ : OpenPartialHomeomorph (V 4) (V 4)
  /-- Conformal multiplier from DN to original gauge. -/
  w : V 4 → ℝ
  /-- Metric in DN gauge with defining function `Far.y`. -/
  href : V 4 → Mat 4 4

namespace Chart

variable (d : Chart) (v : Kite)

/-- Closed collar in host coordinates. -/
def collar : Set (V 4) := {p | p ∈ v.W ∧ d.Y p ≤ d.G₀}

/-- Image in DN coordinates. -/
def strip : Set (V 4) :=
  {X | sp X ≠ 0 ∧ X 0 ∈ Icc 0 d.G₀ ∧ Far.t X ≤ v.a / 2}

structure Ok (k : ℕ) : Prop where
  small : d.G₀ ∈ Ioo 0 1
  ref_far : Far.Ref k d.href d.G₀ (v.a / 2)
  tail : ∃ r : ℝ, ∀ X : V 4, r ≤ rad (sp X) → X 0 ∈ Icc 0 d.G₀ →
    d.href =ᶠ[𝓝 X] Static.h v.m
  -- Height function
  cd_Y {p} : p ∈ v.W → ContDiffAt ℝ k d.Y p
  nonneg {p} : p ∈ v.W → 0 ≤ d.Y p
  sign {p} : p ∈ v.W → Sign (d.Y p) (v.c.Ω p)
  chamber {p} : p ∈ v.L.U → ∀ᶠ q in 𝓝 p, d.Y q = 1
  inner {x} : tx 0 x ∈ v.K → rad x ≤ 0.9 * v.R → ∀ᶠ q in 𝓝 (tx 0 x), d.Y q = 1
  shelf {p} : p ∈ wedge v.m v.R →
    ∀ᶠ q in 𝓝 p, d.Y q = Static.B v.m v.R (sp q) - q 0
  temporal {p} : p ∈ d.collar v → 0 < d.Y p →
    (Cone.ofSlice (v.c.g p)).temporal (fun j => pd j (-d.Y) p)
  -- Coordinate correspondence
  source : d.collar v ⊆ d.Δ.source
  target : d.strip v ⊆ d.Δ.target
  maps : MapsTo d.Δ (d.collar v) (d.strip v)
  maps_symm : MapsTo d.Δ.symm (d.strip v) (d.collar v)
  cd {p} : p ∈ d.collar v → ContDiffAt ℝ k d.Δ p
  det {p} : p ∈ d.collar v → (jacmat d.Δ p).det ≠ 0
  cd_symm {X} : X ∈ d.strip v → ContDiffAt ℝ k d.Δ.symm X
  -- Label information
  height {p} : p ∈ d.collar v → ∀ᶠ q in 𝓝 p, d.Δ q 0 = d.Y q
  label {p} : p ∈ d.collar v → p ∈ v.K → v.h p ≤ v.a →
    ∀ᶠ q in 𝓝 p, Far.t (d.Δ q) = v.a / 2 - v.h q
  low {p} : p ∈ d.collar v → p ∈ v.K → v.a < v.h p →
    ∀ᶠ q in 𝓝 p, Far.t (d.Δ q) < -(v.a / 2)
  static {p} : p ∈ d.collar v → p ∈ wedge v.m v.R →
    ∀ᶠ q in 𝓝 p, d.Δ q = Static.bend v.m v.R q ∧ Far.t (d.Δ q) < -(v.a / 2)
  -- Conformal identification even through Scri
  cd_w {p} : p ∈ d.collar v → ContDiffAt ℝ k d.w p
  relates {p} : p ∈ d.collar v →
    ∀ᶠ q in 𝓝 p, 0 < d.w q ∧
      v.c.g q = (d.w q)^2 • Coord.pullback d.Δ d.href q ∧
      v.c.Ω q = d.w q * Far.y (d.Δ q)
  physical {p} : p ∈ d.collar v → 0 < d.Y p →
    v.c.physical =ᶠ[𝓝 p] Coord.pullback d.Δ (Far.phys d.href)

end Chart

class API : Prop where
  make {k : ℕ} : 6 ≤ k → ∀ {v : Kite}, v.Ok (k + 30) → ∃ d : Chart, d.Ok v k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics
