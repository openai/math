module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# How an AF box sits in the seed spacetime

A companion to the radiation statements (ADa2, ADc1, ADj1). The
news is calibrated in conformal boxes. Here is the geometric link to
the maximal development on which the bulk comparison is made:

* attach to the box the static wedge between bent bottom and horizontal,
  including the remainder of early Scri, in the **same chart**;
* the physical part embeds isometrically into the seed spacetime,
  with the horizontal identifying the initial data;
* for the quiet box it gives precisely the whole past half;
* approaching a conformal boundary point in this chart escapes compacta
  there. Thus Scri really can be attached.

This applies for each quiet or window-test box; there is no requirement
to identify attachments made using different boxes. We also include
nonemptiness of the test class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace BoxArc

open Set Filter Coord Quiet
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise

/-- The initial surface (horizontal), graphed in the box coordinates. -/
def base (b : Box) (x : V 3) := tx
  (if b.R ≤ rad x then Static.B 1 b.R x - Static.F 1 x else 0)
  x

/-- The static wedge between the horizontal and the bend (ending
at Scri if it comes first). -/
def wedge (b : Box) : Set (V 4) :=
  {p | b.R ≤ rad (sp p) ∧ base b (sp p) 0 ≤ p 0 ∧ p 0 ≤ 0 ∧
    0 ≤ (edge 1 b.R).Ω p}

/-- Box plus wedge. -/
def halo (b : Box) := b.K ∪ wedge b

/-- The physical part of the halo in a conformal chart c. -/
def patch (b : Box) (c : Cartan.Cap) : Set (V 4) :=
  halo b ∩ {p | 0 < c.Ω p}

/-- The physical spacetime in the seed's orientation. -/
def bulk (incoming : Bool) (c : Cartan.Cap) : Lor (flat 4) :=
  let g := Lor.ofSlice c.physical
  if incoming then g.reverse else g

/-- The box and wedge sit in a common conformal chart,
giving a development with physical region U in that chart. -/
structure Realization (s : AFSeed) (incoming : Bool) (b : Box)
    (c : Cartan.Cap) (U : Set (V 4)) : Prop where
  box {p} : p ∈ b.K →
    c.g =ᶠ[𝓝 p] b.c.g ∧ c.Ω =ᶠ[𝓝 p] b.c.Ω
  outer {p} : p ∈ wedge b →
    c.g =ᶠ[𝓝 p] (edge 1 b.R).g ∧ c.Ω =ᶠ[𝓝 p] (edge 1 b.R).Ω
  nonneg {p} : p ∈ halo b → 0 ≤ c.Ω p
  vac {p} : p ∈ halo b → ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  horizontal (x) : base b x ∈ patch b c
  includes : patch b c ⊆ U
  positive {p} : p ∈ U → 0 < c.Ω p
  /-- Full chart overlap through Scri (thus with a margin even at a test
  box top). The last inequality selects one cone at a vertex. -/
  overlap {p} : p ∈ halo b →
    ∀ᶠ q in 𝓝 p, q ∈ U ↔ 0 < c.Ω q ∧
      (incoming = true → p = b.v → 0 ≤ gradUp c.g c.Ω q 0)
  /-- Every point is approached. -/
  approached : halo b ⊆ closure U
  outflow {p} : p ∈ halo b → c.Ω p = 0 → (incoming = true → p ≠ b.v) →
    Outflow c c.Ω p
  dev : (bulk incoming c).Dev U (base b)
  data : (bulk incoming c).data (base b) = s.d

/-- Reach and escape in an embedding into another development.
Escaping compact sets at each Scri point (including at a vertex)
is the Hausdorff attachment criterion. -/
structure Embeds (incoming : Bool) (b : Box) (c : Cartan.Cap) (U : Set (V 4))
    {M : Mfd 4} (g : Lor M) (W : Set M) (σ : V 3 → M) (f : V 4 → M) : Prop where
  iso : (bulk incoming c).IsoEmb g ∞ U W f
  initial : f ∘ base b = σ
  escapes {p} : p ∈ halo b → ∀ᶠ q in 𝓝 p, q ∉ U →
    ∀ K, IsCompact K → K ⊆ W → ∀ᶠ x in 𝓝[U] q, f x ∉ K
  whole_past : incoming = true →
    f '' patch b c = g.past W (Set.range σ)

/-- The realization, including embedding with escape for any MG.
Incoming should be true for quiet, false for tests. -/
def Fits (s : AFSeed) (incoming : Bool) (b : Box) : Prop :=
  ∃ c U, Realization s incoming b c U ∧
    ∀ {M : Mfd 4} {g : Lor M} {W : Set M} {σ : V 3 → M},
      g.MG W σ → g.data σ = s.d → ∃ f, Embeds incoming b c U g W σ f

namespace Early

/-! ### The very early static metric -/

def u (p : V 4) : ℝ :=
  -Static.Raw.star 1 (Static.Raw.areal 1 (rad (sp p)))

def ang (p : V 4) := dir (sp p)

/-- Exact conformal Bondi form on the static wedge near Scri.
The metric formula itself exhibits the coordinate rank (by nondegeneracy).
Compare Zc6.1. Shear zero here: angular metric round, radial cross coefficient
one (in particular, no error terms). Calibration starts at the rim. -/
structure MetricInfo (b : Box) (c : Cartan.Cap) (s : V 4 → ℝ) : Prop where
  scale {p} : p ∈ wedge b → c.Ω p = 0 → s p = b.R⁻¹
  bondi {p} : p ∈ wedge b → c.Ω p = 0 →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s q ∧ ContDiffAt ℝ ∞ u q ∧
      ContDiffAt ℝ ∞ ang q ∧ rad (ang q) = 1 ∧
      (0 ≤ c.Ω q → ∀ v w : V 4,
        let ρ := s * c.Ω
        let du := fderiv ℝ u q
        let dz := fderiv ℝ ρ q
        let dθ := fderiv ℝ ang q
        s q ^ 2 * bil (c.g q) v w =
          -(ρ q ^ 2 * (1 - 2 * ρ q) * du v * du w) +
          du v * dz w + dz v * du w + dθ v ⬝ᵥ dθ w)
  labels : Set.BijOn (fun p => (u p, ang p)) (wedge b ∩ {p | c.Ω p = 0})
    (Iic b.early ×ˢ {x | rad x = 1})
  rim {x} : x ≠ 0 →
    let p := (b.rim x).1
    p ∈ wedge b ∧ c.Ω p = 0 ∧ u p = b.early ∧ ang p = dir x

end Early

end BoxArc
end

class ArcAPI : Prop where
  quiet {s : AFSeed} {b} : s.Static → s.Quiet b → BoxArc.Fits s true b
  window {s : AFSeed} {b} : s.Static → s.Test b → BoxArc.Fits s false b
  exists_test {s : AFSeed} : s.Admissible → ∃ b, s.Test b
  early_metric {b : Box} {s i c U} : 20000 < b.R → BoxArc.Realization s i b c U →
    ∃ scale, BoxArc.Early.MetricInfo b c scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
