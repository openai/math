module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Bend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims

/-!
# Unfolding the cut of the asymptotically flat sample

Cf. ADk (singular seed), Am1 (middle construction) and the
static shelf in the completion construction. For the singular sample
we want a benchmark cut measured *in the quiet cap marking*, and this
should truly be a last cut. So:

* send the quiet leg on the rounded fold through the middle and far
  constructions to produce a canopy with its optical strip;
* on gluing the canopy (forming a `Roof`), recover a single chart in
  the quiet marking through to the horizon. This chart also covers the
  unfolded static shelf. It identifies the pre-cut and horizon sides.

Here this is done for an individual exact sample; in particular the
middle and far solutions are the references themselves, obtained by
re-charting. As everywhere else in the exterior, we allow arbitrary
positive conformal renormalizations of the sky.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Gate

set_option autoImplicit false

@[expose] public section
noncomputable section

open Attach Attach.Host Glue World.Panel Set Filter
open scoped Topology

/-- Pre through horizon, with unfolded static shelf. -/
def sun (v : Kite) : Set (V 4) :=
  {p ∈ v.K | v.a / 2 ≤ v.h p} ∪ wedge v.m v.R

/-- Horizon, at the center of the aperture. -/
def horizon (v : Kite) : Set (V 4) :=
  {p ∈ v.K | v.h p = v.a / 2}

/-- Horizontal launch point on the shelf. -/
def base (v : Kite) (x : V 3) : V 4 :=
  Static.bend v.m v.R (Static.bottom v.m x)

/-- Chart from quiet marking into the gluing, identifying the pre-cut
and horizon sides. Scri coverage through the horizon. The anchor uses
unmodified exterior labels. -/
structure Image (v : Kite) (c : Canopy) {Y : Tab} (r : Roof Y)
    (φ : V 4 → Y.N) : Prop where
  inj : InjOn φ (sun v)
  cd {p} : p ∈ sun v → CdAt (flat 4) Y.N 2 φ p
  det {p} : p ∈ sun v → (jac (flat 4) Y.N φ p).det ≠ 0
  nonneg {p} : p ∈ sun v → 0 ≤ v.c.Ω p
  factor {p} : p ∈ sun v → ∃ ρ : ℝ, 0 < ρ ∧ Y.Ω (φ p) = ρ * v.c.Ω p ∧
    (Y.h.cone (φ p)).pull (jac (flat 4) Y.N φ p) = (Cone.ofSlice (v.c.g p)).scale (ρ ^ 2)
  loc {p} : p ∈ sun v →
    (∃ q : V 4, q ∈ c.mid.D ∧ r.mid q = φ p ∧ c.side q ≤ 0 ∧
      (c.side q = 0 ↔ p ∈ horizon v)) ∨
    (∃ q : V 4, q ∈ c.far.D ∧ r.far q = φ p ∧ Far.t q ≤ 0 ∧
      (Far.t q = 0 ↔ p ∈ horizon v))
  hits {q : V 4} : q ∈ c.far.D → q 0 = 0 → Far.t q ≤ 0 →
    ∃ p ∈ sun v, v.c.Ω p = 0 ∧ φ p = r.far q ∧ (Far.t q = 0 ↔ p ∈ horizon v)
  anchor {x} : v.R ≤ rad x → base v x ∈ wedge v.m v.R ∧
    x ∈ c.start ∧ φ (base v x) = r.mark x

/-- Retrievable canopy, aligned for assembly with trim `s`. -/
structure Ready (k : ℕ) (G : RadGraph) (wide : Trim)
    (v : Kite) (c : Canopy) (s : Trim) : Prop where
  kite : ∃ j : ℕ, k + 10 ≤ j ∧ v.Ok j
  canopy : c.Ok k
  trim : s.Good
  sub : s.ann ⊆ wide.ann
  opt : ∃ δ, OptCut G c.m c.Z s c.side c.last δ
  bottom_le : ∀ z, c.side (tx 0 z) ≤ c.last ↔ z ∈ labels s.ann
  bottom_lt : ∀ z, c.side (tx 0 z) < c.last ↔ z ∈ labels s.phys
  data : ∀ z ∈ c.start, Coord.sliceData c.m 0 =ᶠ[𝓝 z] v.d.pullback v.x
  recover {Y : Tab} {r : Roof Y} :
    r.Placed k c → ∃ φ, Image v c r φ

class API : Prop where
  rechart {k : ℕ} (hk : 100 ≤ k) {G : RadGraph} (hG : G.Reg 1 (Iic 0))
      {wide : Trim} (hw : wide.Good) (hc : wide.Covers G)
      {m R d x α} (leg : Wrapped (k + 20000) m R (fun θ => G.r (0, θ)) d x α) :
    ∃ a cap K h c s, Ready k G wide (wrapKite m R d x α a cap K h) c s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Gate
