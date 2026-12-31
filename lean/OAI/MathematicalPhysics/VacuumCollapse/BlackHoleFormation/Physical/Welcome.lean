module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalHearth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Insignia

/-!
# Past marks in two charts

Interface to the pulse construction and criterion for producing a
single smooth collar chart. An AP mark `m` parametrizes Scri in AP
coordinates and agrees with `z` via the transition at the seam. We ask
to read the same shear on both portions. On a thin overlap, matching the
boundary geometry also admits a simpler proof of this agreement via
`News.Insignia.gauge₁`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

open SmoothBranching
open Set Filter SmoothBranching.NP Pulse.Old SmoothBranching.Glue
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

structure Crossmark (b : Slab) (z m : V 4 → V 4) : Prop where
  parametrizes : News.Parametrizes z
  bij : BijOn m cyl {p | W p = 0}
  cd : ∀ p ∈ cyl, ContDiffAt ℝ ∞ m p
  smooth_inv : ∃ i : V 4 → V 4, LeftInvOn i m cyl ∧
    ∀ q, W q = 0 → ContDiffAt ℝ ∞ i q
  seam : ∀ p ∈ cyl, m p 0 = b.v → z =ᶠ[𝓝[cyl] p] b.past.χ ∘ m

class Crossmark.API : Prop where
  past_iff {k : ℕ∞ω} {b : Slab} {r : Rig} {z m}
      (hr : r.Good) (he : Slab.Early k b r)
      (hc : b.toCut.Regular k)
      (hm : Crossmark b z m) {p} (hp : p ∈ cyl) :
    z p ∈ b.past.K ↔ m p 0 ≤ b.v

namespace Crossmark
export API (past_iff)
end Crossmark

namespace Hearth
variable (a : Hearth)

/-- AP coordinates on the later part of past Scri. -/
def apFace : Set (V 4) := {q | W q = 0 ∧ a.b.v ≤ q 0}

/-- Both partial marks. Purely about compactification metrics in raw
coordinates. -/
def Reads (G : V 4 → Mat 4 4) (f : News) : Prop :=
  ∃ z m σ,
    Crossmark a.b z m ∧ News.Primitive σ f ∧
    (∀ p ∈ cyl, m p 0 ≤ a.b.v → News.Insignia a.f.g a.oldΩ z σ p) ∧
    (∀ p ∈ cyl, a.b.v ≤ m p 0 → News.Insignia G (fun q => W q / a.R) m σ p)

/-- AP placement near past Scri paired with the raw pulse metric `G`. -/
structure Door (X : Tab) (K : Set X.N) (pp : OpenPartialHomeomorph (V 4) X.N)
    (G : V 4 → Mat 4 4) : Prop where
  source : a.apFace ⊆ pp.source
  maps : MapsTo pp a.apFace K
  chart : IsChart X.N 41 pp.symm
  omega : ∀ q ∈ a.apFace, ∀ᶠ r in 𝓝 q, X.Ω (pp r) = W r / a.R
  metric : ∀ q ∈ a.apFace, (X.h.inChart pp.symm).mat =ᶠ[𝓝 q] G
  smooth : ∀ q ∈ a.apFace, ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ G r
  inward : ∀ q ∈ a.apFace, (X.h.inChart pp.symm).causal q (inward q)

end Hearth

def Seat.minus {X : Tab} (s : Seat X) (a : Hearth)
    (pp : OpenPartialHomeomorph (V 4) X.N) : Set X.N :=
  (s.past '' (a.b.past.K ∩ NP.scri)) ∪ pp '' a.apFace

/-- The resulting smooth collar embedded, to finite order, in `X`. -/
structure Harbor (X : Tab) (M : Set X.N) (f : News) (C : News.Collar)
    (e : OpenPartialHomeomorph (V 4) X.N) : Prop where
  valid : C.Valid f
  source : C.U ⊆ e.source
  chart : IsChart X.N 41 e.symm
  scri : e '' NP.scri = M
  zero : ∀ z ∈ NP.scri, X.Ω (e z) = 0
  positive : ∀ z ∈ C.body, 0 < X.Ω (e z)
  side : ∀ z ∈ NP.scri, z ≠ 0 → ∀ᶠ y in 𝓝 z, 0 < X.Ω (e y) ↔ y ∈ NP.inside
  cone : ∀ z ∈ NP.scri, ∃ r : ℝ, 0 < r ∧
    (X.h.inChart e.symm).cone z = (Cone.ofSlice (C.g z)).scale r
  iso : C.lor.IsoEmb X.g 40 C.body univ e

class WelcomeAPI : Prop where
  harbor {a : Hearth} {X : Tab} {K : Set X.N} {pp : OpenPartialHomeomorph (V 4) X.N}
      {s : Seat X} {G : V 4 → Mat 4 4} {f : News}
      (ha : a.Valid) (hx : X.Ok 0 40 univ) (hr : X.h.Regular 1 univ)
      (hs : s.OK a) (meet : s.Meets a K pp) (closed : IsClosed K)
      (cut : a.b.cut ⊆ pp.source)
      (door : a.Door X K pp G) (reads : a.Reads G f) :
    ∃ C e, Harbor X (s.minus a pp) f C e ∧ (e : V 4 → X.N) =ᶠ[𝓝 0] s.past

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
