module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Fourier

/-!
# Transition waves: badges and axial invariance

Axis rotations and complex conjugations; no frequency flips beyond the
one for conjugation. On the operator side even *non-periodic* motions
work. Indeed this concerns the harmonic operation, where a secular
carrier used in TT propagation can perfectly well change, because the
change is just a constant factor along each ruling.

Conditions:

* Invariance of cut and apron through sites.
* Like for localized contraction, movements should preserve the
  indicated region U (on source side).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc DSL D.Geo DSL.Geo Rotate

variable [Zoom]

def Axial (φ : Rotate.Map) : Prop := ∃ a b, φ.iso = .az a b

namespace Skin

variable [Request] [Design] [Forecast] {m : Menu} (s : Skin m)

/-- Quality, price and motion for badge. -/
structure Glint (h : Hue m) (v : Fin 2 → K) (j : Fin 2) : Prop where
  symm (a) : (s.kit.badge h v j a).IsSymm
  lifts : Lifts (s.kit.badge h v j)
  price {a} : s.b.Lit h a → Price 0 v → Price (-s.cost) (s.kit.badge h v j a)
  width {a} : s.b.Lit h a →
    Hol (s.kit.badge h v j) (disc (s.f * (2.02 * h.band.scale)) a)
  hol {X : Type} [Arcs X] {f : X → Coord K} {D : Set X} :
    (∀ x ∈ D, s.b.Lit h (f x)) →
    Hol ((s.b.wing h).pol 0 ∘ f) D →
    Hol (fun x => (s.b.jac h (f x))⁻¹) D →
    Hol (s.kit.badge h v j ∘ f) D
  slide {φ a a'} : Axial φ → s.b.Lit h a → s.b.Lit h a' →
    (s.b.chart h).pos a' = φ.iso.pos ((s.b.chart h).pos a) →
    s.kit.badge h v j a' = φ.mat (s.kit.badge h v j a)

/-- Motion criterion. -/
structure Motion (φ : Rotate.Map) (U : Set K4) : Prop where
  axial : Axial φ
  holds : s.Holds U
  cut {x} : x ∈ U → x ∈ s.site → s.kit.cut (φ.iso.pos x) = s.kit.cut x
  apron {x} : x ∈ U → x ∈ s.site → s.wide → (φ.iso.pos x ∈ s.apron ↔ x ∈ s.apron)

variable [E.Size]

/-- Result of motion. -/
structure Same (φ : Rotate.Map) (U : Set K4) : Prop where
  here {x} : x ∈ U → ∀ i, φ.freq false i ∈ s.plan.here (φ.iso.pos x) ↔ i ∈ s.plan.here x
  C : KernelMatch φ U false s.plan s.plan s.kit.harp.C s.kit.harp.C
  T : KernelMatch φ U false s.plan s.plan s.kit.harp.T s.kit.harp.T
  buzz : KernelMatch φ U false s.plan s.plan s.kit.buzz s.kit.buzz

structure Parade : Prop where
  glint (h v j) : s.Glint h v j
  has (φ : Rotate.Map) (i) : s.plan.Has (φ.freq false i) ↔ s.plan.Has i
  footprint {φ} : Axial φ → ∀ h x, φ.iso.pos x ∈ s.footprint h ↔ x ∈ s.footprint h
  site {φ} : Axial φ → ∀ x, φ.iso.pos x ∈ s.site ↔ x ∈ s.site
  same {φ U} : s.Motion φ U → s.Same φ U

end Skin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
