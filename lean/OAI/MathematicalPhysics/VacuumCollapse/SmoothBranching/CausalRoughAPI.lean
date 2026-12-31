module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush

/-!
# Causal behavior at the rough conformal boundary (interface)

The edge charts give optical monotonicity and Hölder bounds.
`Ok` ensures the boundary is a final face with causality exactly
along the generators, and chronological relation is relatively
open. With C¹ regularity inside we get push-up and the crucial
corner shortcut: interior to face, then later along generator,
is chronological. These are the rough-edge facts à la W3–4 (CLK)
used in first-arrival and visibility arguments.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Cau

class RoughAPI : Prop where
  holder {N : Mfd 4} {h : Lor N} (E : Edge h)
    {x : N} (hx : x ∈ E.chart.source) : Sky.HolderHalf h x
  pushOn {N : Mfd 4} {h : Lor N} (E : Edge h) : h.PushOn E.chart.source
  mono {N : Mfd 4} {h : Lor N} (E : Edge h)
    {p q : N} (hpq : h.Causal E.chart.source p q) :
    E.chart p 0 ≤ E.chart q 0 ∧ E.chart q 1 ≤ E.chart p 1
  future_face {N : Mfd 4} {h : Lor N} (E : Edge h)
    {q : N} (hq : q ∈ E.chart.source) (h0 : E.chart q 1 = 0)
    {A : Set N} (hA : ∀ᶠ p in 𝓝 q, 0 ≤ E.chart p 1 → p ∈ A) :
    ∀ᶠ p in 𝓝 q, 0 ≤ E.chart p 1 →
      ∃ r ∈ E.chart.source, E.chart r 1 = 0 ∧ E.chart r 0 = E.chart p 0 ∧ h.Causal A p r
  pastSet {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) : h.PastSet D P
  causal_face {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) {p q} (hp : p ∈ F.dom) (hq : q ∈ F.dom) :
    h.Causal D (F.e p) (F.e q) ↔ p.2 = q.2 ∧ p.1 ≤ q.1
  chron_initial {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) {x y : N} (hxy : h.Chron D x y) : x ∈ P
  open_chron {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) {x y : N} (hxy : h.Chron D x y) :
    ∀ᶠ p in 𝓝[D ×ˢ D] (x, y), h.Chron D p.1 p.2
  pushUp {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) (reg : g.Regular 1 P) : h.PushUp D
  corner {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) (reg : g.Regular 1 P)
    {u v θ x} (huv : u < v) (hv : v < F.top) (hx : x ∈ P)
    (hxu : h.Causal D x (F.e (u, θ))) : h.Chron D x (F.e (v, θ))
  widen {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N}
    (ok : F.Ok g h P D) (reg : g.Regular 1 P) :
    ∃ O, IsOpen O ∧ D ⊆ O ∧ h.GoodOn O ∧ h.PushOn O ∧ h.PastSet O D

namespace Edge
export RoughAPI (holder pushOn mono future_face)
end Edge

end Cau

namespace Sky.Ok
export Cau.RoughAPI (pastSet causal_face chron_initial open_chron pushUp corner widen)
end Sky.Ok

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
