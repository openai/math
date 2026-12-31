module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSExpansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipDefs

/-!
# Linearity and turns

Operations on the chosen pilot are linear and commute with rotations.
Use e.g. `hp.linear.A.add`, `hp.linear.B.lifts`, `hp.linear.turn_A`
for `hp : Okay p w`. No stationarity or decay required here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

public section

open ZoomCalc
open scoped Matrix Filter

section
variable [Zoom]

/-- An operator on AF fields. Linearity and parameter properties; as
always, linearity in the region of regularity. -/
structure AFLinear {E F R S : Type}
    [AddCommGroup E] [Module K E] [Arcs E] [Reps E R]
    [AddCommGroup F] [Module K F] [Arcs F] [Reps F S]
    (w : ℝ) (P : (KV 4 → E) → (KV 4 → F)) : Prop where
  reg {h} : RegAF w h → RegAF w (P h)
  congr {h h'} :
    Set.EqOn h h' (extAF w) → Set.EqOn (P h) (P h') (extAF w)
  add {h h'} :
    RegAF w h → RegAF w h' → Set.EqOn (P (h + h')) (P h + P h') (extAF w)
  smul {h} :
    RegAF w h → ∀ a : K, Set.EqOn (P (a • h)) (a • P h) (extAF w)
  sub {h h'} :
    RegAF w h → RegAF w h' → Set.EqOn (P (h - h')) (P h - P h') (extAF w)
  zero : Set.EqOn (P 0) 0 (extAF w)
  neg {h} :
    RegAF w h → Set.EqOn (P (-h)) (-P h) (extAF w)
  lifts {I T : Type} [Reps I T] {s : Set I} {h : I → KV 4 → E} :
    (∀ t ∈ s, RegAF w (h t)) →
    LiftsOn (Function.uncurry h) (s ×ˢ extAF w) →
    LiftsOn (fun t => P (h t.1) t.2) (s ×ˢ extAF w)
  arc {h : K → KV 4 → E} :
    (∀ t ∈ delta, RegAF w (h t)) →
    (∀ x ∈ extAF w, Arc fun t => h t x) →
    ∀ x ∈ extAF w, Arc fun t => P (h t) x

structure LinearOps (p : Pilot) (w : ℝ) : Prop where
  turn_A {h} :
    RegAF w h → (∀ x ∈ extAF w, (h x).IsSymm) → ∀ z,
      Set.EqOn (A p (turnTen z h)) (turnTen z (A p h)) (extAF w)
  turn_D {h} :
    RegAF w h → ∀ z, Set.EqOn (D p (turnTen z h)) (turnVec z (D p h)) (extAF w)
  turn_L {v} :
    RegAF w v → ∀ z, Set.EqOn (L p (turnVec z v)) (turnTen z (L p v)) (extAF w)
  turn_B {h} :
    RegAF w h → ∀ z, Set.EqOn (B p (turnTen z h)) (turnVec z (B p h)) (extAF w)
  turn_Bstar {v} :
    RegAF w v → ∀ z, Set.EqOn (Bstar p (turnVec z v)) (turnTen z (Bstar p v)) (extAF w)
  turn_reverse {h} :
    RegAF w h → ∀ z, Set.EqOn (reverse p (turnTen z h)) (turnTen z (reverse p h)) (extAF w)
  turn_App {h} :
    RegAF w h → (∀ x ∈ extAF w, (h x).IsSymm) → ∀ z,
      Set.EqOn (App p (turnTen z h)) (turnTen z (App p h)) (extAF w)
  turn_rough {v} :
    RegAF w v → ∀ z, Set.EqOn (rough p (turnVec z v)) (turnVec z (rough p v)) (extAF w)
  A_pull {h : Ten} {Q : KMat 4 4} {x} :
    Q.det ≠ 0 → x ∈ extAF w → Q *ᵥ x ∈ extAF w →
    (∀ᶠ y in nhdsZ x, Qᵀ * p.g (Q *ᵥ y) * Q = p.g y) →
    HolAt h (Q *ᵥ x) → (∀ᶠ y in nhdsZ (Q *ᵥ x), (h y).IsSymm) →
    A p (fun y => Qᵀ * h (Q *ᵥ y) * Q) x = Qᵀ * A p h (Q *ᵥ x) * Q
  A_L_zero {v} :
    RegAF w v → Set.EqOn (A p (L p v)) 0 (extAF w)
  A : AFLinear w (A p)
  D : AFLinear w (D p)
  L : AFLinear w (L p)
  B : AFLinear w (B p)
  Bstar : AFLinear w (Bstar p)
  reverse : AFLinear w (reverse p)
  App : AFLinear w (App p)
  rough : AFLinear w (rough p)

/-- Completing the comparison with a few more operators and coefficients. -/
structure CompareExtra (p p' : Pilot) (w gain fee : ℝ) : Prop where
  Bstar_diff {v : Vec} {k d q} :
    RegAF w v → BoundAF w (k+1) d q v → k ≤ 1 →
    BoundAF w k (d+1+gain) (q+fee) (Bstar p v - Bstar p' v)
  inv_diff :
    BoundAF w 2 gain fee (fun x => (p.g x)⁻¹ - (p'.g x)⁻¹)
  vol_diff :
    BoundAF w 2 gain fee (Ext.EE.Spot.vol p.g - Ext.EE.Spot.vol p'.g)

end

class LinearTheory : Prop where
  linear [Zoom] {p : Pilot} {w} :
    Okay p w → LinearOps p w

  AFlat_linear [Zoom] {w} :
    0 ≤ w → AFLinear w AFlat
  DFlat_linear [Zoom] {w} :
    0 ≤ w → AFLinear w DFlat
  LFlat_linear [Zoom] {w} :
    0 ≤ w → AFLinear w LFlat

  AFlat_turn [Zoom] {w} {h : Ten} :
    0 ≤ w → RegAF w h → (∀ x ∈ extAF w, (h x).IsSymm) → ∀ z,
      Set.EqOn (AFlat (turnTen z h)) (turnTen z (AFlat h)) (extAF w)

  turnTen_linear [Zoom] {w} :
    0 ≤ w → ∀ z, AFLinear w (turnTen z)
  turnVec_linear [Zoom] {w} :
    0 ≤ w → ∀ z, AFLinear w (turnVec z)
  turnTen_bound [Zoom] {w} {h : Ten} {k d q} :
    0 ≤ w → RegAF w h → BoundAF w k d q h → ∀ z, BoundAF w k d q (turnTen z h)
  turnVec_bound [Zoom] {w} {v : Vec} {k d q} :
    0 ≤ w → RegAF w v → BoundAF w k d q v → ∀ z, BoundAF w k d q (turnVec z v)
  turnTen_ok [Zoom] {w} {h : Ten} :
    0 ≤ w → TenOK w h → ∀ z, TenOK w (turnTen z h)
  turnVec_ok [Zoom] {w} {v : Vec} :
    0 ≤ w → VecOK w v → ∀ z, VecOK w (turnVec z v)

  compare_extra [Zoom] {p p' : Pilot} {w d q} :
    Okay p w → Okay p' w → BoundAF w 2 d q (p.g-p'.g) → CompareExtra p p' w d q

alias Okay.compare_extra := LinearTheory.compare_extra
alias Okay.linear := LinearTheory.linear
export LinearTheory (AFlat_linear DFlat_linear LFlat_linear AFlat_turn
  turnTen_linear turnVec_linear turnTen_bound turnVec_bound turnTen_ok turnVec_ok)

/-! ### Rough operator and spatial Laplacian -/

class EarExtraTheory : Prop where
  rough_ear [Zoom] {w a : ℝ} {T : K} {p : Pilot} :
    Okay p w → 0 ≤ a → a ≤ w → 1 ≤ T →
    ∀ {u : Vec} {k}, Ear w a T k u →
    Ear w a T (k-2) (rough p u) ∧ Ear w a T (k-3) (rough p u - Tip.lap u)

alias Okay.rough_ear := EarExtraTheory.rough_ear

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
