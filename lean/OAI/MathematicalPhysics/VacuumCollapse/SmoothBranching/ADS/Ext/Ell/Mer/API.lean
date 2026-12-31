module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Patch

/-!
# Meridian response interface

Price estimate for the perturbative compact solver of `Ell.CR`, subtracting
an explicit Poisson solve for sources in a thin torus. See ADS
`ttorus` (“The mean equation”, “Exterior estimates”),
`tglide` (“Linear response to an interior source”). Here it is an estimate
on the **nonlinear solution**, or difference of solutions.

In isothermal coordinates after trace reversal etc. the reference linear
reduced equation has the form

  ∆v + ∑ᵢ 2 Bᵢ ∂ᵢv + C v = F

for meridian profiles v. Conjugating with I−N(x), N(x) = ∑ᵢ xᵢ Bᵢ(0),
removes the order-one terms at 0. Thus to approximate the metric response
we can just
* solve ∆u = (I+N) F (Poisson / log),
* return (I−N)u.

This first-order treatment allows recovering **gradient** estimates at
the price of the source mass, though ∂u itself can be much larger.

`input`: the Poisson RHS just described, with source given as contravariant
density. Uses the **Kerr** metric in the conversion even in the
difference estimate. N has price-zero (or smaller size) coefficients,
preserves symmetry and respects reversal; that's all needed here.

Callers supply u with bounds, scaled on meridian distance cut off from
below at h (with slack near the center, so we can price dipoles too).
Outside the thin torus the source must already be small. The error
(`Error`) is estimated in the usual `KX` weights.

The point estimates use ordinary field derivatives in each chart (e.g.
derivatives in `thin` are in the two isothermal variables).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix
open ZoomCalc T
open Cal (D)

variable [Request] [Design] [Block]

def lap (u : ProfileM) (x : KV 2) :=
  D 0 (D 0 u) x + D 1 (D 1 u) x

def refG : KFieldM := KerrK.bl Atlas.spin

/-- Apply to a *chart-coordinate* density. With the reduced operator's
principal part −Δ/(2 factor) and the factor 2 in `EE` density, the
sign here is negative and there is no factor 2. Lower and reverse
to undo index raising and trace reversal in the principal part. -/
def toRhs (x : KV 2) (s : KMat 4 4) : KMat 4 4 :=
  let g := Atlas.metric (atX x)
  let v := EE.Spot.vol Atlas.metric (atX x)
  (-Atlas.factor x / v) • EE.rev g g⁻¹ (EE.raise g s)

/-- Coefficient Mat → Mat indexed by the two meridian directions.
Only its action on symmetric tensors will matter. -/
class Socket where
  coeff : Fin 2 → Fin 4 → Fin 4 → KMat 4 4

export Socket (coeff)

variable [Socket]

def shear (x : KV 2) (v : KMat 4 4) : KMat 4 4 :=
  ∑ i, x i • ∑ j, ∑ k, v j k • coeff i j k

def input (x : KV 2) (s : KMat 4 4) : KMat 4 4 :=
  toRhs x s + shear x (toRhs x s)

/-- Readout from the Poisson solver. -/
def unshear (u : ProfileM) : ProfileM :=
  fun x => u x - shear x (u x)

def fee (p q : ℝ) : ℝ :=
  p - min q (0.9 * hVal) / 2

/-- Poisson profile at target price p for Cartesian density s.
It suffices to solve to within the fee. -/
structure Input (w p : ℝ) (s : KFieldM) (u : ProfileM) : Prop where
  reg : Patch w u
  solves : ∀ x ∈ thin, ∀ q, Depth x q →
    Price (fee p q) (lap u x - input x (pullS s x))
  bound : ∀ x ∈ thin, ∀ q, Depth x q →
    Two (p - 0.12*q) (p - 1.12*q) (p - 2.12*q) u x
  outer : ∀ y ∈ kBelt, y ∉ cone → Price p (s y)

/-- Small original metric correction (relative to Kerr) and prescribed
gauge. -/
structure Close (m : KFieldM) (H : KFieldV) : Prop where
  metric : ∀ x ∈ thin, ∀ q, Depth x q →
    Two (1.8 * hVal) (0.8 * hVal) (fee (0.2 * hVal) q) (pullG m) x
  gauge : ∀ x ∈ thin, ∀ q, Depth x q →
    One (0.8 * hVal) (fee (0.2 * hVal) q) (pullH H) x

/-- Bound metric change minus explicit Poisson approximation. -/
structure Error (p : ℝ) (m : KFieldM) (u : ProfileM) : Prop where
  near : ∀ x ∈ thin, ∀ q, Depth x q →
    Two p p (fee p q) (pullG m - unshear u) x
  outer : ∀ y ∈ kBelt, y ∉ cone → Two p p p m y

/-- Subtracting a Poisson profile. In `approx`, the old solution must be
close to Kerr through two derivatives on the chart. In `start`, use
Kerr itself as the old solution. -/
class Theory [KRespond] : Prop where
  coeff_price : Price 0 coeff
  shear_symm (x : KV 2) (v : KMat 4 4) :
    v.IsSymm → (shear x v).IsSymm
  shear_rev (x : KV 2) (v : KMat 4 4) :
    v.IsSymm → shear (swap x) (switch v) = switch (shear x v)
  approx {w p : ℝ} {Λ Λ' : K} {S S' : KFieldM} {H H' : KFieldV} {u : ProfileM} :
    1.9 * hVal ≤ p →
    Light w hZ Atlas.spin Λ S H →
    Light w hZ Atlas.spin Λ' S' H' →
    Close (kcr hZ Atlas.spin Λ S H - refG) H →
    Input w p (S' - S) u →
    Price p (Λ' - Λ) → KY1 hZ p (H' - H) →
    Error p (kcr hZ Atlas.spin Λ' S' H' - kcr hZ Atlas.spin Λ S H) u
  start {w p : ℝ} {Λ : K} {S : KFieldM} {H : KFieldV} {u : ProfileM} :
    1.9 * hVal ≤ p →
    Light w hZ Atlas.spin Λ S H →
    Input w p S u →
    Price p Λ → KY1 hZ p H →
    Error p (kcr hZ Atlas.spin Λ S H - refG) u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer
