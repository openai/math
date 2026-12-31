module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs

/-! # Unfolding the equatorial cusp

ADS hgeo, resolved gradients. Here: a single primary post, focus on
the flat optical potential probing rays through the origin. As a
function of latitude it is smooth; in leading asymptotics it has an
absolute value cusp at the equator. At the angular scale ℓ of packet
localization, we can do better: for *differences* we get an explicit
profile with a second-order error. It's the average of a family of
translated absolute values; use the quantum marginal in a particular
quadrature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack Wave.Mem

/-- Cusp profile for primary posts. -/
class UnfoldTheory : Prop where
  cusp [Zoom] {r : ℝ} {ℓ L : K} {l : Line} {f : K} {U V : Y → Hel} {h : K}
      (hr : 0 < r) (hℓ : 0 < ℓ) (hℓ' : ExactPrice r ℓ) (hL : Price 0 L)
      (hl : l.frm = 1) (hv : l.Valid) (hf : 0 < f) (hf' : ExactPrice 0 f)
      (hw : IntK (l.β * f / ℓ^2))
      (hu : Band 0 U) (hu' : Price 0 U) (hv₁ : Band 0 V) (hv₁' : Price 0 V)
      (hh : Price 0 h) :
    let X := l.pack ℓ (fun _ => l.β * f) (fun _ => U)
    let X' := l.pack ℓ (fun _ => l.β * f) (fun _ => V)
    let W (s : K) := afOpt L X X'
      ((2:K) • momUnit (KS2.longitude 0 (ℓ * s)), 0)
    let N := l.τ^2 + l.β^2
    let A := (l.τ^2 - l.β^2) / N
    let B := 2*l.τ / (f*N)
    Price r (ℓ⁻¹ • (W h - W 0) + (l.τ^2*f/N) •
      ∑ j, ∫ᶻ y : Y, (|h + y 1| - |y 1|) • qDens A B (U · j) (V · j) y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
