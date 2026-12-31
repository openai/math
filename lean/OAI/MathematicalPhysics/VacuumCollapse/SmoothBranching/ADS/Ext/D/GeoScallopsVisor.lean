module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# An aperture cutoff

One place to use a smooth angular aperture cutoff is in
wages on prepaid short chords in the annulus. See ADS `dann`.
This one acts directly on the angular coordinate (pocket units).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra

open T.Glide

/-- Pulled an angular cutoff into a globally defined Cartesian cutoff. -/
structure Draped [Zoom] (a : Ann K) (w : ℝ) (φ : K → K) (β : KV 4 → K) : Prop where
  uniform : UniformZ w β
  range (X) : β X ∈ Set.Icc 0 1
  time (t X) : β (AxK.shiftT t X) = β X
  rot (z X) : β (AxK.rot z X) = β X
  rev (X) : β (AxK.rev X) = β X
  support {X} : β X ≠ 0 → X ∈ a.tube
  mul (q : KV 4) : q ∈ a.band → β (a.chart q) ≤ φ (a.a * q 3)
  near (q : KV 4) : a.Near (q 2) → β (a.chart q) = φ (a.a * q 3)

/-- An even periodic cutoff varying between two aperture rungs.
The tests are already halo tests. -/
structure Visor [Zoom] (d : Dial K) (a : Ann K) (j : K) (p : ℝ) (φ : K → K) : Prop where
  uniform : UniformZ p φ
  range (y) : φ y ∈ Set.Icc 0 1
  turn (y) {v} : Turn v → φ (y + a.a * v) = φ y
  rev (y) : φ (-y) = φ y
  on {y} : d.Ap a (j+1) y → φ y = 1
  support {y} : φ y ≠ 0 → d.Ap a j y

/-- Can use a cutoff at unit aperture cost. -/
class VisorTheory : Prop where
  visor [Zoom] {a : Ann K} {d : Dial K} {p w : ℝ} (ha : a.Regular w) (hp : 0 < p)
      (hd : 0 < d.Δ) (hD : Low p d.Δ) {j : K} (hj : 0 ≤ j) :
      ∃ φ, Visor d a j p φ
  decoder : ∃ f : Ann ℝ → Dial ℝ → ℝ → ℝ → ℝ,
    ∀ [Zoom] {a : Ann K} {d : Dial K} {p w : ℝ},
      a.Regular w → 0 < p → 0 < d.Δ → Low p d.Δ → ∀ {j : K}, 0 ≤ j →
        ∀ {r : Hy (Ann ℝ)} {u : Hy (Dial ℝ)} {t : Hy ℝ},
          a.Link r → Reads d u → Reads j t →
            ∃ φ, Visor d a j p φ ∧ Models φ (f r u t)
  drape [Zoom] {a : Ann K} {p w : ℝ} (ha : a.Regular w) (hp : 0 ≤ p)
      {φ : K → K} (uniform : UniformZ p φ) (range : ∀ y, φ y ∈ Set.Icc 0 1)
      (turn : ∀ y, ∀ {v}, Turn v → φ (y + a.a*v) = φ y)
      (rev : ∀ y, φ (-y) = φ y) :
      ∃ β, Draped a (p+2*w) φ β

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
