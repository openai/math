module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Localized LF insertion

For detector variations. A low input LF concentrated near a gate
modifies the weight by the sum of the eikonal increments. All
integrals are parametrized along straight rays in width units.
Subpower events only, so we can harmlessly replace the cut planes
by remote endpoints truncating within the chart.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K H sillAt)

namespace Eikonal

variable [Epoch] [Cur]

/-- Conformally rescaled metric variation tested against ray vector.
`z` is in width units; use `s` chart. -/
def test (s : Sill) (e : LF) (p z : X 4) : ℝ :=
  let y := H.val⁻¹ • z
  let x := s.inv y
  (s.omega x ^ 2)⁻¹ * ER.Raw.quad (e x).1 ((jac s.inv y).mv p)

def increment (g : Gate) (k : Addr) (j : ℤ) (e : LF) (z : X 4) : ℝ :=
  let r := g.recipe.row k
  let d := H.val ^ (0.0001 : ℝ)
  let f i (t : ℝ) :=
    let p := (g.label i).ray
    test (sillAt g.addr j) e p (z + t • p)
  K.val / (2 * H.val) * (
    (∑ i, (Far.sign i : ℝ) * ∫ t in -d..(0 : ℝ), f (r.leaf i) t) +
    ∫ t in (0 : ℝ)..d, f r.out t)

end Eikonal

variable [Epoch]

/-- First variation of the bare result. We restrict here to
enough accuracy for positive-channel testing of the detector.
`M` a continuous affordable version of the phase shift. -/
class InsertionLaw : Prop where
  variation {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hl : Ev ((g.recipe.row k).out ∈ g.links))
      (j : ℋ ℤ) {e : ℋ LF} (he : Ep.LFGood 0.001 1.001 e)
      (hs : ∀ x : ℋ (X 4), ¬ K.Bd (-Ep.a) (x - (sillAt g.addr j).x) → Ev (e x = 0))
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c
        (fun i p => Fit (g.consumes i) 0.95 0.001 p (u i))) :
    ∃ M : ℋ (X 4 → ℝ),
      Ev (Continuous M) ∧ K.Pays 0.001 M ∧
      (∀ z : ℋ (X 4), K.Bd 0 z → Ev (M z = Eikonal.increment g k j e z)) ∧
      Split (g.receiver k) 0.91 (c + 0.005)
        (K.pcoeff .arc (fun t => g.bare (t • e) j k u) 1 -
          (g.receiver k).liftPos
            (g.scalar k (fun z => g.color k z * Complex.I * M z) (g.readPos u)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
