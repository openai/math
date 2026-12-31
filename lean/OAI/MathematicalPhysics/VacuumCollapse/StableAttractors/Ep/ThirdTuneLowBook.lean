module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Estimates after the low pass

Metric of cap z globally; good approximation through roughly a fifth of s;
exact agreement in appreciable-clearance working zones (at level 58).
Proof in Tune.LowAPI. See Tune.Low.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open ER Topology

/-- Low-pass estimates. In particular `gap` spends reserve to get a large gain,
while `budget` gives a high-order error bound without the sacrifice in order.
`exact_away` is the benefit of the restoration step over plain convolution. -/
public class LowBook [Epoch] : Prop where
  smooth : Ev (COn ⊤ g0 Set.univ)
  periodic : Ev (Cyl.Periodic g0 Δ)
  temporal : Ev (∀ x, Temporal (tensor g0 x))
  size : ∃ C : ℝ, Ev (∀ x, temporalSize (tensor g0 x) ≤ C)

  cap : (View.all K (X 4)).Band 0 z 0 g0
  sym (x : ℋ (X 4)) : K.g.Sym ⊤ g0 x (fun _ => K.val ^ z) 1
  low (x : ℋ (X 4)) :
    K.g.Sym (root / 7 : ℕ) g0 x (fun _ => H.val ^ (4 : ℝ)) 1
  band : (View.all K (X 4)).Band (root - 120) z
    (a * Epoch.big 47_065_000) g0
  gap : (View.all K (X 4)).Low (root / 5) (-(0.7 * s * z)) (gStar - g0)
  budget : (View.all K (X 4)).Band root eps0 (0.11 * b) (gStar - g0)

  exact_away (x : ℋ (X 4)) (hw : Ev (x ∈ work 58)) :
    (¬ Cv (dist x (station.orbit.ray (x 0))) 0) → Ev (g0 =ᶠ[𝓝 x] gStar)
  null_away :
    ((View.of K (wedge 58)).restrict fun x =>
      K.Lo 0 (dist x (station.orbit.ray (x 0)))).Null (gStar - g0)

  tensor_close (x : ℋ (X 4)) (hx : Ev (x ∈ work 60)) :
    K.Bd (-0.31*a) (ER.tensor g0 x - station.G .inner x)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
