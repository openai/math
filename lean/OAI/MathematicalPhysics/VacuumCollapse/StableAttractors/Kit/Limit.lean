module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict

/-!
# Station rays and passage to the limit

Compact-time comparisons, with epoch recentering, including through phases
as functions of launch. We use wide metrics, so through phase in the
exterior is defined even slightly before birth by backward extrapolation.
See `Kit.descent` (in `Descends`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

open Ep Cyl Ray

variable [Epoch]

/-- Exterior time sign is opposite under an echo. -/
def echoTime : Side → ℤ → ℝ
  | .inner, i => mark i
  | .outer, i => -mark i

/-- Convergence statements for through-rays at launches which limit
(after recentering) to any exiting launch. -/
structure ThroughLimit : Prop where
  jet {i : ℋ ℤ}
      {u : ℋ ℝ} {z : ℋ (Phase 3)} {u₀ : ℝ} {z₀ : Phase 3}
      (hu : Cv (u - mark i) u₀) (hz : Cv z z₀) (he : Exits flatStation.wide u₀ z₀)
      (s : Side) {t : ℋ ℝ} {t₀ : ℝ} (ht : Cv (t - echoTime s i) t₀) :
    CvJet 2
      (fun p : ℝ × ℝ × Phase 3 => through station.wide s p.1 p.2.1 p.2.2)
      (u, t, z)
      (fun p => through flatStation.wide s p.1 p.2.1 p.2.2)
      (u₀, t₀, z₀)
  times {i : ℋ ℤ} {u : ℋ ℝ} {z : ℋ (Phase 3)} {u₀ : ℝ} {z₀ : Phase 3}
      (hu : Cv (u - mark i) u₀) (hz : Cv z z₀) (he : Exits flatStation.wide u₀ z₀) :
    Cv (endTime station.wide u z - mark i) (endTime flatStation.wide u₀ z₀) ∧
    Cv (birth station.wide u z + mark i) (birth flatStation.wide u₀ z₀)
  metric (s : Side) {i : ℋ ℤ} {x : ℋ (X 4)} {x₀ : X 4} :
    Cv (x - X.cons (echoTime s i) 0) x₀ →
    CvJet 3 (station.wide s) x (flatStation.wide s) x₀
  hor (s : Side) {i : ℋ ℤ} {x : ℋ (X 4)} {x₀ : X 4} :
    Cv (x - X.cons (echoTime s i) 0) x₀ → 0 < rad x₀ →
    CvJet 2 (station.H s) x (flatStation.H s) x₀

open Passage

/-- The lens converges, after shifting to echo zero, to a short leg.
This gives continuing validity of the relevant ruling properties on the
limiting flat station. In particular, `T` (limit of recentered stop times)
is still strictly before an aimed endpoint there. -/
structure Lens.Descends (l : ℋ Lens) (i : ℋ ℤ) (o : Leg) (z₀ : Phase 3)
    (T : ℝ) : Prop where
  ok : Ev l.Ok
  shift : Leg.Converges (l.leg.shift (-mark i)) o
  short : o.Short flatI district maxSpan
  time : Cv (l.t - mark i) o.t
  z : Cv l.z z₀
  z_eq : z₀ = dir (X.tail (o.event flatI), o.ruling flatI)
  unit : freq z₀ = 1
  rule : design.Rule (event o.t z₀) z₀.2
  guide (θ : ℝ) : θ ∈ Set.Icc 0 1 →
    design.Guide (event o.t z₀) (dir (o.sweep flatI θ)).2
  sweep {θ : ℋ ℝ} {r : ℝ} : Cv θ r → Cv (l.leg.sweep stationI θ) (o.sweep flatI r)
  finish : Cv (l.finish - mark i) (endTime flatStation.wide o.t z₀)
  entry : Cv (l.entry + mark i) (birth flatStation.wide o.t z₀)
  stop : Cv (l.stop + mark i) T
  exits : Exits flatStation.wide o.t z₀
  run : Run flatStation.wide (flatStation.H .inner) flatStation.wideZoom design o.t z₀
  gap : gapOut flatStation.wide flatStation.H o.t z₀ T = -(design.δ / 2)
  aim : ∃ T', T < T' ∧
    Aimed cfg.count flatStation.wide flatStation.H flatStation.wideZoom design o.t z₀ T'

structure Descent : Prop extends ThroughLimit where
  lens {l : ℋ Lens} : Ev l.Ok →
    ∃ (i : ℋ ℤ), ∃ o z₀ T, Lens.Descends l i o z₀ T
  lens_at {l : ℋ Lens} : Ev l.Ok → ∀ (i : ℋ ℤ) (u : ℝ), Cv (l.t - mark i) u →
    ∃ o z₀ T, Lens.Descends l i o z₀ T

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
