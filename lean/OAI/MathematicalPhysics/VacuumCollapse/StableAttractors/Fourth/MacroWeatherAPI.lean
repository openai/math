module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeather
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClimate

-- internal

/-!
# Local estimates for macro geometry

Get `Weather` at any safe point, and hence low and high estimates for either
host or actual operators. The host slab centered at any such point (with a
little margin) is rich, as required to apply the short eikonal APIs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

public section
noncomputable section

open Ep (K)
open Wave ER

theorem Shape.prin (k : Shape) (s : Frozen) (g : TenF) :
    (k.wave s g).prin = fun x => wpOf (tensor g x) := by
  cases k <;> rfl

variable [Epoch] {R : Region} {S : Scale} {x : ℋ (X 4)}

theorem Scope.weather {δ : ℋ ℝ} (h : Scope R δ S) (hx : Ev (R.safeAt (0.25*δ) x)) :
    Weather R S x := /-impl-/
  Forecast.weather h x hx

theorem Scope.away {δ : ℋ ℝ} (h : Scope R δ S) (hx : Ev (R.safeAt (0.25*δ) x))
    (ha : Ev (Away R.rulings (Ep.shutter ^ (0.8 : ℝ)) x)) :
    Ev (R.actual x = R.host x) := /-impl-/
  (Forecast.horizon h x hx).away ha

namespace Weather

theorem wave (h : Weather R S x) (k : Shape) :
    Soft R S x 1 (k.wave R.frozen R.host) := /-impl-/
  Climate.wave h k

theorem principal (h : Weather R S x) (k : Shape) :
    Soft R S x 3 (k.wave R.frozen R.host).prin := /-impl-/ by
  simpa only [Shape.prin] using Climate.principal h

theorem elliptic (h : Weather R S x) (k : Shape) :
    ∃ c : ℋ ℝ, S.Bd 0 c ∧ Ev (
      let wp := (k.wave R.frozen R.host).prin x
      0 < c ∧ wp.Good ∧ ∀ ξ, ‖ξ‖^2 ≤ c * wp.quad ξ) := /-impl-/ by
  simpa only [Shape.prin] using Climate.elliptic h

theorem wave_actual (h : Weather R S x) (k : Shape) :
    K.Tame x coarse (100*coarse) (k.wave R.frozen R.actual) := /-impl-/
  Climate.wave_actual h k

end Weather

theorem Clock.Good.rich {c : Clock} (h : c.Good R)
    (hx : Ev (R.safeAt (0.5*c.δ) x)) :
    Seam.Rich c.S K R.soft (R.slab c.d x) := /-impl-/
  Climate.rich h hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
