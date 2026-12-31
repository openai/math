module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroTwin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Pointwise installation estimates for macro propagation

Definitions `Weather`, `Soft` used at any point with a suitable safe margin.
No seam or crossing-specific hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open Ep (K)
open ER

variable [Epoch]

/-- Cap sufficient for rough bounds on actual macro coefficients. -/
@[price_unfold] def coarse : ℝ := 100000 * Ep.a

/-- Through n derivatives we have bounds at low scale S. At higher orders
we can lose K^soft per additional derivative. -/
structure Soft {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : Region) (S : Scale) (x : ℋ (X 4)) (n : ℕ) (f : ℋ (X 4 → F)) : Prop where
  low : S.g.Sym n f x (fun _ => 1) 1
  high (w : List (Fin 4)) : w.length ≤ n → K.Tame x R.soft 0 (pds w f)

theorem Soft.tame {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Region} {S : Scale} {x : ℋ (X 4)} {n : ℕ} {f : ℋ (X 4 → F)}
    (h : Soft R S x n f) : K.Tame x R.soft 0 f :=
  h.high [] (Nat.zero_le _)

/-- Installation conditions near a step, stated at a point of clearance.
`Soft` for host and local settings. Condition of the geometry and of the
auxiliary weights/norms at low scale S; damping on the host.
Actual field tame only with `coarse` derivative cost; both vacuum defects
required negligible only in the interior.
See `Third.Fill.Region` for the fields, `Climate` for consequences. -/
structure Weather (R : Region) (S : Scale) (x : ℋ (X 4)) : Prop where
  le : Ev (S.val ≤ K.val)
  center : Ev (‖X.tail x‖ ≤ 3)
  host : Soft R S x 3 R.host
  aux : Soft R S x 2 R.aux
  temporal : Ev (TemporalAt ⊤ (tensor R.host) x)
  size : S.Bd 0 (temporalSize (tensor R.host x))
  rho_pos : Ev (0 < R.rho x)
  smooth_rho : Ev (CAt ⊤ R.rho x)
  rho : S.g.Sym 1 R.rho x (fun _ => 1) 1
  rho_lo : S.Lo 0 (R.rho x)
  drho : Ev (∀ i, pd i R.rho x =
    R.rho x * (Raw.z (R.aux x) i + if i = 0 then Shape.red.rate R else 0))
  norms : S.g.Sym 1 R.norms x (fun _ => 1) 1
  norms_invX : S.Bd 0 (invTen (R.norms x).1)
  norms_invC : S.Bd 0 (invTen (R.norms x).2)
  damped : Ev (R.frozen.Damped R.host R.norms x)
  actual : K.Tame x coarse 0 R.actual
  temporal_actual : Ev (TemporalAt ⊤ (tensor R.actual) x)
  size_actual : S.Bd 0 (temporalSize (tensor R.actual x))
  vacC (w : List (Fin 4)) : R = .interior → K.Negl (pds w (R.frozen.C R.actual) x)
  vacF (w : List (Fin 4)) : R = .interior → K.Negl (pds w (R.frozen.F R.actual) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
