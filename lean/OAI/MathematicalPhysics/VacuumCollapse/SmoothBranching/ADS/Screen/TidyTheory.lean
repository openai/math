module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# The regular filling with centered gauge

ADS qscreen. This interface extends the Echo solver results we need
to the choice with gauge normalized on the world line at the center.
Its price estimates still only budget for ordinary palette-width losses,
before any matching construction. For the actual Echo solver interface
see `Echo.Solver`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

theorem BaseDoor.openDoor {k : ℝ} {P : Plan} {σ : Speed} {p : WallTen}
    (h : BaseDoor k P σ p) :
    OpenDoor k (lumen / 2 - PredMeter) P σ p := by
  refine ⟨h.valid, h.cold, ?_, h.speed.mono ?_, h.face, h.signal, h.cost⟩
  · price [h.ceiling]
  · price []

/-- First jet in normalized gauge. -/
structure Centered (g : LabTen) : Prop where
  lapse_pos : 0 < lapse g
  value (t) :
    centerMetric g (ktx t 0) = Matrix.diagonal ![-(lapse g ^ 2), 4, 4, 4]
  dt (t) : EE.Spot.dm (centerMetric g) (ktx t 0) 0 = 0
  dx (t) (i : Fin 3) :
    let T : KV 4 := Pi.single 0 1
    let x := ktx 0 (fun j => skewAxle (centerConn g) j i)
    EE.Spot.dm (centerMetric g) (ktx t 0) i.succ =
      (4 : K) • (Matrix.vecMulVec T x + Matrix.vecMulVec x T)

/-- Outcome for a regular filling with input price `v`. Center neutrality
and widths are included via the palette. -/
structure RegularFill (k v : ℝ) (P : Plan) (σ : Speed) (p : WallTen) (g : LabTen) : Prop where
  metric : P.Metric k σ (v - tidyLoss k) g
  vac : Vac σ g
  mom : Lab.mom σ g = p
  drive : P.Signal k (v - tidyLoss k) (Lab.drive σ g)
  centered : Centered g

/-- Estimates at the center on the full response scale. -/
structure RegularResponse (k : ℝ) (g : LabTen) : Prop where
  conn : Price (lumen - c 121 * k) (centerConn g)
  lapse_diff : Price (lumen - c 121 * k) (lapse g - 1)
  lamp_price (t) : Price (-(c 121 : ℝ) * k) (lamp g t)

variable [Tidy]

class TidyTheory : Prop where
  fill {k v : ℝ} {P : Plan} {σ : Speed} {p : WallTen} :
    OpenDoor k v P σ p → RegularFill k v P σ p (regular P.s σ p)

  empty {k v : ℝ} {P : Plan} {σ : Speed} :
    OpenDoor k v P σ 0 →
      SameT (regular P.s σ 0) (bgT σ) ∧ drive σ (regular P.s σ 0) = 0

  response {k : ℝ} {P : Plan} {σ : Speed} {p : WallTen} :
    BaseDoor k P σ p → RegularResponse k (regular P.s σ p)

  orbit {k₁ v₁ k₂ v₂ : ℝ} {P₁ P₂ : Plan} {σ₁ σ₂ : Speed} {p₁ p₂ : WallTen} {r} :
    OpenDoor k₁ v₁ P₁ σ₁ p₁ → OpenDoor k₂ v₂ P₂ σ₂ p₂ →
    P₁.s = P₂.s → Lab.Relation σ₁ σ₂ r → AgreeW r p₁ p₂ →
      AgreeT r (regular P₁.s σ₁ p₁) (regular P₂.s σ₂ p₂) kTube ∧
      AgreeW r (drive σ₁ (regular P₁.s σ₁ p₁)) (drive σ₂ (regular P₂.s σ₂ p₂))

  family_metric {X R : Type} [Reps X R] {F : Family X} {v : ℝ} {σ : X → Speed} {p : X → WallTen} :
    UseOpen F v σ p →
      F.Metric σ (v - tidyLoss F.k) (fun x => regular (F.strip x) (σ x) (p x))

  family_drive {X R : Type} [Reps X R] {F : Family X} {v : ℝ} {σ : X → Speed} {p : X → WallTen} :
    UseOpen F v σ p →
      F.Signal (v - tidyLoss F.k) (fun x => drive (σ x) (regular (F.strip x) (σ x) (p x)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
