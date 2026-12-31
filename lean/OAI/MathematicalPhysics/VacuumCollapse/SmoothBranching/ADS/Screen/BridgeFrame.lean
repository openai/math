module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeBell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Observations in the central frame

Regularity of the curvature readings on a regular filling (ADS qscreen).
In a family motion the time axis itself can be moving; it matters here
that our gauge sets the connection and lapse *constant along the axis*.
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

structure MovingFrame {X R : Type} [Reps X R] (F : Family X) (g : X → LabTen) : Prop where
  conn : F.Item 0 (fun x => centerConn (g x))
  lapse : F.Item 0 (fun x => lapse (g x))
  lamp : Rings F (-lumen) (fun x => lamp (g x))

class FrameTheory : Prop where
  motion {X R : Type} [Reps X R] {F : Family X} {σ g} :
    F.Run σ → (∀ x ∈ F.dom, (F.plan x).heat = none) → F.Metric σ (reserve F.k) g →
    (∀ x ∈ F.dom, Centered (g x)) →
      MovingFrame F g
  agree {P₁ P₂ : Plan} {k₁ k₂ σ₁ σ₂ v₁ v₂ g₁ g₂ r} :
    P₁.Valid k₁ → P₂.Valid k₂ → P₁.Metric k₁ σ₁ v₁ g₁ → P₂.Metric k₂ σ₂ v₂ g₂ →
    AgreeT r g₁ g₂ kTube → (∃ θ φ, r θ φ) →
      centerConn g₁ = centerConn g₂ ∧ lapse g₁ = lapse g₂ ∧ lamp g₁ = lamp g₂
  /-- Quadratic vanishing in disk radius after subtracting the centered
  model, with the cold center width. -/
  near {P : Plan} {k σ g} :
    P.Run k σ → P.heat = none → P.Metric k σ (reserve k) g → Centered g →
    ∀ θ x,
      High P.p (krad (ksp x) / P.s.L (x 0)) →
        Price 0 (((mon P.p * P.s.L (x 0)) / krad (ksp x)) ^ 2 •
          (g θ x - Collar.shift (lapse g - 1) (-centerConn g) x))

  bg (σ : Speed) : 0 < 1 + σ.d0 →
    (∀ x, 0 < kZ x → Optic.curv 1 (centerMetric (bgT σ)) x = 0) ∧
    centerConn (bgT σ) = -σ.Ω ∧ lapse (bgT σ) = 1 + σ.d0 ∧ Centered (bgT σ) ∧ lamp (bgT σ) = 0
  conn {g : LabTen} : Centered g → ∀ t (i j : Fin 3),
    EE.Spot.christ (centerMetric g) (ktx t 0) i.succ 0 j.succ = skewAxle (centerConn g) i j

variable [Tidy] [TidyTheory] [FrameTheory] {k v : ℝ} {P : Plan}

theorem UseOpen.frame {X R : Type} [Reps X R] {F : Family X} {σ p}
    (h : UseOpen F v σ p) :
    MovingFrame F (fun x => regular (F.strip x) (σ x) (p x)) :=
  FrameTheory.motion
    (σ := σ)
    ⟨h.valid, h.speed.mono (by price [h.enough, h.valid.lower])⟩
    h.cold
    ((TidyTheory.family_metric h).mono (by price [h.enough, h.valid.lower]))
    (fun x hx => (TidyTheory.fill (h.eval x hx)).centered)

theorem OpenDoor.bell_lamp {σ p}
    (h : OpenDoor k v P σ p) :
    Bell P (-lumen) (lamp (regular P.s σ p)) :=
  h.single.frame.lamp.bell () (Set.mem_univ ())

theorem BaseDoor.bell_lamp {σ p}
    (h : BaseDoor k P σ p) :
    Bell P (-(c 121 : ℝ) * k) (lamp (regular P.s σ p)) :=
  h.openDoor.bell_lamp.reprice (TidyTheory.response h).lamp_price

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
