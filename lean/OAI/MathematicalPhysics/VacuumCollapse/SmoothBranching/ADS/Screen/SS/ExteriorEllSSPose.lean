module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Ear

/-!
# Gauge normalisation for decaying perturbations

Estimate a stationary decayer by its bulk and screen residuals, after adding
an infinitesimal coordinate change which vanishes on the screen. Compare
uniqueness clause of ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

class PoseOp where
  pose : ∀ [Zoom], Pilot → ℝ → Ten → Vec

export PoseOp (pose)

variable [PoseOp]

section

variable [Zoom]

structure Decays (w : ℝ) (h : Ten) : Prop extends TenOK w h where
  ear : Ear w w 1 (-1) h

structure PoseWorks (p : Pilot) (w : ℝ) : Prop where
  valid {h} : Decays w h → VecOK w (pose p w h)
  trace {h} : Decays w h → ∀ T n, pose p w h (Kin.face T n) = 0
  bound {h} : Decays w h → ∀ {q}, BoundAF w 0 1 q h →
    BoundAF w 0 (-1) (q - 5*w) (pose p w h)
  estimate {h} : Decays w h → ∀ {b}, KnobOK w b → ∀ {q},
    BoundAF w 0 2.8 q (A p h) →
    BoundS 2 q (Kin.clin p h b 0) →
    BoundK 1 q (Kin.reply p h b 0) →
    BoundAF w 2 0.8 q (h + L p (pose p w h)) ∧ BoundK 2 q b
  congr {h h'} : Decays w h → Decays w h' → Set.EqOn h h' (extAF w) →
    Set.EqOn (pose p w h) (pose p w h') (extAF w)
  add {h h'} : Decays w h → Decays w h' →
    Set.EqOn (pose p w (h+h')) (pose p w h + pose p w h') (extAF w)
  smul {h} : Decays w h → ∀ c : K,
    Set.EqOn (pose p w (c • h)) (c • pose p w h) (extAF w)
  turn {h} : Decays w h → ∀ z,
    Set.EqOn (pose p w (turnTen z h)) (turnVec z (pose p w h)) (extAF w)
  lifts {I R : Type} [Reps I R] {s : Set I} {h : I → Ten} {q} :
    (∀ i ∈ s, Decays w (h i) ∧ BoundAF w 0 1 q (h i)) →
    LiftsOn (Function.uncurry h) (s ×ˢ extAF w) →
    LiftsOn (Function.uncurry (fun i => pose p w (h i))) (s ×ˢ extAF w)

end

class PoseTheory : Prop where
  works : ∀ [Zoom] {p : Pilot} {w : ℝ}, Okay p w → PoseWorks p w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
