module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Division of symbols by z

Interface for dividing a symbol vanishing on the wall by the wall
defining function. This is a step in the paired calculus: a difference
vanishing at the wall can thereby be turned into an exact operator
factorization via left quantization. See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Filter Topology

/-- Dividing out z preserves symbol estimates. -/
class DivisionAPI : Prop where
  divideWall [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)} (h : Symbol b A m a)
      (hz : Ev (∀ q p, 1 < ‖p‖ → ESU.z q = 0 → a q p = 0)) :
    Symbol b A m (fun q p => wallDiv (fun r => a r p) q)

  /-- Parameter version, with jet estimates in patch coordinates, locally at t. -/
  wallDiv_jet {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E → F)} {t : Hy E}
      (h : ∀ (s : Hy Patch) (x : Hy (V 4)), Ev (‖x‖ ≤ 1/4) →
        AllJetAt b A (fun y : V 4 × E => f (s.pt y.1) y.2) (x, t))
      (hz : Ev (∀ᶠ t' in 𝓝 t, ∀ q, ESU.z q = 0 → f q t' = 0))
      (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) :
    AllJetAt b A (fun y : V 4 × E => wallDiv (fun q => f q y.2) (s.pt y.1)) (x, t)

  wallDiv_per [Period] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ESU → E} (h : Per f) :
    Per (wallDiv f)

  wallDiv_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : ESU → E} (h : Cm ESU 1 f) (hz : ∀ q, ESU.z q = 0 → f q = 0)
      {q} (hq : ESU.z q = 0) (hd : ∀ i, Ederiv i f q = 0) :
    wallDiv f q = 0

export DivisionAPI (wallDiv_jet wallDiv_per wallDiv_eq_zero)

namespace Symbol
export DivisionAPI (divideWall)
end Symbol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
