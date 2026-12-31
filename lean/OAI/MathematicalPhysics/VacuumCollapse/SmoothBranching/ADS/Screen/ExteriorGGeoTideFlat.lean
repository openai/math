module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSExpansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipPoisson

/-!
# Stationary flat indicial calculus

For peeling a growing approximate solution of the stationary equation
from the top. The sharp two-derivative estimate for the non-harmonic
remainder follows from `Note.jet` using both prices given by
`FlatRemainder.price_r`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace SS

open ZoomCalc AxK Tip

/-- Decomposition of one indicial term. -/
structure FlatRemainder [Zoom] (p : ℝ) (k : ℤ) (h : Ten) (X : Vec) (r d : Ten) : Prop where
  eqn : Set.EqOn h (LFlat X + r + d) punctured
  note_X : Note p (k+1) X
  note_r : Note p k r
  note_d : Note p k d
  even_X : ∀ x ∈ punctured, X (parity x) = parity (X x)
  symm_r : ∀ x ∈ punctured, (r x).IsSymm
  even_r : ∀ x ∈ punctured, EvenAt r x
  symm_d : ∀ x ∈ punctured, (d x).IsSymm
  even_d : ∀ x ∈ punctured, EvenAt d x
  harmonic : Harmonic d
  price_X : ∀ {q}, InTune k q h → InTune (k+1) (q-p) X
  price_r : ∀ {q}, InTune (k-2) q (AFlat h) → InTune k q r ∧ InTune (k-2) q (lap r)

class FlatRemainderTheory : Prop where
  split : ∀ [Zoom] {p k} {h : Ten}, 0 ≤ p → Note p k h →
    (∀ x ∈ punctured, (h x).IsSymm) → (∀ x ∈ punctured, EvenAt h x) →
    ∃ X r d, FlatRemainder p k h X r d

  note_AFlat : ∀ [Zoom] {p k} {h : Ten}, Note p k h → 0 ≤ p →
    Note p (k-2) (AFlat h)
  note_LFlat : ∀ [Zoom] {p k} {X : Vec}, Note p k X → 0 ≤ p →
    Note p (k-1) (LFlat X)

  top_A : ∀ [Zoom] {w p T k} {h : Ten} {P : Pilot}, Ear w p T k h → Tuned w p T → Okay P w →
    Set.EqOn (Ear.top T (k-2) (A P h)) (AFlat (Ear.top T k h)) punctured
  top_L : ∀ [Zoom] {w p T k} {X : Vec} {P : Pilot}, Ear w p T k X → Tuned w p T → Okay P w →
    Set.EqOn (Ear.top T (k-1) (L P X)) (LFlat (Ear.top T k X)) punctured
  top_symm : ∀ [Zoom] {w p T k} {h : Ten}, Ear w p T k h → Tuned w p T →
    (∀ x ∈ extAF w, (h x).IsSymm) → ∀ x ∈ punctured, (Ear.top T k h x).IsSymm
  top_even : ∀ [Zoom] {w p T k} {h : Ten}, Ear w p T k h → Tuned w p T →
    (∀ x ∈ extAF w, EvenAt h x) → ∀ x ∈ punctured, EvenAt (Ear.top T k h) x

end SS
end

namespace Note
alias aFlat := SS.FlatRemainderTheory.note_AFlat
alias lFlat := SS.FlatRemainderTheory.note_LFlat
end Note

namespace Ear
export SS.FlatRemainderTheory (top_A top_L top_symm top_even)
end Ear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
