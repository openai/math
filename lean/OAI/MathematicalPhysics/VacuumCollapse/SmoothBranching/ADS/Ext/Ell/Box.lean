module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Hull

/-!
# Packing sources

Representing K sources by raw real ones; criteria to buy real Hölder bounds.
The solver parameters a, Λ are not needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open ZoomCalc Ultra
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable [Zoom]

/-- Clearance for representation with support in W. -/
def Clear (U : Set (KV 4)) (W : Hy (Set (V 4))) : Prop :=
  ∃ p : ℝ, ∀ x ∈ hull (fun [UIdx] => Wᶜ), Disjoint (disc p x) U

structure MatchesM (S : KFieldM) (Sr : Hy FieldM) : Prop where
  source : Ev (SourceM Sr)
  models : ModelsOn S Sr Set.univ
  tame : TameZ Sr (Set.univ : Set (KV 4))

structure MatchesV (H : KFieldV) (Hr : Hy FieldV) : Prop where
  source : Ev (SourceV Hr)
  models : ModelsOn H Hr Set.univ
  tame : TameZ Hr (Set.univ : Set (KV 4))

end

section

variable [Zoom]
variable {A E : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Reps A E] [RepsCart A E]

/-- Purchase real Hölder bounds for data supported in sourceAnn,
paying α times bandwidth w in price. -/
structure BuyY (α w : ℝ) (h : K) (hr : Hy ℝ)
    (f : KV 4 → A) (fr : Hy (V 4 → E)) : Prop where
  y {p : ℝ} : KY h p f → ∃ C : Hy ℝ, C ≲[thin] stepR (p - α*w) ∧ Ev (Y α hr C fr)
  y1 {p : ℝ} : KY1 h p f → ∃ C : Hy ℝ, C ≲[thin] stepR (p - α*w) ∧ Ev (Y1 α hr C fr)
  x {p : ℝ} : KX h p f → ∃ C : Hy ℝ, C ≲[thin] stepR (p - α*w) ∧ Ev (X α hr C fr)

end

class BoxTheory : Prop where
  buy [Zoom] {A E : Type}
      [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [Reps A E] [RepsCart A E]
      {f : KV 4 → A} {fr : Hy (V 4 → E)} {w : ℝ} :
    ModelsOn f fr Set.univ → TameZ fr (Set.univ : Set (KV 4)) →
    Ev (ContDiff ℝ ∞ fr ∧ (∀ x, Ax.StationaryAt fr x) ∧
      Function.support fr ⊆ sourceAnn) →
    (∀ x, Hol f (disc w x)) →
    ∀ {α : ℝ} {h : K} {hr : Hy ℝ},
      Reads h hr → 0 < h → h ≤ 1 → Low w h → 0 < α → α ≤ 1 → BuyY α w h hr f fr

  makeM [Zoom] {w : ℝ} {S : KFieldM} :
    KSourceM w S → ∃ Sr, MatchesM S Sr
  makeV [Zoom] {w : ℝ} {H : KFieldV} :
    KSourceV w H → ∃ Hr, MatchesV H Hr

  makeM_clear [Zoom] {w : ℝ} {S : KFieldM} {W : Hy (Set (V 4))} :
    KSourceM w S → Ev (Region W) → Clear (Function.support S) W →
    ∃ Sr : Hy FieldM, MatchesM S Sr ∧ Ev (Function.support Sr ⊆ W)
  makeV_clear [Zoom] {w : ℝ} {H : KFieldV} {W : Hy (Set (V 4))} :
    KSourceV w H → Ev (Region W) → Clear (Function.support H) W →
    ∃ Hr : Hy FieldV, MatchesV H Hr ∧ Ev (Function.support Hr ⊆ W)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
