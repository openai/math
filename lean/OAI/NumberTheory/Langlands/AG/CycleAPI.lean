module

public import OAI.NumberTheory.Langlands.AG.Cancel
public import OAI.NumberTheory.Langlands.AG.ChowBasic
public import OAI.NumberTheory.Langlands.AG.Cy.Cycles
public import OAI.NumberTheory.Langlands.AG.Grading

/-!
# Supported cycle classes: API

This is an initial interface to Chow theory which does not even mention
schemes, perfections, divisors or flat maps. It governs cycles,
supports, classes, gradings and proper push on good spaces. In
particular it suffices for **expected dimension** cut calculus.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] {X : Space k}

namespace Cy

/-- Cycle class. -/
def classMap (X : Space k) : Cy X →ₗ[ℚ] CH X :=
  lift (cl X)

@[simp] lemma classMap_gen (x : X.Pt) :
    classMap X (gen x) = cl X x :=
  lift_gen _ _

open Classical in
/-- Representative on a support: class of the cycle in Chow homology
of the indicated closed support.

Use for cycles supported there (`z ∈ Cy.supported s`). -/
def rep (s : Set X.Pt) : Cy X →ₗ[ℚ] CH (locus s) :=
  lift fun x => if h : closure {x} ⊆ s then push (locus.sub h) (ChowBM.germ x) else 0

lemma rep_gen {s : Set X.Pt} {x : X.Pt} (h : closure {x} ⊆ s) :
    rep s (gen x) = push (locus.sub h) (ChowBM.germ x) := by
  simp [rep, h]

end Cy

variable (k)

/-- API assumptions: supported cycle representatives are surjective,
bijective in top degree; proper push positive on point closures that
retain their dimension. -/
class CycleAPI [BMLaws (Space k)] : Prop extends ProperCancel (Space k) where
  bproper_locus {X : Space k} {s : Set X.Pt} :
    IsClosed s → BProper (locus.incl s)
  closedMap {X Y : Space k} [Good Y] {f : X ⟶ Y} :
    BProper f → IsClosedMap (ptMap f)
  proper_of_test {X Y : Space k} {f : X ⟶ Y} :
    (∀ (T U : Space k) [Good T] (u : T ⟶ Y) (v : U ⟶ X) (p : U ⟶ T),
      IsPullback v p f u → BProper p) → BProper f
  t0 (X : Space k) [Good X] : T0Space X.Pt
  dim_finite (X : Space k) [Good X] : dim X ≠ ⊤
  ptMap_le {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) (x : X.Pt) :
    iDim (ptMap f x) ≤ iDim x
  split (X : Space k) [Good X] : SplitGrading (grade X)
  germ_grade {X : Space k} [Good X] (x : X.Pt) :
    ChowBM.germ x ∈ grade _ (iDim x)
  rep_surj {X : Space k} [Good X] {s : Set X.Pt} (hs : IsClosed s)
      {i : ℤ} {w : CH (locus s)} (hw : w ∈ grade _ i) :
    ∃ z ∈ Cy.supported s, z ∈ Cy.graded X i ∧ Cy.rep s z = w
  rep_eq_zero {X : Space k} [Good X] {s : Set X.Pt} (hs : IsClosed s)
      {i : ℤ} (h : s ⊆ dimLE X i)
      {z : Cy X} (hz : z ∈ Cy.supported s) (hi : z ∈ Cy.graded X i) :
    Cy.rep s z = 0 → z = 0
  pos {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} (hf : BProper f)
      {x : X.Pt} (he : iDim (ptMap f x) = iDim x) :
    ∃ r : ℚ, 0 < r ∧ push (locus.ofPt f x) (ChowBM.germ x) = r • ChowBM.germ (ptMap f x)

end OAI.NumberTheory.Langlands.AG
