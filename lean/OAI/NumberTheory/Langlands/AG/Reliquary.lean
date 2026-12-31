module

public import OAI.NumberTheory.Langlands.AG.Branch.Grounded.Ground
public import OAI.NumberTheory.Langlands.AG.Pick
public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.GComparison
public import OAI.NumberTheory.Langlands.AG.SmoothModel
public import OAI.NumberTheory.Langlands.AG.Homogeneous

/-!
# Comparing a branch to its ordinary model

We connect them in a common diagram, compatibly with operations and certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Reliquary
open _root_.CategoryTheory Space

variable {k : Type} [Field k]

/-- A branch and a classifier. -/
structure Port (X : Space k) where
  Z : Space k
  E : Space k
  f : Z ⟶ X
  i : Z ⟶ E
  q : E ⟶ X
  classified : IsClassifier f i q

variable {X X' : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p]

abbrev Port.support (A : Port X) : Set A.E.Pt :=
  Set.range (ptMap A.i)

/--
A PE comparison of branches, through the pullback M of the second branch;
the classifier of the first branch is the pulled classifier, with same support.
-/
structure Leg (A : Port X) (B : Port X') (h : X ⟶ X') where
  v : A.E ⟶ B.E
  classifier_sq : IsPullback v A.q B.q h
  M : Space k
  a : M ⟶ B.Z
  i : M ⟶ A.E
  f : M ⟶ X
  classified : IsClassifier f i A.q
  mark_sq : IsPullback a i B.i v
  branch_sq : IsPullback a f B.f h
  support : Set.range (ptMap i) = A.support
  support_preimage : ptMap v ⁻¹' B.support = A.support
  m : A.Z ⟶ M
  mark_eq : m ≫ i = A.i
  branch_eq : m ≫ f = A.f
  m_pe : PerfectEquiv p m
  h_pe : PerfectEquiv p h
  ma_pe : PerfectEquiv p (m ≫ a)

variable {p} {A : Port X} {B : Port X'} {h : X ⟶ X'}
variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]

namespace Port

variable (A)

/-- A total-charge certificate for a picked operation. -/
def Certifies (H : WK A.support) (α : Op A.f) : Prop :=
  charge A.i A.support H = α.pick A.classified.w

/-- A port over a good space. Includes the safety conditions and that
every WK class certifies a unique operation. -/
structure Sound : Prop where
  good : Good X
  source : Good A.Z
  proper : BProper A.f
  mark : Carries A.i A.support
  certifies (H : WK A.support) : ∃! α, A.Certifies H α

/-- Every operation has a unique certificate. -/
def Complete : Prop :=
  ∀ α : Op A.f, ∃! H, A.Certifies H α

/-- The model is an ordinary branch and every operation has a corresponding ξ. -/
structure Ordinary : Prop extends A.Sound where
  qp : QP A.Z
  reduced : Reduced A.Z
  complete : A.Complete
  character (α : Op A.f) :
    letI := good
    ∃! ξ, α.eval (rrClass X) = G.rr A.Z ξ

end Port

/-- Action compatibility on all tests related by PE. -/
def Acts (L : Leg p A B h) (e : Op A.f ≃ₗ[ℚ] Op B.f) : Prop :=
  ∀ {Y Y' W W' : Space k} [Good Y] [Good Y']
    {t : Y ⟶ X} {t' : Y' ⟶ X'}
    {a : W ⟶ A.Z} {b : W ⟶ Y} {a' : W' ⟶ B.Z} {b' : W' ⟶ Y'}
    (q : IsPullback a b A.f t) (q' : IsPullback a' b' B.f t')
    {g : Y ⟶ Y'},
    PerfectEquiv p g → g ≫ t' = t ≫ h →
      ∃ d : W ⟶ W', d ≫ a' = a ≫ L.m ≫ L.a ∧ d ≫ b' = b ≫ g ∧
        Good W ∧ Good W' ∧ BEquiv g ∧ PerfectEquiv p d ∧ BEquiv d ∧
        ∀ α y, (e α).act q' (push g y) = push d (α.act q y)

/-- Transport along the leg matches actions, grades, the push/base identification
and certificates. -/
structure Transport (L : Leg p A B h) (e : Op A.f ≃ₗ[ℚ] Op B.f) : Prop where
  good : Good L.M
  proper : BProper L.f
  m_equiv : BEquiv L.m
  acts : Acts L e
  part (α d) : e (α.part d) = (e α).part d
  push_base (α β) :
    e α = β ↔ α.post L.m L.branch_eq = β.base L.branch_sq
  certificate (α H) :
    B.Certifies H (e α) ↔
    A.Certifies (WK.pull L.v L.support_preimage.le H) α

variable (p k) [PerfectRing k p]

/-- Given a smooth model X₀ of X and a port A over X, there is a
reduced ordinary port B over X₀ with a common comparison C through the perfection,
including transport and compatibility of certificates. -/
def Capsule : Prop :=
  ∀ (X X₀ : Space k) [Zariski X] [QP X₀] {d : ℕ},
    Smooth (toPt X₀) → PureDim X₀ d →
    ∀ h : X₀.perfection p ⟶ X, PerfectEquiv p h →
    ∀ A : Port X,
      A.Sound ∧ (PerfectLocal p X → A.Complete) ∧
      ∃ (B : Port X₀) (C : Port (X₀.perfection p)),
        B.Ordinary ∧ C.Sound ∧ C.Complete ∧
        (∃ (L : Leg p C A h) (e : Op C.f ≃ₗ[ℚ] Op A.f), Transport L e) ∧
        (∃ (R : Leg p C B (perfection.proj p X₀)) (e : Op C.f ≃ₗ[ℚ] Op B.f),
          Transport R e)

end OAI.NumberTheory.Langlands.AG.Reliquary
