module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open CategoryTheory Limits
open SharedCat FM
open Filter
open scoped Topology ENNReal

variable {C : Type*} [Category C] [Abelian C]

/-- The S,R paired lists each carry a copy of the target complex.
Each of the probe operators is compatible (because of disjoint axes).
The equations all come from formal matrix identities. -/
structure Scanner (X : Test C) where
  S : Test C
  R : Test C
  T : S.Hom S
  U : R.X₂ ⟶ R.X₂
  h : X.Hom S
  Δ : S.Hom R
  α : X.Hom R
  p : X.Hom X
  comm : T.f₂ ≫ Δ.f₂ = Δ.f₂ ≫ U
  delta_h : h.f₂ ≫ Δ.f₂ = α.f₂ ≫ miss U

variable {X Y : Test C}

/-- Existence of the detection certificate and its homotopies. -/
def Scanner.Certified (s : Scanner X) : Prop :=
  ∃ (r : s.R.X₂ ⟶ X.X₂) (H : X.X₂ ⟶ X.X₁) (K : X.X₃ ⟶ X.X₂)
    (L : s.S.X₂ ⟶ X.X₁) (M : s.S.X₃ ⟶ X.X₂),
    (s.α.f₂ ≫ r) - (s.p.f₂ ≫ X.P₂) = (H ≫ X.d) + (X.e ≫ K) ∧
    s.Δ.f₂ ≫ r = (L ≫ X.d) + (s.S.e ≫ M)

section Read

variable {X Y S R : C}

/-- Mask property in the first degree. `Q` denotes 1−T. An input `x` lost by
`q` is permitted (fixed by `p`) after masking, and its masked version admits
a solution. In the application, `m` truncates the target list, keeping a
finite initial segment. -/
def Responds (q : X ⟶ Y) (Q : S ⟶ S) (h : X ⟶ S)
    (p : X ⟶ X) (Δ : S ⟶ R) (α : X ⟶ R) (m : X ⟶ X) : Prop :=
  ∀ {Z : C} (x : Z ⟶ X), (∀ t, ap q (ap x t) = 0) → ∃ b : Z ⟶ S, ∀ t,
    ap p (ap m (ap x t)) = ap m (ap x t) ∧
    ap Q (ap b t) = ap h (ap m (ap x t)) ∧
    ap Δ (ap b t) = ap α (ap m (ap x t))

/-- Mask property in the second degree (again, truncate on the target list).
This predicts the masked value of any solution for an input lost by `q`.
It solves for the masked right hand side whether there is a full solution
or not. -/
def Predicts (q : X ⟶ Y) (Q : S ⟶ S) (h : X ⟶ S) (m : S ⟶ S) : Prop :=
  ∀ {Z : C} (x : Z ⟶ X), (∀ t, ap q (ap x t) = 0) → ∃ b : Z ⟶ S, ∀ t,
    ap Q (ap b t) = ap m (ap h (ap x t)) ∧
    ∀ z, ap Q z = ap h (ap x t) → ap m z = ap b t

end Read

/-- Assumptions of our detection lemma. All the mono hypotheses come
from flatness (positive delay). Two more estimates from flatness:
cokernel lengths tend to zero for the tail variants, given here by
truncating on the right (on inputs). -/
structure Setup (L : Len C ℝ≥0∞) (s : Scanner X) (q : X.Hom Y) where
  epi_f₁ : Epi q.f₁
  certified : s.Certified
  mono_X : Mono (miss X.P₂)
  mono_S : Mono (miss (s.S.P₃ ≫ s.T.f₃))
  mono_R : Mono (miss (s.R.P₂ ≫ s.U))
  /- trimming b -/
  m : ℕ → (X.X₁ ⟶ X.X₁)
  m' : ℕ → (Y.X₁ ⟶ Y.X₁)
  naturality_m (l) : m l ≫ q.f₁ = q.f₁ ≫ m' l
  responds (l) : Responds q.f₁ (miss s.T.f₁) s.h.f₁ s.p.f₁ s.Δ.f₁ s.α.f₁ (m l)
  mono_m' (l) : Mono (miss (miss (m' l) ≫ Y.P₁))
  tail_X : Tendsto (fun l ↦ L (cokernel (miss (miss (m l) ≫ X.P₁)))) atTop (𝓝 0)
  /- solving on paired lists -/
  n : ℕ → (s.S.X₂ ⟶ s.S.X₂)
  comm_n (l) : n l ≫ s.T.f₂ = s.T.f₂ ≫ n l
  predicts (l) : Predicts q.f₂ (miss s.T.f₂) s.h.f₂ (n l)
  mono_n (l) : Mono (miss (miss (n l) ≫ s.S.P₂ ≫ s.T.f₂))
  tail_S : Tendsto (fun l ↦ L (cokernel (miss (miss (n l) ≫ s.S.P₂ ≫ s.T.f₂))))
    atTop (𝓝 0)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
