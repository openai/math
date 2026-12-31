module

public import OAI.MathematicalPhysics.NewtonianGravity.Recedes
public import OAI.MathematicalPhysics.NewtonianGravity.MainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Admissible
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Statements of the main results of Paper I

* `OAI.MathematicalPhysics.NewtonianGravity.One.Thresholds` (Theorem 1.1, with minor strengthenings)
* `OAI.MathematicalPhysics.NewtonianGravity.One.Support` (Theorem A)
* `OAI.MathematicalPhysics.NewtonianGravity.One.Realization` (Theorem B)

Their common setting is §1.1: labeled bodies, positive masses, units with total mass and
gravitational constant one, ordinary unregularized dynamics, any of the volumes listed there.
Moreover, as in the remark after Theorem A we also include laboratory binary joints and
nonempty centered binary joints with nonzero angular momentum (`Mass.Admissible`).

`Exclusions` breaks out the upper bounds in Theorem A and negative results in Theorem 1.1.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open MeasureTheory Set

section

variable {n d : ℕ} (m : Mass (Fin n)) (l : Level d)

/-- Upper bounds on the outcomes. -/
structure ExclusionsAt : Prop where
  ae_classified : ∀ᵐ z ∂m.vol l, ∀ s, m.Classified s z
  ae_allowed : ∀ᵐ z ∂m.vol l, m.outcomePair z ∈ allowed n d ×ˢ allowed n d
  ae_complete : n ≤ 5 → ∀ᵐ z ∂m.vol l, ∀ s, (m.vf d).life s z = ⊤
  ae_normal : n ≤ 4 → ∀ᵐ z ∂m.vol l, ∀ s, m.Normal s z

structure ThresholdsAt : Prop extends ExclusionsAt m l where
  pos_explosive : 6 ≤ n → ∀ s (a b : ℝ), 0 ≤ a → a < b →
    0 < m.vol l {z | m.Explosive s z ∧ ((m.vf d).life s z).toReal ∈ Ioo a b}
  pos_super : 5 ≤ n → 0 < m.vol l {z | ∀ s, m.Super s z}
  pos_normal : 0 < m.vol l {z | ∀ s, m.Normal s z}

structure SupportAt : Prop extends ExclusionsAt m l where
  support_eq : ∀ (μ : Measure (Phase (Fin n) d)), μ ≪ m.vol l → m.vol l ≪ μ →
    (μ.map m.outcomePair).support = allowed n d ×ˢ allowed n d

def RealizationAt : Prop :=
  ∀ p q : Prescription, p.Valid n d → q.Valid n d →
    m.vol l {z | p.Holds m .past z ∧ q.Holds m .future z} = ⊤

end

def Exclusions : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)} {l : Level d},
    2 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 → m.Admissible l →
      ExclusionsAt m l

/-- Theorem 1.1. For explosion one can in fact prescribe any positive interval; for
superhyperbolic motion one can get that behavior both forward and backward. -/
def Thresholds : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)} {l : Level d},
    2 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 → m.Admissible l →
      ThresholdsAt m l

/-- Theorem A (support asserted under any equivalent measure). -/
def Support : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)} {l : Level d},
    2 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 → m.Admissible l →
      SupportAt m l

/-- Theorem B, including the extension for approximation-computable powers. -/
def Realization : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)} (l : Level d),
    3 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 →
      RealizationAt m l

/-! ### Strengthening of Theorem B -/

def Prescription.Succeeds {ι : Type} [Fintype ι] {d : ℕ} (p : Prescription)
    (m : Mass ι) (s : Side) (ε : ℝ) (ij : ShrinkingPair ι) (x : Phase ι d) : Prop :=
  p.Holds m s x ∧ (p ≠ .normal → Recedes m s ε ij x)

def StrongRealizationAt {n d : ℕ} (m : Mass (Fin n)) (l : Level d) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) 1, ∀ p q : Prescription, p.Valid n d → q.Valid n d →
    m.vol l {z | ∃ ij, p.Succeeds m .past ε ij z ∧ q.Succeeds m .future ε ij z} = ⊤

/-- Theorem B with recession and shrinking-pair properties at all anomalous ends.
When both ends are anomalous, the same pair works. -/
def StrongRealization : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)} (l : Level d),
    3 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 →
      StrongRealizationAt m l

/-- Interface from the construction: realization at centered joint levels with at least the
past end anomalous. -/
def AnomalousStrong : Prop :=
  ∀ {n d : ℕ} {m : Mass (Fin n)}, ∀ ε ∈ Ioo (0:ℝ) 1, ∀ (e : ℝ) (j : Biv d),
    5 ≤ n → d = 2 ∨ d = 3 → m.Pos → m.total = 1 →
    ∀ p q : Prescription, p.Valid n d → q.Valid n d → p ≠ .normal →
      m.vol (.joint e j) {z | ∃ ij, p.Succeeds m .past ε ij z ∧ q.Succeeds m .future ε ij z} = ⊤

end OAI.MathematicalPhysics.NewtonianGravity.One
