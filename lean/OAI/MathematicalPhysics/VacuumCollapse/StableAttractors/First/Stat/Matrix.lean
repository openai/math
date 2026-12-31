module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# White estimates: definitions

See D5 in V. Matrices are raw functions with input label first.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

variable {A B C P : Type}

/-- Root-sum-squares of norms. -/
def rss {ι E : Type*} [Fintype ι] [Norm E] (x : ι → E) : ℝ :=
  Real.sqrt (∑ i, ‖x i‖ ^ 2)

/-- Matrix applied to vector. -/
def act [Fintype A] (m : A → B → ℂ) (x : A → ℂ) (b : B) : ℂ :=
  ∑ a, x a * m a b

/-- Matrix composition, first m then n. -/
def thenM [Fintype B] (m : A → B → ℂ) (n : B → C → ℂ) (a : A) (c : C) : ℂ :=
  ∑ b, m a b * n b c

variable [Fintype A] [Fintype B]

/-- Frobenius norm. -/
def hs (m : A → B → ℂ) : ℝ := rss (fun a ↦ rss (m a))

/-- Operator norm. -/
def op (m : A → B → ℂ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ x, rss (act m x) ≤ c * rss x}

/-- White bound via common Hilbert space feature vectors.
Think `p` = adaptive input and `a` = noise ports.
The feature carries all dependence on p. -/
def WW (c : ℝ) (m : P → A → B → ℂ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι) (u : P → ι → ℂ) (T : ι × A → B → ℂ),
    (∀ p, rss (u p) ≤ 1) ∧ op T ≤ c ∧
    ∀ p a b, m p a b = ∑ i, u p i * T (i, a) b

/-- Matrix white bound in powers. -/
def White (N : Scale) (d : ℝ) {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    (m : ℋ (P → A → B → ℂ)) : Prop :=
  ∀ e : ℝ, d < e → Ev (WW (N.val ^ e) m)

/-- Labels have polynomially bounded cardinality. -/
def Few (N : Scale) (ι : ℋ Type) [∀ [Cur], Fintype ι] : Prop :=
  N.Modt (fun [_i : Cur] ↦ (Fintype.card ι : ℝ))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
