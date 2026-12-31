module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Weight

/-!
# Extreme detection interface

A version of Paper 5 Proposition detec:main useful when systems and
auxiliary data must be chosen before building the tested forms.

* The form is normalized to have deterministic unit-mass row, omitting
  the global constant.
* Bounds are arbitrary pointwise (uniform across tests).
* We relate the two runs by *opposite* lists of log absolute values
  for a matched pair of roots. No individual symmetry of a list is needed.
* The principal lags must be special, satisfying `Returns`.
-/

@[expose] public section

open Filter

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {n : ℕ} {Emb : Type} {d : Lists n Emb}
    {x y : Emb → Fin n → ℂˣ}
    (X : DetOrbit d x) (Y : DetOrbit d y)

abbrev Form := X.V →ₗ[ℂ] Y.V →ₗ[ℂ] ℂ

/-- Transport of a bilinear form. -/
def adv (s : Station d.High) (B : Form X Y) : Form X Y where
  toFun u := (B (X.move (-s.l) u)).comp (Y.move (-s.k))
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma adv_apply (s : Station d.High) (B : Form X Y) (u v) :
    adv X Y s B u v = B (X.move (-s.l) u) (Y.move (-s.k) v) := rfl

lemma adv_zero (B : Form X Y) : adv X Y 0 B = B := by
  ext
  simp [adv_apply, X.move_zero, Y.move_zero]

/-- Arbitrary pointwise costs for the test bounds. -/
abbrev Costs := X.V → Y.V → ℝ

/-- Test-sheet conditions. -/
structure Meets (C : Costs X Y) (T : Finset (Station d.High)) (B : Form X Y) : Prop where
  row : ∀ v, B X.z v = Y.row v
  bound : ∀ s ∈ T, ∀ u v, ‖adv X Y s B u v‖ ≤ C u v

/-- For every finite sheet, can supply some form meeting the conditions.
`X` belongs to `q`, `Y` to `p`. -/
def Testable (p q : ℕ) : Prop :=
  ∃ (C : Costs X Y) (ε : ℝ), 0 < ε ∧
    ∀ (T : Finset (Station d.High)), (∀ s ∈ T, s.Valid p q ε) → ∃ B, Meets X Y C T B

/-- Finite tests can be prescribed to ensure detection. `X` belongs to `q`. -/
def Forcing (p q : ℕ) (u : X.V) : Prop :=
  ∀ (C : Costs X Y) (ε : ℝ), 0 < ε →
    ∀ P : Principal d.High p q, ∀ᶠ k in P.u.f,
      ∃ T : Finset (Station d.High), (∀ s ∈ T, s.Valid p q ε) ∧
      ∀ B, Meets X Y C T B → unitMass d / 2 < ‖adv X Y (P.station k) B u Y.z‖

/-- A successful vector for comparisons with varying p. -/
def Hit (q : ℕ) (u : X.V) : Prop :=
  ∀ (p : ℕ) (_ : 1 < p) {y x' y' : Emb → Fin n → ℂˣ}
    (Y : DetOrbit d y) (X' : DetOrbit d x') (Y' : DetOrbit d y'),
    Opposite x x' → Opposite y y' → Testable Y' X' q p → Forcing X Y p q u

/-- Conclusion of extreme detection. -/
def Detection : Prop :=
  ∀ {n : ℕ} {Emb : Type} {d : Lists n Emb} [Nonempty d.High]
    {x : Emb → Fin n → ℂˣ} (X : DetOrbit d x) (q : ℕ), 1 < q → ∃ u, Hit X q u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
