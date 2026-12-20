module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet

/-! A high Frobenius factors through the closed surface. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Path

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

variable {j : ℕ} (hj : 0 < j) (a : ℕ) (ha : j ≤ ringChar k ^ a)

lemma exists_retreat (ha : j ≤ p ^ a) :
    ∃ u, u ≫ R.closed hj = (R.Jet j).iterateFrobenius p ((R.jetSp j).charP p) a := by
  apply (R.hyp_closed hj).lift
  rw [Scheme.iterateFrobenius_rawMap]
  apply pow_eq_zero_of_le ha
  rw [jetT, ←map_pow]
  exact (R.hyp_jetι j).eq_zero

def retreat (hj : 0 < j) (a : ℕ) (ha : j ≤ p ^ a) : R.Jet j ⟶ P.X :=
  (R.exists_retreat hj a ha).choose

@[reassoc] lemma retreat_closed :
    R.retreat hj a ha ≫ R.closed hj =
      (R.Jet j).iterateFrobenius p ((R.jetSp j).charP p) a :=
  (R.exists_retreat hj a ha).choose_spec

@[reassoc] lemma closed_retreat :
    R.closed hj ≫ R.retreat hj a ha =
      P.X.iterateFrobenius p (P.π.charP p) a := by
  rw [← cancel_mono (R.closed hj), Category.assoc, retreat_closed]
  exact Scheme.iterateFrobenius_naturality ..

instance : IsAffineHom (R.retreat hj a ha) := by
  have : IsAffineHom (R.retreat hj a ha ≫ R.closed hj) := by
    rw [retreat_closed]
    constructor; intro U h; exact h
  exact IsAffineHom.of_comp _ (R.closed hj)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel.Path
