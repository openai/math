module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-!
# Standard wall representations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep

open Sheet

variable {C : Sheet} {J : Type}

section Standard

variable [C.Length] (W : WallRep C J)

/-- Standard determinant wall system on axes `s` in a rank category.
The flag `rw` selects real vs. rational widths; rays stay rational. -/
structure IsStd (s : Finset ℕ) (rw : Bool) (c : ℝ) : Prop where
  laws : W.Laws (.axes s rw)
  cover : W.Cover (.axes s rw)
  rk {A} : (WallDom.axes s rw).Valid A → (W.X A).rk = c * (A.restr s).detP

/-- Rational widths and thicknesses. -/
abbrev IsRat (s : Finset ℕ) (c : ℝ) : Prop :=
  W.IsStd s false c

/-- Real widths and thicknesses. -/
abbrev IsReal (s : Finset ℕ) (c : ℝ) : Prop :=
  W.IsStd s true c

end Standard

/-- More generally: determinant wall system in any domain,
with a length possibly defined just on a subcategory.
When using, have separate hypotheses ensuring
valid widths and rays supported on `s`. -/
structure IsDet (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen)
    (s : Finset ℕ) (c : ℝ) : Prop where
  laws : W.Laws D
  cover : W.Cover D
  isLocal : W.IsLocal D ℓ
  len {A} : D.Valid A → ℓ.obj (W.X A) = c * (A.restr s).detP

section Triangle

variable (W : WallRep C ℤ)

/-- Width used in the triangle incidence axiom. Identity on the other axes. -/
def triWidth (s : Finset ℕ) (i j : ℕ) : HMat ℕ :=
  HMat.diagId s + (3 : ℝ) • HMat.diagId {i,j}

/-- A single orientation and target width for the triangle incidence. -/
def TriangleAt (i j : ℕ) (A : HMat ℕ) : Prop :=
  ∀ (k : ℤ) ⦃t⦄, RatReal t → 0 < t → t < 1 →
    W.im ⟨QMat.unitRow i + QMat.unitRow j, 0, 1⟩ A ≤
      W.im ⟨QMat.unitRow i, k, t⟩ A ⊔ W.im ⟨QMat.unitRow j, -k, 1-t⟩ A

def Triangle (s : Finset ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ s → j ∈ s → i ≠ j → W.TriangleAt i j (triWidth s i j)

end Triangle

end OAI.NumberTheory.BSD.RADCOM.WallRep
