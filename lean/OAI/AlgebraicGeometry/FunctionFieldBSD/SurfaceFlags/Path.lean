module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Map
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Point
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Panel

variable {k : Type} [Field k] {d : ℕ}

/--
One-parameter family specializing to P.
`τ` a global parameter on the affine base cutting out the distinguished point.
-/
structure Path (P : Panel k d) where
  B : Scheme.{0}
  β : B ⟶ Sp k
  affine : IsAffine B
  smooth : SmoothOfRelativeDimension 1 β
  τ : B.Raw
  reg_τ : (1 : B.Line).Reg τ
  regular_τ (s : B) : IsRegular (τ s)
  b : Sp k ⟶ B
  b_β : b ≫ β = 𝟙 _
  hyp_b : b.IsHypersurface τ
  X : Scheme.{0}
  π : X ⟶ B
  F : BFlag X
  split : F.Split π d
  proper : IsProper π
  i : P.X ⟶ X
  special : IsPullback i P.π π b
  pull_i : F.pull i = P.F

namespace Path

variable {P : Panel k d} (R : P.Path)

/-- Parameter on the path's total space. -/
abbrev t := R.π.rawMap R.τ

theorem reg_t : (1 : R.X.Line).Reg R.t := by
  simpa using R.reg_τ.pull R.π

theorem hyp_i : R.i.IsHypersurface R.t := R.hyp_b.pull R.special.flip

abbrev Jet (j : ℕ) := R.X.thick R.t j
abbrev jetι (j : ℕ) : R.Jet j ⟶ R.X := R.X.thickι R.t j
abbrev Base (j : ℕ) := R.B.thick R.τ j
abbrev baseι (j : ℕ) : R.Base j ⟶ R.B := R.B.thickι R.τ j

def jetπ (j : ℕ) : R.Jet j ⟶ R.Base j :=
  R.π.cutMap (by rw [map_pow]; intro; exact dvd_refl _)

abbrev jetSp (j : ℕ) : R.Jet j ⟶ Sp k := R.jetι j ≫ R.π ≫ R.β

abbrev jetF (j : ℕ) : BFlag (R.Jet j) := R.F.pull (R.jetι j)

variable {j : ℕ}

def closed (hj : 0 < j) : P.X ⟶ R.Jet j :=
  R.X.cutLift R.i (by rw [map_pow, R.hyp_i.eq_zero, zero_pow hj.ne'])

@[reassoc (attr := simp)]
theorem closed_jetι (hj : 0 < j) :
    R.closed hj ≫ R.jetι j = R.i := R.X.cutLift_ι ..

@[reassoc (attr := simp)]
theorem closed_jetSp (hj : 0 < j) :
    R.closed hj ≫ R.jetSp j = P.π := by
  rw [jetSp, closed_jetι_assoc, ← Category.assoc, R.special.w, Category.assoc, R.b_β,
    Category.comp_id]

theorem pull_closed (hj : 0 < j) : (R.jetF j).pull (R.closed hj) = P.F := by
  rw [jetF, ← BFlag.pull_comp, closed_jetι, pull_i]

abbrev closedD (hj : 0 < j) (m : ℕ) : P.D m ⟶ (R.jetF j).D m :=
  BFlag.mapD (R.pull_closed hj) m

abbrev point (hj : 0 < j) (b : BFlag.Mark d) : R.Jet j :=
  R.closed hj (P.point b)

abbrev pointD {m : ℕ} (hj : 0 < j) (hm : 0 < m) (b : BFlag.Mark d) : (R.jetF j).D m :=
  R.closedD hj m (P.pointD hm b)

end Path
end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
