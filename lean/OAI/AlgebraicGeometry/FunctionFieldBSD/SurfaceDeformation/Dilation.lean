module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Path

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Compact-base dilation family. -/
structure Dilation (k : Type) [Field k] (d : ℕ) where
  B : Scheme.{0}
  β : B ⟶ Sp k
  integral : IsIntegral B
  smooth : SmoothOfRelativeDimension 1 β
  dim : Order.krullDim B = 1
  projective : IsProjective β
  Δ : B.Line
  δ : B.Raw
  reg_δ : Δ.Reg δ
  nonneg : 0 ≤ Δ.degree β
  X : Scheme.{0}
  ample : ∃ L : X.Line, L.IsAmple
  π : X ⟶ B
  F : BFlag X
  over : F.Over π d
  ratio : F.H / F.Hx = π.lineMap Δ

namespace Dilation

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d}

/-- Identification of jet fibers in the compact family with those of the path. -/
structure Eval (L : Dilation k d) (R : P.Path) where
  b : Sp k ⟶ L.B
  b_β : b ≫ L.β = 𝟙 _
  line : L.B.Line
  degree : line.degree L.β = 1
  t : L.B.Raw
  reg_t : line.Reg t
  regular_t (s : L.B) : IsRegular (t s)
  hyp : b.IsHypersurface t
  fiber : P.X ⟶ L.X
  square : IsPullback fiber P.π L.π b
  flag_fiber : L.F.pull fiber = P.F
  jet (j : ℕ) : R.Jet j ⟶ L.X
  jet_sp (j : ℕ) : jet j ≫ L.π ≫ L.β = R.jetSp j
  flag (j : ℕ) : L.F.pull (jet j) = R.jetF j
  δ (j : ℕ) : (jet j).rawMap (L.π.rawMap L.δ) = 1
  cut (j : ℕ) : (jet j).IsHypersurface (L.π.rawMap t ^ j)
  compatible {i j} (h : i ≤ j) : R.X.thickIncl R.t h ≫ jet j = jet i
  closed {j} (hj : 0 < j) : R.closed hj ≫ jet j = fiber

abbrev Eval.point {L : Dilation k d} {R : P.Path} (E : L.Eval R) : L.B :=
  E.b (IsLocalRing.closedPoint k)

/-- Evaluation locations for one long jet against several short jets. -/
structure Travel (L : Dilation k d) (A : Panel k d) (R : P.Path) (c : ℕ) where
  path : A.Path
  φ : L.Eval path
  e : ℕ
  pos : 0 < e
  σ : Fin e → L.Eval R
  injective : Function.Injective fun i => (σ i).point
  bound : L.Δ.degree L.β ≤ (c : ℤ) * e

end Dilation
end OAI.AlgebraicGeometry.FunctionFieldBSD
