module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Coefficients

/-!
# Evaluating split connection
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open KaehlerDifferential

variable {A : Type} [CommRing A]

omit [Finite ι] [Fintype n] [DecidableEq n] in
lemma tang_sum [Fintype ι] (ω : Matrix n n Ω[P.A⁄ℚ]) {x : P.A →+* A}
    (v : Ω[P.A⁄ℚ] →ₛₗ[x] A) :
    ω.map v =
      ∑ a : ι, v (P.dx a) • (ω.map (P.dx.coord a)).map x := by
  ext i j
  rw [Matrix.sum_apply]
  change v (ω i j) = ∑ a, v (P.dx a) * x (P.dx.coord a (ω i j))
  conv_lhs => rw [← P.dx.sum_repr (ω i j)]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [mul_comm, LinearMap.map_smulₛₗ]
  rfl

namespace SplitBundle.Match

variable {K : SplitBundle P.A ι n} {s : P.Strip} {V : Coeff s.total.H n} {h : P.A[X]}

lemma conn_tang [Fintype ι] (m : K.Match s V h) {x : s.total.A →+* A}
    (v : Ω[s.total.A⁄ℚ] →ₛₗ[x] A) :
    x (s.ringMap s.poly) • (K.split s V).omega.map v =
      ∑ a, v (s.total.dx a) • (K.num a).map (x.comp s.ringMap) := by
  rw [tang_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [smul_comm]
  congr 1
  refine Eq.trans ?_ (congrArg (·.map x) (m.conn a))
  ext
  exact (map_mul x _ _).symm
