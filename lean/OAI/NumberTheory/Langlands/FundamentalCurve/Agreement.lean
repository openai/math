module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSaturationAPI
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Elastic

/-! # Mode sums and the tape form

The final tape clause of `fc:ht:quaternion`. We give both complex
coordinates of the quaternionic pairing; in particular the result
specifies it even if realized by a redundant mark list. Here the range
of the list can mean complex span (so includes the case of a sum of modes
contained even in the real span).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED Renewal
open scoped InnerProductSpace

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {close : Bool}

/-- Sum of all (entire) real modes contained in a subspace. We use a real
mode in the sense of the pair of conjugate complex isotypic spaces. -/
def coveredModes (V : HilbRep (TimeGroup G)) (W : Submodule ℂ V) : Submodule ℂ V :=
  ⨆ p, ⨆ (_ : V.mode p ⊔ V.mode p.dual ≤ W), V.mode p ⊔ V.mode p.dual

variable {d : Type} [Fintype d]

structure Agrees (F : Parade P L G d)
    (m : PrimeMotion P G) (s : Scalar R)
    (v : (d → ℂ) →ₗ[ℂ] m.height s close) (w : ℝ) : Prop where
  gram (x y) : vgram (F.domain w) (F.T w) x y = ⟪v y, v x⟫_ℂ
  elastic : Elastic v (s.vomega (F.domain w) (F.T w))
  skew (x y) :
    s.vomega (F.domain w) (F.T w) x y = - s.vomega (F.domain w) (F.T w) y x
  omega {x y} :
    (v x ∈ coveredModes (m.heightRep s close) (LinearMap.range v) ∨
      v y ∈ coveredModes (m.heightRep s close) (LinearMap.range v)) →
    s.vomega (F.domain w) (F.T w) x y = s.omega (v x) (v y)

variable {F : Parade P L G d}
  {m : PrimeMotion P G} {s : Scalar R}
  {v : (d → ℂ) →ₗ[ℂ] m.height s close} {w : ℝ}

/-- Tape pairing factors through the span. -/
theorem Agrees.congr (h : Agrees F m s v w) {x y x' y'}
    (hx : v x = v x') (hy : v y = v y') :
    s.vomega (F.domain w) (F.T w) x y = s.vomega (F.domain w) (F.T w) x' y' := by
  rw [h.elastic.eq_left hx, h.skew x', h.elastic.eq_left hy, ← h.skew]

/-- Tape-match clause for a Lie level. -/
def TapeAgreement (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) (close : Bool) : Prop :=
  ∀ ⦃d : Type⦄ [Fintype d] ⦃v : (d → ℂ) →ₗ[ℂ] m.height s close⦄ ⦃F : Parade P L G d⦄,
    F.Realizes l m s v → ∀ ⦃w⦄, 0 < w → Agrees F m s v w

end OAI.NumberTheory.Langlands.FundamentalCurve
