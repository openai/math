module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticCounts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion

/-!
# Coupling the two languages for elliptic curves

For using further zero/count/recovery results with the elliptic results.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Coupler

open CategoryTheory Abelian Taylor Elliptic

structure Charts (K : Type) [Field K] : Prop where
  exists_av (E : WeierstrassCurve K) : E.IsElliptic →
    ∃ A : Points K, A.IsAV ∧ Nonempty (A.CubicChart E)
  unique (A B : Points K) (E : WeierstrassCurve K)
      (s : A.CubicChart E) (t : B.CubicChart E) :
    A.IsAV → B.IsAV → E.IsElliptic →
      ∃! e : A ≅ B, ∀ (F : Type) [Field F] [Algebra K F] (x : A.pts F),
        t.equiv F (e.hom.app _ x) = s.equiv F x
  lie (A : Points K) : A.IsAV → ∀ d, (Nonempty (A.LieBasis d) ↔ d = A.dim)
  dimension (A : Points K) : A.IsAV →
    (A.dim = 1 ↔ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (A.CubicChart E))

/-- Used with A an AV, E elliptic and with chart. -/
structure Together (A : Points ℚ) (E : WeierstrassCurve ℚ) : Prop where
  rank : A.rank = Module.finrank ℤ (MW E)
  L (s : ℂ) : 3/2 < s.re → A.euler.L s = E.LSeries s
  vc (c : WeierstrassCurve.VariableChange ℚ) :
    Nonempty (A.CubicChart (c • E))
  isogeny (B : Points ℚ) (F : WeierstrassCurve ℚ) :
    B.IsAV → F.IsElliptic → Nonempty (B.CubicChart F) →
      (A.Isogenous B ↔ ¬ NoQMap E F)
  counts : Minimal E →
    ∀ W : WeierstrassCurve ℤ, W.baseChange ℚ = E →
      ∀ (p : Nat.Primes) (v : FinitePrime ℚ), q v = p.val →
        A.euler v = pointPolynomial W p ∧
        ∀ j : ℕ, 0 < j → ∀ (k : Type) [Field k], Nat.card k = p.val ^ j →
          A.count v j = Nat.card (W.baseChange k).toAffine.Point
  /-- With `Abelian.Strong` and independence, gives `P.r = A.rank`, `P.B = A.B`. -/
  page : ∃ P,
    Records E P ∧ Completion A P.N P.G ∧ Differentiable ℂ P.L ∧
      ∀ r c, A.euler.HasLeading r c ↔
        (∀ z : ℂ, 1 < z.re → P.L z ≠ 0) ∧ r = P.r ∧ c = P.u 0

structure Theorem : Prop where
  charts (K : Type) [Field K] [CharZero K] : Charts K
  primes : ∃ e : Nat.Primes ≃ FinitePrime ℚ, ∀ p, q (e p) = p.val
  together (A : Points ℚ) (E : WeierstrassCurve ℚ) :
    A.IsAV → E.IsElliptic → Nonempty (A.CubicChart E) → Together A E

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Coupler
