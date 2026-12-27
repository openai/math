module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.SpanningRefAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline.Formal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
open _root_.CategoryTheory CategoryTheory _root_.CategoryTheory.Limits CategoryTheory.Limits

open Raw Common Selmer Spanning

variable {K : Type} [Field K] [NumberField K] [Places K]
  {A : AV K} {p : Nat.Primes}

theorem Spanning.certificates {r : Ref K}
    {C : Type*} [Category* C] [Abelian C]
    (D : Screen (sequences A p r) C) :
    Certificates D := by
  have := A.mordellWeil K
  have := A.sha_finite
  exact ⟨fun _ x => D.certificate x, fun _ x => D.negative x, D.delay⟩

namespace Headline

variable {S : Finset Nat.Primes}
  (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
  (r : Ref K)
  {C : P4.Context} (D : Sheet C) {J : Finset ℝ}
  (ready : Ready A p S)
  (live : (J : Set ℝ) ⊆ C.model.axes)
  (axes : 2 ≤ J.card)
  (codes : ∀ n, (ready.kummer n r).Codes)

/-- Certificate criteria in the actual geometric setting. -/
theorem certificates :
    Certificates (actual
      (geographic_comparison i ready.unram r ready.two D live (nonempty axes)) axes ready codes) :=
  Spanning.certificates _

/-- Certificate criteria in the formal geometric setting. -/
theorem certificatesF :
    Certificates (Spanning.formal ready
      (geographic_fcomparison i ready.unram r ready.two D live (nonempty axes)) axes codes) :=
  Spanning.certificates _

end Headline
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
