module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteLocal
public import OAI.NumberTheory.Langlands.Base.Basic

/-! Ordinary jets: finite-place interface. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

open ArithmeticIntersections Toric

/-- Filling for distinct reductions, and containment at contacting sites. -/
structure Local (B : Base) {w : ℝ} (H : HB B.R w) : Prop where
  fill {F : LField} (v : FinPlace F) (a b : ℝ) {ι : Type} [Fintype ι]
      (P : ι → Site) (t : ι → ℝ) :
    (∀ i, (P i).Over F) →
    (Pairwise fun i j => Site.dist v (P i) (P j) = 1) →
    (∀ i, 0 ≤ t i) → ∑ i, t i = w →
    Finset.univ.sup (fun i =>
      (B.place F v.toPlace).canSpec.sp a b H.E (H.pkt (P i) (t i))) = ⊤
  contact {F : LField} (v : FinPlace F) {a b : ℝ} {P Q : Site} {z z' : ℝ}
      (hp : P.Over F) (hq : Q.Over F)
      (hz : 0 ≤ z) (hord : z ≤ z') (hz' : z' ≤ w)
      (h : b - a ≤ (z' - z) * Site.contact v P Q) :
    (B.place F v.toPlace).canSpec.sp a b H.E (H.pkt P z) ≤
      (B.place F v.toPlace).canSpec.sp a b H.E (H.pkt Q z')

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB
