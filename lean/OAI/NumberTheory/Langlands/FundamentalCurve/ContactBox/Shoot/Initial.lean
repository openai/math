module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Realized.Negative

/-!
# Splitting on raw sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Backdrop] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

open _root_.Filter

theorem basic {I C : Type} [Finite I] [Finite C] (w : Shape I) (v : Magazine C)
    (e : I → Sector m.μ) :
    (m.stands ⟨w,v,e⟩).Basic w v := by
  obtain ⟨u,h⟩ := m.exists_zoom
  have := independent (L := L)
  exact ((m.streaming h).sound w v e).basic

theorem basic_active {I C : Type} [Finite I] [Finite C] (w : Shape I) (v : Magazine C)
    (e : I → Sector m.μ) (i : I) :
    (m.standsAt ⟨w,v,e⟩ i m.χ).Basic w v := by
  obtain ⟨u,h⟩ := m.exists_zoom
  have := independent (L := L)
  exact ((m.streaming h).sound w v e).activated i

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
