module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC OAI.NumberTheory.HeckeWeil.AR

class SectionPencil : Prop where
  fork
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A J : Atlas I Λ)
    (μ : MatrixUnits Bool V.End) (hc : ∀ i j, g.Commutes (μ.e i j))
    (P Q : Λ → (mp I).Fn)
    (hP : ∀ i, P i ∈ (J.L i).sects) (hQ : ∀ i, Q i ∈ (J.L i).sects)
    (hpq : ∀ i, IsCoprime (P i) (Q i))
    {p q : V.End}
    (ep : p = g.B (fun w ↦ evalTs (P w.1) w.2))
    (eq : q = g.B (fun w ↦ evalTs (Q w.1) w.2))
    {Y} (hY : (g.d A).Reg Y)
    {lo hi : C.Cut} (hl : lo ≤ V.full) (hr : hi ≤ V.full)
    (ha : ∀ Z, Z ≤ V.full →
      (∀ i, (-q * μ.e false i + p * μ.e true i).arr.map Z ≤ Y) → Z ≤ lo)
    (hb : ∀ i, (p * μ.e i false + q * μ.e i true).arr.map Y ≤ hi)
    (len_eq : len lo + len hi = 2 * len Y) :
    (g.d (A - J)).Reg lo ∧ (g.d (A + J)).Reg hi ∧
      (2 : ℝ) • (g.d A).deg Y ≤ (g.d (A - J)).deg lo + (g.d (A + J)).deg hi

end OAI.NumberTheory.BSD.RADCOM.C11
