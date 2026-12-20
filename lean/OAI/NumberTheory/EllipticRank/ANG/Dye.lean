module

public import OAI.NumberTheory.EllipticRank.ANG.Shade
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.RankCircuits.DeskTheory.Estate

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gate

variable [Spectrum.WAPI]

/-- Multiplication by a small (absolute value at most one) integral letter and sector projection, in specified dials. -/
def Dye (d : Dial) (E : Studio (Housing.Axis d.d)) : Prop :=
  ∀ {A : Type} [Finite A] {T : SKU E.K A}
    {trim side : ℝ} {τ : E.lex.Trace} {X : Exact E.Ω}
    {k l z : Sector (Housing.Axis d.d)}
    {x : E.Ω → A → ℤ} {y : E.Ω → ℤ},
    τ.Good X → τ.Live X x → τ.Live X y →
    Clear k T trim side x → Flake l y →
    (∃ c w, z.carrier = rect c w) → Grazes k l z d.eps →
    (Nat.card A : ℝ) ≤ d.eps⁻¹ →
    0 ≤ side →
    (∀ i, side * Real.exp (T.width i) ≤ Real.exp d.eps⁻¹) →
    ∀ m [NeZero m],
    Shaded τ X z T (trim + 2*d.eps) (side * Real.exp (d.N/2))
      (d.eps^100000 * (E.D / E.Z)) (stroke z m x y)

/- See DyeTheorem (`dye`). -/

end OAI.NumberTheory.EllipticRank.ANG
