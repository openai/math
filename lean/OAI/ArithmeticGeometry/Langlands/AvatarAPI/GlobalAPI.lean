module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.ArithmeticGeometry.Langlands.LabelBalanced.Balanced
public import OAI.NumberTheory.Langlands.Slope

/-!
# Rank-one global avatars

Interface for P7.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped BigOperators

/-- Existence with prescribed labels; also the converse character formulas. -/
class AvatarAPI [PeriodRings] [LocalWDData] : Prop where
  exists_line {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {k : (F →+* QpBar p) → ℤ} {w : ℤ} (h : LabelBalanced k w) :
    ∃ X : FRep (QpBar p) (AbsGal F), X.Geometric ∧ X.dim = 1 ∧ ∀ τ, X.ht τ = {k τ}
  balanced {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) (hd : X.dim = 1) :
    ∃ w : ℤ, LabelBalanced (fun τ => (X.ht τ).sum) w ∧ X.arithWeight = w
  algebraic {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) (hd : X.dim = 1)
    (v : FinPlace F) (g : LocalWeil v.Comp) :
    IsAlgebraic ℚ ((X.wd v).r.char g)
  pure {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) (hd : X.dim = 1)
    (ι : QpBar p →+* ℂ) (v : FinPlace F) (g : LocalWeil v.Comp) :
    ‖ι ((X.wd v).r.char g)‖ = (v.q : ℝ) ^ (WeilDegree.deg g * (X.arithWeight : ℝ) / 2)
  slope {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) (hd : X.dim = 1)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar p →+* QpBar ℓ) (v : FinPlace F) (hℓ : v.p.val = ℓ)
    (g : LocalWeil v.Comp) :
    padSlope v.q ι ((X.wd v).r.char g) =
      WeilDegree.deg g * 𝔼 τ ∈ v.labelFiber ι, ((X.ht τ).sum : ℝ)

end OAI.ArithmeticGeometry.Langlands
